import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Arithmetic
import Dao.Core.SelfKeeping.SelfKeeping
import Dao.Core.SelfKeeping.Renewal

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Bounded-Capacity Turnover, Stock Commensurability, and Supporter-Extinction Irreversibility

This module extends `Renewal` in two strictly scoped directions without claiming any closed origin
of processes, values, or guards:

1. **Bounded-capacity turnover and non-monotone re-enabling:** adding a finite part-slot ceiling
   `cap` to `Renewal.Make` (`CapMake`) breaks the "more never hurts" monotonicity of `SelfKeeping`
   and `Renewal`. A saturated incumbent configuration blocks a distinct formation; finite-span wear
   frees slots and re-enables a previously blocked `Renews` group; and a single `Unfolding.Process`
   exhibits a concrete two-cycle second-release witness without external reset or absorbing sunset.
2. **Structural stock commensurability and supporter-extinction irreversibility:** inside a
   renewing regime of `Renewal.Make`, two stocks admit a finite dynamic exchange rate exactly when
   an internally supported, non-draining conversion group connects them. On a multi-kind supporter
   dependency closure (strictly avoiding a single-kind `Beside` tautology), once all kinds in the
   closure hit count `0`, no finite surplus of any other stock restores sustainability or positive
   net production, refuting every static scalar pricing function `Stock → Nat`. Both descriptive
   laws satisfy `Boundaries.ParamIndep` and cannot entail an evaluative `Ought`.

**Main theorem.** `turnoverTwoCycleSecondRelease`: on a single bounded-capacity process, the
capacity ceiling is an invariant (`Fixpoint.ViabilityKernel`), saturated incumbents block a first
renewing formation until wear re-enables it, saturation by that first formation blocks a second
renewing formation until wear re-enables it, and the second formation then sustains an infinite
`Unfolding.Run` within capacity.

**Main theorem.** `commensurableIffFeasibleConversionGroup`: two stocks admit a finite dynamic
exchange rate inside a renewing regime of `Renewal.turns` exactly when a `ConversionGroup` connects
them.

**Main theorem.** `supporterExtinctionBreaksSubstitutability`: once a multi-kind `SupporterClosed`
dependency closure hits count `0`, no course from that state ever restores any closed kind, no act
depending on the closure ever runs, and no finite surplus of any other stock produces net worth in
the dependent stock; contrasted on the same `Renewal.Make` system with a reachable pre-extinction
finite conversion rate witness.

**Main theorem.** `noStaticScalarPriceTracksExtinction`: no static scalar price `Stock → Nat`
classifies reachable sustainability or tracks extinction with any finite stock-value threshold.

## Source -> Transformation -> Cost Ledger

- **Sources (exogenous inputs, not generated):** a `Renewal.Make` specification (finite `span`,
  `brings`, `takes`, `gives`, `forms`, `free`, `supports`), a finite part-slot ceiling `cap`, an
  age horizon `N`, a finite kind list `kinds`, and (for normative conclusions outside this file) an
  explicit evaluative parameter `V` not determined by the descriptive dynamics.
- **Transformations (proved):** finite-span ageing (`Renewal.older`) reduces active slot occupancy
  and re-enables blocked acts once incumbents expire; multi-act renewing cycles convert net stock
  `s₁` into net stock `s₂` at exact book-balanced rates; supporter-closed kind sets form traps from
  which no stock abundance escapes.
- **Costs paid:** freeing capacity requires actual dissolution/wear of incumbent parts; local stock
  conversion requires internally supported acts with `span ≥ 2` and non-negative balance on all
  other stocks; supporter extinction is irreversible regardless of surplus in remaining stocks.

## Dumb-Baseline Duals

- **Bare passive decay (`dumbPassiveDecayFreesSlotsToo`):** repeated empty wear steps free all
  slots identically in a barren system where no nonempty `Renews` group exists. Wear alone does not
  constitute reorganization; reorganization requires that the freed capacity feeds a `Renews` group.
- **Static scalar pricing (`noStaticScalarPriceTracksExtinction`):** assigning a fixed scalar price
  to each stock cannot distinguish pre-extinction substitutability from post-extinction
  irreversibility, even when every remaining stock is increased above any finite threshold.
- **Evaluative independence (`conversionAndExtinctionLawsCannotEntailOught`):** both conversion
  commensurability and supporter-extinction irreversibility are purely descriptive (`ParamIndep`)
  and cannot entail any evaluative `Ought` that fails for some rival value parameter.
-/

namespace Dao.Core.SelfKeeping.CapacityAndConversion

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Arithmetic
open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.SelfKeeping.Upkeep hiding total
open Dao.Core.SelfKeeping.Upkeep.World
open Dao.Core.SelfKeeping.Renewal

universe u v w

/-! ## Part I: Bounded-Capacity Turnover and Non-Monotone Re-Enabling in `Renewal` -/

section CapacityTurnover

variable {Kind : Type u} {Stock : Type v} {P : Type w}

/-- A `Renewal.Make` system equipped with a finite ceiling `cap` on total active parts across the
tracked kinds. -/
structure CapMake (Kind : Type u) (Stock : Type v) (P : Type w) extends Make Kind Stock P where
  cap : Nat

/-- Total number of active parts of kinds in `kinds` with remaining age at most `N`. -/
def liveParts (kinds : List Kind) (N : Nat) (m : Item Kind Stock → Nat) : Nat :=
  total kinds (fun k => tally N (fun _ => 1) k m)

theorem livePartsExt (kinds : List Kind) (N : Nat) {m m' : Item Kind Stock → Nat}
    (h : ∀ c, m c = m' c) : liveParts kinds N m = liveParts kinds N m' :=
  totalCongr (fun k => totalCongr (fun n => congrArg (1 * ·) (h (.part k n))) (upto (N + 1))) kinds

theorem livePartsAdds (kinds : List Kind) (N : Nat) :
    Adds (liveParts (Stock := Stock) kinds N) := fun a b d h => by
  unfold liveParts
  rw [← totalAdd]
  exact totalCongr (fun k => tallyAdds N (fun _ => 1) k a b d h) kinds

/-- Finite-span ageing never increases total active parts. -/
theorem livePartsOlderLe (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (m : Item Kind Stock → Nat) :
    liveParts kinds N (older M kinds N m) ≤ liveParts kinds N m := by
  refine totalLe kinds (fun k _ => ?_)
  rw [tallyOlder, tallyFirst]
  exact Nat.le_add_left _ _

/-- Number of active parts formed by act list `l` (counted across `kinds`, for parts whose span
fits within `N + 1`). -/
def formedParts (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) (l : List P) : Nat :=
  liveParts kinds N (Upkeep.total (fresh M kinds) l)

/-- Exact post-step active-part count: newly formed parts plus surviving aged parts. -/
theorem livePartsAfter (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) (l : List P)
    (m : Item Kind Stock → Nat) :
    liveParts kinds N ((turns M kinds N).after l m) =
      formedParts M kinds N l + liveParts kinds N (older M kinds N m) := by
  have hEq : ∀ c : Item Kind Stock,
      (turns M kinds N).after l m c =
        Upkeep.total (fresh M kinds) l c + older M kinds N ((forming M kinds N).rest l m) c :=
    fun _ => rfl
  have hSplit := livePartsAdds (Stock := Stock) kinds N
    ((turns M kinds N).after l m)
    (Upkeep.total (fresh M kinds) l)
    (older M kinds N ((forming M kinds N).rest l m)) hEq
  have hRest : liveParts kinds N (older M kinds N ((forming M kinds N).rest l m)) =
      liveParts kinds N (older M kinds N m) := by
    refine totalCongr (fun k => ?_) kinds
    rw [tallyOlder, tallyOlder]
    exact totalCongr (fun n => by rw [partsRest]) (upto N)
  rw [hSplit, hRest]
  rfl

/-- Bounded-capacity unfolding process on `Item Kind Stock → Nat`: a list of acts `l` is admissible
when `Renewal.turns` permits `l` and the post-step active-part count stays within `C.cap`.
Pointwise state equality avoids function extensionality. -/
def capProcess (C : CapMake Kind Stock P) (kinds : List Kind) (N : Nat) :
    Process (Item Kind Stock → Nat) (List P) where
  step m l m' :=
    (turns C.toMake kinds N).can l m ∧
    liveParts kinds N ((turns C.toMake kinds N).after l m) ≤ C.cap ∧
    ∀ c, m' c = (turns C.toMake kinds N).after l m c

/-- Capacity ceiling is preserved by every step of `capProcess`. -/
theorem capProcessInvariant (C : CapMake Kind Stock P) (kinds : List Kind) (N : Nat) :
    Invariant (capProcess C kinds N) (fun m => liveParts kinds N m ≤ C.cap) := by
  intro _ _ _ hStep _
  rw [livePartsExt kinds N hStep.2.2]
  exact hStep.2.1

/-- Any state within capacity lies in the `ViabilityKernel` of the capacity ceiling. -/
theorem capProcessViabilityKernel (C : CapMake Kind Stock P) (kinds : List Kind) (N : Nat)
    {m : Item Kind Stock → Nat} (hCap : liveParts kinds N m ≤ C.cap) :
    ViabilityKernel (capProcess C kinds N) (fun s => liveParts kinds N s ≤ C.cap) m :=
  fun _ hReach => (capProcessInvariant C kinds N).reach hReach hCap

/-- The empty wear step `[]` is always admissible in `Renewal.turns`. -/
theorem emptyCanTurns (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (m : Item Kind Stock → Nat) : (turns M kinds N).can [] m :=
  ⟨(fun _ h => nomatch h), ⟨fun _ => Nat.zero_le _, (fun _ h => nomatch h)⟩⟩

/-- Empty wear step `[]` is enabled from every state within capacity. -/
theorem emptyStepCap (C : CapMake Kind Stock P) (kinds : List Kind) (N : Nat)
    {m : Item Kind Stock → Nat} (hCap : liveParts kinds N m ≤ C.cap) :
    (capProcess C kinds N).step m [] (older C.toMake kinds N m) := by
  have hAfter : ∀ c, older C.toMake kinds N m c = (turns C.toMake kinds N).after [] m c := by
    intro c
    cases c with
    | stock s =>
        show older C.toMake kinds N m (.stock s) =
          0 + older C.toMake kinds N ((forming C.toMake kinds N).rest [] m) (.stock s)
        rw [Nat.zero_add]
        show m (.stock s) + total kinds (income C.toMake N m s) =
          (m (.stock s) - 0) +
            total kinds (income C.toMake N ((forming C.toMake kinds N).rest [] m) s)
        refine addCongr (Nat.sub_zero _).symm (totalCongr (fun k => totalCongr (fun n => ?_) _) _)
        rw [partsRest]
    | part k n =>
        show older C.toMake kinds N m (.part k n) =
          0 + older C.toMake kinds N ((forming C.toMake kinds N).rest [] m) (.part k n)
        rw [Nat.zero_add]
        show (if n < N then m (.part k (n + 1)) else 0) =
          if n < N then (forming C.toMake kinds N).rest [] m (.part k (n + 1)) else 0
        rw [partsRest]
  refine ⟨emptyCanTurns C.toMake kinds N m, ?_, hAfter⟩
  rw [← livePartsExt kinds N hAfter]
  exact Nat.le_trans (livePartsOlderLe C.toMake kinds N m) hCap

/-- Saturation blocks any act list whose newly formed parts plus surviving aged parts exceed
`C.cap`. -/
theorem capSaturationBlocks (C : CapMake Kind Stock P) (kinds : List Kind) (N : Nat)
    {m : Item Kind Stock → Nat} {l : List P}
    (hOver : C.cap < formedParts C.toMake kinds N l + liveParts kinds N (older C.toMake kinds N m)) :
    ¬ Enabled (capProcess C kinds N) m l := by
  intro ⟨_, hStep⟩
  have hLe := hStep.2.1
  rw [livePartsAfter] at hLe
  exact Nat.not_lt_of_le hLe hOver

/-- Iterated pure-wear state after `t` empty turns `[]`. -/
def wearIter (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) :
    Nat → (Item Kind Stock → Nat) → (Item Kind Stock → Nat)
  | 0, m => m
  | t + 1, m => older M kinds N (wearIter M kinds N t m)

/-- A list of `t` empty turns `[]`. -/
def wearTrace : Nat → List (List P)
  | 0 => []
  | t + 1 => [] :: wearTrace t

theorem wearIterPartsZero (M : Make Kind Stock P) (kinds : List Kind) (N : Nat) :
    ∀ t (m : Item Kind Stock → Nat) (k : Kind) (n : Nat),
      N < n + (t + 1) → wearIter M kinds N (t + 1) m (.part k n) = 0
  | 0, m, k, n, hGt => by
      show (if n < N then m (.part k (n + 1)) else 0) = 0
      exact if_neg (fun hLt => Nat.lt_irrefl N (Nat.lt_of_lt_of_le hGt hLt))
  | t + 1, m, k, n, hGt => by
      show (if n < N then wearIter M kinds N (t + 1) m (.part k (n + 1)) else 0) = 0
      cases Nat.decLt n N with
      | isFalse hGe => exact if_neg hGe
      | isTrue hLt =>
          rw [if_pos hLt]
          have hShift : n + 1 + (t + 1) = n + (t + 1 + 1) := by
            rw [Nat.add_right_comm, Nat.add_assoc]
          exact wearIterPartsZero M kinds N t m k (n + 1) (hShift ▸ hGt)

/-- After `N + 1` pure-wear steps, every tracked part has expired (`liveParts = 0`). -/
theorem wearIterLivePartsZero (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (m : Item Kind Stock → Nat) :
    liveParts kinds N (wearIter M kinds N (N + 1) m) = 0 := by
  refine totalEqZero (fun k _ => totalEqZero (fun n _ => ?_))
  show 1 * wearIter M kinds N (N + 1) m (.part k n) = 0
  rw [wearIterPartsZero M kinds N N m k n (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_left _ n)),
    Nat.mul_zero]

/-- Pure wear never decreases any stock. -/
theorem wearIterStockLe (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (m : Item Kind Stock → Nat) (s : Stock) :
    ∀ t, m (.stock s) ≤ wearIter M kinds N t m (.stock s)
  | 0 => Nat.le_refl _
  | t + 1 => Nat.le_trans (wearIterStockLe M kinds N m s t) (Nat.le_add_right _ _)

/-- Pure wear keeps `liveParts` non-increasing. -/
theorem wearIterCapLe (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (m : Item Kind Stock → Nat) :
    ∀ t, liveParts kinds N (wearIter M kinds N t m) ≤ liveParts kinds N m
  | 0 => Nat.le_refl _
  | t + 1 => Nat.le_trans (livePartsOlderLe M kinds N _) (wearIterCapLe M kinds N m t)

/-- `wearIter` is realized by an actual `Unfolding.Trace` of empty wear turns on `capProcess`. -/
theorem wearIterTrace (C : CapMake Kind Stock P) (kinds : List Kind) (N : Nat) :
    ∀ t (m : Item Kind Stock → Nat), liveParts kinds N m ≤ C.cap →
      Trace (capProcess C kinds N) m (wearTrace t) (wearIter C.toMake kinds N t m)
  | 0, m, _ => .nil m
  | t + 1, m, hCap => by
      have hStep := emptyStepCap C kinds N hCap
      have hNextCap : liveParts kinds N (older C.toMake kinds N m) ≤ C.cap :=
        Nat.le_trans (livePartsOlderLe C.toMake kinds N m) hCap
      have hComm : ∀ k s, wearIter C.toMake kinds N k (older C.toMake kinds N s) =
          wearIter C.toMake kinds N (k + 1) s := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih => intro s; exact congrArg (older C.toMake kinds N) (ih s)
      rw [← hComm t m]
      exact .cons hStep (wearIterTrace C kinds N t (older C.toMake kinds N m) hNextCap)

/-- **General Bounded-Capacity Re-Enabling Theorem:** for any `CapMake` system, if a state `m`
within capacity is saturated so that a free act list `l` is blocked (`¬ Enabled`), yet `m` already
holds the stock cost of `l` and `formedParts l ≤ C.cap`, then `N + 1` finite-span wear steps free
all slots and re-enable `l` on the same `capProcess`. -/
theorem finiteSpanWearReenables (C : CapMake Kind Stock P) (kinds : List Kind) (N : Nat)
    {m : Item Kind Stock → Nat} {l : List P}
    (hCap : liveParts kinds N m ≤ C.cap)
    (hFree : ∀ p, p ∈ l → C.free p)
    (hStock : ∀ s, total l (fun p => C.takes p s) ≤ m (.stock s))
    (hFit : formedParts C.toMake kinds N l ≤ C.cap)
    (hOver : C.cap < formedParts C.toMake kinds N l + liveParts kinds N (older C.toMake kinds N m)) :
    ¬ Enabled (capProcess C kinds N) m l ∧
    Trace (capProcess C kinds N) m (wearTrace (N + 1)) (wearIter C.toMake kinds N (N + 1) m) ∧
    Enabled (capProcess C kinds N) (wearIter C.toMake kinds N (N + 1) m) l := by
  let m' := wearIter C.toMake kinds N (N + 1) m
  refine ⟨capSaturationBlocks C kinds N hOver, wearIterTrace C kinds N (N + 1) m hCap, ?_⟩
  refine ⟨(turns C.toMake kinds N).after l m', ?_, ?_, fun _ => rfl⟩
  · refine ⟨fun p hp => Or.inl (hFree p hp), fun c => ?_, fun _ _ _ => Nat.zero_le _⟩
    cases c with
    | stock s =>
        rw [totalIs]
        exact Nat.le_trans (hStock s) (wearIterStockLe C.toMake kinds N m s (N + 1))
    | part k n =>
        rw [partsUntaken]
        exact Nat.zero_le _
  · rw [livePartsAfter]
    have hZero : liveParts kinds N (older C.toMake kinds N m') = 0 :=
      Nat.eq_zero_of_le_zero
        (Nat.le_trans (livePartsOlderLe C.toMake kinds N m') (Nat.le_of_eq (wearIterLivePartsZero C.toMake kinds N m)))
    rw [hZero, Nat.add_zero]
    exact hFit

/-! ### Concrete Bounded-Capacity Two-Cycle Witness and Dumb-Baseline Dual -/

/-- Three part kinds in the bounded-capacity turnover witness: a stagnant incumbent `inc` and two
distinct renewing formations `orgA` and `orgB`. -/
inductive SlotKind
  | inc
  | orgA
  | orgB

/-- Acts in the bounded-capacity turnover witness. -/
inductive SlotAct
  | makeInc
  | makeA
  | makeB

def slotKinds : List SlotKind := [.inc, .orgA, .orgB]

/-- Concrete bounded-capacity `Make` system with shared slot ceiling `cap = 2` and horizon `N = 2`.
`orgA` and `orgB` each have `span = 3`, bring `1` stock per turn (`yields = 3`), and cost `2` stock,
so `[.makeA]` and `[.makeB]` are distinct renewing groups, whereas `inc` brings `0`. -/
def turnoverCap : CapMake SlotKind Unit SlotAct where
  span
    | .inc => 2
    | .orgA => 3
    | .orgB => 3
  brings
    | .inc, () => 0
    | .orgA, () => 1
    | .orgB, () => 1
  takes
    | .makeInc, () => 1
    | .makeA, () => 2
    | .makeB, () => 2
  gives _ _ := 0
  forms
    | .makeInc, .inc => 1
    | .makeA, .orgA => 1
    | .makeB, .orgB => 1
    | _, _ => 0
  free _ := True
  supports _ _ := False
  cap := 2

def turnoverProc : Process (Item SlotKind Unit → Nat) (List SlotAct) :=
  capProcess turnoverCap slotKinds 2

/-- Initial saturated incumbent state: `4` stock and `2` incumbents with `1` turn left after this
one. -/
def turnoverStart : Item SlotKind Unit → Nat
  | .stock () => 4
  | .part .inc 1 => 2
  | _ => 0

/-- Same stock as `turnoverStart` with `0` incumbents (strictly below `turnoverStart` in `Le`). -/
def turnoverEmpty : Item SlotKind Unit → Nat
  | .stock () => 4
  | _ => 0

/-- State after 1 wear step from `turnoverStart`: incumbents are at age `0` and will expire next. -/
def turnoverWorn1 : Item SlotKind Unit → Nat
  | .stock () => 4
  | .part .inc 0 => 2
  | _ => 0

/-- State after forming one `orgA` from `turnoverWorn1`. -/
def turnoverA1 : Item SlotKind Unit → Nat
  | .stock () => 3
  | .part .orgA 2 => 1
  | _ => 0

/-- Saturated `orgA` state reached after two `[.makeA]` steps: `orgA` occupies ages `1` and `2`,
blocking `[.makeB]`. -/
def turnoverSatA : Item SlotKind Unit → Nat
  | .stock () => 3
  | .part .orgA 1 => 1
  | .part .orgA 2 => 1
  | _ => 0

/-- State after 1 wear step from `turnoverSatA`: `orgA@0` expires next turn, freeing a slot for
`[.makeB]`. -/
def turnoverWorn2 : Item SlotKind Unit → Nat
  | .stock () => 5
  | .part .orgA 0 => 1
  | .part .orgA 1 => 1
  | _ => 0

/-- Explicit closed-form state sequence for an infinite `Run` of `turnoverProc` from `turnoverWorn2`
executing `[.makeB]` on every even turn and `[]` on every odd turn. -/
def turnoverCycleState : Nat → Item SlotKind Unit → Nat
  | 0 => turnoverWorn2
  | 1 => fun
      | .stock () => 5
      | .part .orgA 0 => 1
      | .part .orgB 2 => 1
      | _ => 0
  | n + 2 =>
      if n % 2 = 0 then
        fun
          | .stock () => 6 + n / 2
          | .part .orgB 1 => 1
          | _ => 0
      else
        fun
          | .stock () => 6 + n / 2
          | .part .orgB 0 => 1
          | .part .orgB 2 => 1
          | _ => 0

def turnoverCycleAct (t : Nat) : List SlotAct :=
  if t % 2 = 0 then [.makeB] else []

private theorem turnoverMakeARenews : Renews turnoverCap.toMake slotKinds [.makeA] :=
  ⟨fun _ _ => Or.inl trivial, fun () => by decide⟩

private theorem turnoverMakeBRenews : Renews turnoverCap.toMake slotKinds [.makeB] :=
  ⟨fun _ _ => Or.inl trivial, fun () => by decide⟩

private theorem turnoverStartCap : liveParts slotKinds 2 turnoverStart ≤ 2 := by
  decide

private theorem turnoverStartBlocksA : ¬ Enabled turnoverProc turnoverStart [.makeA] := by
  refine capSaturationBlocks turnoverCap slotKinds 2 ?_
  decide

private theorem turnoverStep01 : turnoverProc.step turnoverStart [] turnoverWorn1 := by
  refine ⟨emptyCanTurns _ _ _ _, by decide, fun c => ?_⟩
  cases c with
  | stock s => cases s; rfl
  | part k n => cases k <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

private theorem turnoverStep12 : turnoverProc.step turnoverWorn1 [.makeA] turnoverA1 := by
  refine ⟨⟨fun _ _ => Or.inl trivial, fun c => ?_, fun _ _ _ => Nat.zero_le _⟩, by decide, fun c => ?_⟩
  · cases c with
    | stock s => cases s; decide
    | part k n => cases k <;> exact Nat.zero_le _
  · cases c with
    | stock s => cases s; rfl
    | part k n => cases k <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

private theorem turnoverStep23 : turnoverProc.step turnoverA1 [.makeA] turnoverSatA := by
  refine ⟨⟨fun _ _ => Or.inl trivial, fun c => ?_, fun _ _ _ => Nat.zero_le _⟩, by decide, fun c => ?_⟩
  · cases c with
    | stock s => cases s; decide
    | part k n => cases k <;> exact Nat.zero_le _
  · cases c with
    | stock s => cases s; rfl
    | part k n => cases k <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

private theorem turnoverSatABlocksB : ¬ Enabled turnoverProc turnoverSatA [.makeB] := by
  refine capSaturationBlocks turnoverCap slotKinds 2 ?_
  decide

private theorem turnoverStep34 : turnoverProc.step turnoverSatA [] turnoverWorn2 := by
  refine ⟨emptyCanTurns _ _ _ _, by decide, fun c => ?_⟩
  cases c with
  | stock s => cases s; rfl
  | part k n => cases k <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

private theorem turnoverCycleStep0 :
    turnoverProc.step (turnoverCycleState 0) (turnoverCycleAct 0) (turnoverCycleState 1) := by
  refine ⟨⟨fun _ _ => Or.inl trivial, fun c => ?_, fun _ _ _ => Nat.zero_le _⟩, by decide, fun c => ?_⟩
  · cases c with
    | stock s => cases s; decide
    | part k n => cases k <;> exact Nat.zero_le _
  · cases c with
    | stock s => cases s; rfl
    | part k n => cases k <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

private theorem turnoverCycleStep1 :
    turnoverProc.step (turnoverCycleState 1) (turnoverCycleAct 1) (turnoverCycleState 2) := by
  refine ⟨emptyCanTurns _ _ _ _, by decide, fun c => ?_⟩
  cases c with
  | stock s => cases s; rfl
  | part k n => cases k <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

private theorem evenMod2 (k : Nat) : (2 * k) % 2 = 0 := by
  have h := modMulAddOfLt (d := 2) (r := 0) (Nat.succ_pos 1) (Nat.succ_pos 1) k
  rw [Nat.add_zero] at h
  exact h

private theorem oddMod2 (k : Nat) : (2 * k + 1) % 2 = 1 :=
  modMulAddOfLt (d := 2) (r := 1) (Nat.succ_pos 1) (Nat.lt_succ_self 1) k

private theorem evenDiv2 (k : Nat) : (2 * k) / 2 = k := by
  have h := divMulAddOfLt (d := 2) (r := 0) (Nat.succ_pos 1) (Nat.succ_pos 1) k
  rw [Nat.add_zero] at h
  exact h

private theorem oddDiv2 (k : Nat) : (2 * k + 1) / 2 = k :=
  divMulAddOfLt (d := 2) (r := 1) (Nat.succ_pos 1) (Nat.lt_succ_self 1) k

private theorem turnoverCycleStepEven (k : Nat) :
    turnoverProc.step (turnoverCycleState (2 * k + 2)) (turnoverCycleAct (2 * k + 2))
      (turnoverCycleState (2 * k + 3)) := by
  have hModEven : (2 * k) % 2 = 0 := evenMod2 k
  have hModOdd : (2 * k + 1) % 2 = 1 := oddMod2 k
  have hModAct : (2 * k + 2) % 2 = 0 := by
    have e : 2 * k + 2 = 2 * (k + 1) := (Nat.mul_succ 2 k).symm
    rw [e]; exact evenMod2 (k + 1)
  have hStateA : turnoverCycleState (2 * k + 2) = fun
      | .stock () => 6 + k
      | .part .orgB 1 => 1
      | _ => 0 := by
    show (if (2 * k) % 2 = 0 then _ else _) = _
    rw [if_pos hModEven, evenDiv2 k]
  have hStateB : turnoverCycleState (2 * k + 3) = fun
      | .stock () => 6 + k
      | .part .orgB 0 => 1
      | .part .orgB 2 => 1
      | _ => 0 := by
    show (if (2 * k + 1) % 2 = 0 then _ else _) = _
    rw [if_neg (by rw [hModOdd]; exact fun h => Nat.noConfusion h), oddDiv2 k]
  have hAct : turnoverCycleAct (2 * k + 2) = [.makeB] := by
    unfold turnoverCycleAct
    rw [if_pos hModAct]
  rw [hStateA, hStateB, hAct]
  refine ⟨⟨fun _ _ => Or.inl trivial, fun c => ?_, fun _ _ _ => Nat.zero_le _⟩, ?_, fun c => ?_⟩
  · cases c with
    | stock s =>
        cases s
        show 2 + 0 ≤ 6 + k
        exact Nat.le_trans (by decide : 2 ≤ 6) (Nat.le_add_right 6 k)
    | part j n => cases j <;> exact Nat.zero_le _
  · show (0 + 0 + 0 + (0 + 0 + 0 + (1 * (0 + 0) + (1 * (0 + 1) + (1 * (1 + 0) + 0)) + 0))) ≤ 2
    decide
  · cases c with
    | stock s =>
        cases s
        show 6 + k = 1 + 0 + ((6 + k - (2 + 0)) + 1)
        have hSub : 6 + k - 2 = 4 + k := by
          have e : 6 + k = (4 + k) + 2 := by rw [Nat.add_right_comm]
          rw [e, addSubCancel]
        rw [Nat.add_zero, Nat.add_zero, hSub, Nat.add_comm 1, Nat.add_assoc, Nat.add_right_comm]
    | part j n => cases j <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

private theorem turnoverCycleStepOdd (k : Nat) :
    turnoverProc.step (turnoverCycleState (2 * k + 3)) (turnoverCycleAct (2 * k + 3))
      (turnoverCycleState (2 * k + 4)) := by
  have hModOdd : (2 * k + 1) % 2 = 1 := oddMod2 k
  have hModEven : (2 * k + 2) % 2 = 0 := by
    have e : 2 * k + 2 = 2 * (k + 1) := (Nat.mul_succ 2 k).symm
    rw [e]; exact evenMod2 (k + 1)
  have hModAct : (2 * k + 3) % 2 = 1 := by
    have e : 2 * k + 3 = 2 * (k + 1) + 1 := congrArg (· + 1) (Nat.mul_succ 2 k).symm
    rw [e]; exact oddMod2 (k + 1)
  have hDivNext : (2 * k + 2) / 2 = k + 1 := by
    have e : 2 * k + 2 = 2 * (k + 1) := (Nat.mul_succ 2 k).symm
    rw [e]; exact evenDiv2 (k + 1)
  have hStateA : turnoverCycleState (2 * k + 3) = fun
      | .stock () => 6 + k
      | .part .orgB 0 => 1
      | .part .orgB 2 => 1
      | _ => 0 := by
    show (if (2 * k + 1) % 2 = 0 then _ else _) = _
    rw [if_neg (by rw [hModOdd]; exact fun h => Nat.noConfusion h), oddDiv2 k]
  have hStateB : turnoverCycleState (2 * k + 4) = fun
      | .stock () => 6 + (k + 1)
      | .part .orgB 1 => 1
      | _ => 0 := by
    show (if (2 * k + 2) % 2 = 0 then _ else _) = _
    rw [if_pos hModEven, hDivNext]
  have hAct : turnoverCycleAct (2 * k + 3) = [] := by
    unfold turnoverCycleAct
    rw [if_neg (by rw [hModAct]; exact fun h => Nat.noConfusion h)]
  rw [hStateA, hStateB, hAct]
  refine ⟨emptyCanTurns _ _ _ _, ?_, fun c => ?_⟩
  · show (0 + 0 + 0 + (0 + 0 + 0 + (1 * (0 + 0) + (1 * (0 + 1) + (1 * (0 + 0) + 0)) + 0))) ≤ 2
    decide
  · cases c with
    | stock s =>
        cases s
        show 6 + (k + 1) = 0 + ((6 + k - 0) + 1)
        rw [Nat.zero_add, Nat.sub_zero, Nat.add_assoc]
    | part j n => cases j <;> cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n <;> rfl

/-- Infinite `Unfolding.Run` of `turnoverProc` starting from `turnoverWorn2`, executing `[.makeB]`
every second turn forever while respecting `cap = 2` at every step. -/
def turnoverCycleRun : Run turnoverProc where
  state := turnoverCycleState
  act := turnoverCycleAct
  step n := by
    cases n with
    | zero => exact turnoverCycleStep0
    | succ n =>
        cases n with
        | zero => exact turnoverCycleStep1
        | succ m =>
            have hDecomp := divModDecomp (Nat.succ_pos 1) m
            have hEq : m = 2 * (m / 2) + m % 2 := by
              rw [Nat.mul_comm]; exact hDecomp.1
            have hLt : m % 2 < 2 := hDecomp.2
            cases hm : m % 2 with
            | zero =>
                rw [hm, Nat.add_zero] at hEq
                rw [hEq]
                exact turnoverCycleStepEven (m / 2)
            | succ r =>
                cases r with
                | zero =>
                    rw [hm] at hEq
                    rw [hEq]
                    exact turnoverCycleStepOdd (m / 2)
                | succ r' =>
                    rw [hm] at hLt
                    exact absurd hLt (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

/-- **Bounded-capacity breaks `SelfKeeping.Helps` / `Renewal` monotonicity:** adding incumbent
parts (`Le turnoverEmpty turnoverStart`) disables `[.makeA]`, which was enabled at `turnoverEmpty`. -/
theorem capBreaksMonotonicity :
    Le turnoverEmpty turnoverStart ∧
    Enabled turnoverProc turnoverEmpty [.makeA] ∧
    ¬ Enabled turnoverProc turnoverStart [.makeA] := by
  refine ⟨fun c => ?_, ?_, turnoverStartBlocksA⟩
  · cases c with
    | stock s => cases s; exact Nat.le_refl 4
    | part k n => exact Nat.zero_le _
  · refine ⟨(turns turnoverCap.toMake slotKinds 2).after [.makeA] turnoverEmpty,
      ⟨fun _ _ => Or.inl trivial, fun c => ?_, fun _ _ _ => Nat.zero_le _⟩, by decide, fun _ => rfl⟩
    cases c with
    | stock s => cases s; decide
    | part k n => exact Nat.zero_le _

/-- **Main Theorem (Part I, Shape 1):** On the single bounded-capacity process `turnoverProc`,
1. **Safety:** every reachable state from `turnoverStart` stays within `cap = 2` (`ViabilityKernel`);
2. **Cycle 1 (incumbent saturation -> wear -> re-enabling):** `turnoverStart` blocks `[.makeA]`,
   1 wear step reaches `turnoverWorn1` where the `Renews` group `[.makeA]` is re-enabled, and two
   `[.makeA]` steps reach `turnoverSatA`;
3. **Cycle 2 (second release on the SAME process, no external reset, no absorbing sunset):**
   `turnoverSatA` blocks `[.makeB]`, 1 wear step reaches `turnoverWorn2` where the `Renews` group
   `[.makeB]` is re-enabled, and an infinite `Unfolding.Run` from `turnoverWorn2` forms `.makeB`
   every two turns forever within `cap = 2`. -/
theorem turnoverTwoCycleSecondRelease :
    ViabilityKernel turnoverProc (fun m => liveParts slotKinds 2 m ≤ 2) turnoverStart ∧
    (¬ Enabled turnoverProc turnoverStart [.makeA] ∧
      Trace turnoverProc turnoverStart [[]] turnoverWorn1 ∧
      Enabled turnoverProc turnoverWorn1 [.makeA] ∧
      Renews turnoverCap.toMake slotKinds [.makeA] ∧
      Trace turnoverProc turnoverWorn1 [[.makeA], [.makeA]] turnoverSatA) ∧
    (¬ Enabled turnoverProc turnoverSatA [.makeB] ∧
      Trace turnoverProc turnoverSatA [[]] turnoverWorn2 ∧
      Enabled turnoverProc turnoverWorn2 [.makeB] ∧
      Renews turnoverCap.toMake slotKinds [.makeB] ∧
      ∃ r : Run turnoverProc,
        r.state 0 = turnoverWorn2 ∧
        ∀ k, r.act (2 * k) = [.makeB] ∧ r.act (2 * k + 1) = []) := by
  refine ⟨capProcessViabilityKernel turnoverCap slotKinds 2 turnoverStartCap,
    ⟨turnoverStartBlocksA,
     .cons turnoverStep01 (.nil _),
     ⟨turnoverA1, turnoverStep12⟩,
     turnoverMakeARenews,
     .cons turnoverStep12 (.cons turnoverStep23 (.nil _))⟩,
    ⟨turnoverSatABlocksB,
     .cons turnoverStep34 (.nil _),
     ⟨turnoverCycleState 1, turnoverCycleStep0⟩,
     turnoverMakeBRenews,
     turnoverCycleRun, rfl, fun k => ⟨?_, ?_⟩⟩⟩
  · show (if (2 * k) % 2 = 0 then [SlotAct.makeB] else []) = [SlotAct.makeB]
    rw [if_pos (evenMod2 k)]
  · show (if (2 * k + 1) % 2 = 0 then [SlotAct.makeB] else []) = []
    rw [if_neg (by rw [oddMod2 k]; exact fun h => Nat.noConfusion h)]

/-- Barren passive-decay system (`cap = 1`): every act costs `1` stock and brings `0`, so no
nonempty renewing group exists. -/
def passiveDecayCap : CapMake Unit Unit Unit where
  span _ := 2
  brings _ _ := 0
  takes _ _ := 1
  gives _ _ := 0
  forms _ _ := 1
  free _ := True
  supports _ _ := False
  cap := 1

def passiveSat : Item Unit Unit → Nat
  | .part () 1 => 1
  | _ => 0

/-- **Dumb-Baseline Dual (Part I):** bare passive decay (`[]` wear steps) frees all slots
identically in a barren system that admits NO nonempty `Renews` group. Freeing slots alone does not
separate reorganization from passive decay; reorganization additionally requires that the freed
capacity feeds a nonempty `Renews` group (as in `turnoverTwoCycleSecondRelease`). -/
theorem dumbPassiveDecayFreesSlotsToo :
    liveParts [()] 1 passiveSat = 1 ∧
    Trace (capProcess passiveDecayCap [()] 1) passiveSat (wearTrace 2)
      (wearIter passiveDecayCap.toMake [()] 1 2 passiveSat) ∧
    liveParts [()] 1 (wearIter passiveDecayCap.toMake [()] 1 2 passiveSat) = 0 ∧
    (∀ g : List Unit, g ≠ [] → ¬ Renews passiveDecayCap.toMake [()] g) ∧
    (Renews turnoverCap.toMake slotKinds [.makeA] ∧ Enabled turnoverProc turnoverWorn1 [.makeA]) := by
  refine ⟨by decide,
    wearIterTrace passiveDecayCap [()] 1 2 passiveSat (by decide),
    wearIterLivePartsZero passiveDecayCap.toMake [()] 1 passiveSat,
    fun g hNe hRen => ?_,
    turnoverMakeARenews, ⟨turnoverA1, turnoverStep12⟩⟩
  cases g with
  | nil => exact hNe rfl
  | cons p ps =>
      have hBal := hRen.2 ()
      have hYieldZero : ∀ l : List Unit, total l (yields passiveDecayCap.toMake [()] ()) = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih =>
            show 0 + total _ _ = 0
            rw [Nat.zero_add]
            exact ih
      rw [hYieldZero] at hBal
      have hBal' : total ps (fun q => passiveDecayCap.takes q ()) + 1 ≤ 0 := by
        have hStep : 1 + total ps (fun q => passiveDecayCap.takes q ()) ≤ 0 := hBal
        rw [Nat.add_comm] at hStep
        exact hStep
      exact Nat.not_succ_le_zero _ hBal'

end CapacityTurnover

/-! ## Part II: Structural Stock Commensurability and Supporter-Extinction Irreversibility -/

section StockConversionAndExtinction

variable {Kind : Type u} {Stock : Type v} {P : Type w}

/-- Some renewing group contains an act of `sort` (equivalent via `Renewal.goesOnIffRenews` to
repeating `sort` forever from some bounded state). -/
def CanSustain (M : Make Kind Stock P) (kinds : List Kind) (sort : P → Prop) : Prop :=
  ∃ group, Renews M kinds group ∧ ∃ p, p ∈ group ∧ sort p

/-- From a specific state `m`, an endless history in `Renewal.turns` executes `sort` again and
again. -/
def ReachablySustains (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (m : Item Kind Stock → Nat) (sort : P → Prop) : Prop :=
  ∃ does, (turns M kinds N).Endless m does ∧ Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p) does

/-- Every act in `group` is free or supported by a kind of span at least `2` formed within `group`. -/
def InternallySupported (M : Make Kind Stock P) (group : List P) : Prop :=
  ∀ p, p ∈ group → M.free p ∨
    ∃ q j, q ∈ group ∧ 0 < M.forms q j ∧ M.supports j p ∧ 2 ≤ M.span j

/-- A balanced, internally supported conversion group turning at most `a` net units of stock `s₁`
into at least `b > 0` net units of stock `s₂` without draining any other stock. -/
def ConversionGroup (M : Make Kind Stock P) (kinds : List Kind) (s₁ s₂ : Stock)
    (a b : Nat) (conv : List P) : Prop :=
  InternallySupported M conv ∧
  0 < b ∧
  total conv (fun p => M.takes p s₁) ≤ total conv (yields M kinds s₁) + a ∧
  total conv (fun p => M.takes p s₂) + b ≤ total conv (yields M kinds s₂) ∧
  ∀ s, s ≠ s₁ → total conv (fun p => M.takes p s) ≤ total conv (yields M kinds s)

/-- Stock `s₁` is locally substitutable for stock `s₂` in `M` when some internally supported,
non-draining conversion group converts net `s₁` into positive net `s₂`. -/
def LocallySubstitutable (M : Make Kind Stock P) (kinds : List Kind) (s₁ s₂ : Stock) : Prop :=
  ∃ a b conv, ConversionGroup M kinds s₁ s₂ a b conv

/-- A finite dynamic exchange rate `(a, b)` (`0 < b`) from `s₁` to `s₂` inside a renewing regime:
from some bounded state `m`, a nonempty feasible course `a₀ :: ls` in `Renewal.turns` restores
every part count (and every stock other than `s₁`), increases stock `s₂` by at least `b`, and
spends at most `a` of stock `s₁`. -/
def DynamicConversionRate (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (s₁ s₂ : Stock) (a b : Nat) : Prop :=
  0 < b ∧ ∃ m a₀ ls, Bounded N m ∧
    (turns M kinds N).Goes (a₀ :: ls) m ∧
    (∀ k n, m (.part k n) ≤ (turns M kinds N).run (a₀ :: ls) m (.part k n)) ∧
    (∀ s, s ≠ s₁ → m (.stock s) ≤ (turns M kinds N).run (a₀ :: ls) m (.stock s)) ∧
    m (.stock s₂) + b ≤ (turns M kinds N).run (a₀ :: ls) m (.stock s₂) ∧
    m (.stock s₁) ≤ (turns M kinds N).run (a₀ :: ls) m (.stock s₁) + a

/-- Existence of a finite dynamic exchange rate from `s₁` to `s₂` inside a renewing regime. -/
def HasFiniteExchangeRate (M : Make Kind Stock P) (kinds : List Kind) (N : Nat)
    (s₁ s₂ : Stock) : Prop :=
  ∃ a b, DynamicConversionRate M kinds N s₁ s₂ a b

/-- Part-only analogue of `Renewal.formedAgain`: if every part count returns to at least its
starting count at the end of a course (even when some stock decreases), any part present during the
course has another of its kind formed in the course. -/
private theorem formedAgainOfPartsBack {M : Make Kind Stock P} {kinds : List Kind} {N : Nat}
    {ls : List (List P)} {m s : Item Kind Stock → Nat} {l : List P}
    (g : (forming M kinds N).doing.Goes ls m)
    (partsBack : ∀ k n, m (.part k n) ≤ (forming M kinds N).doing.run ls m (.part k n))
    (bound : Bounded N s)
    (here : ∀ K : List P → (Item Kind Stock → Nat) → Prop, K l s →
      (forming M kinds N).During K ls m)
    {w : Nat → Nat} (rising : ∀ n, w n < w (n + 1)) {j : Kind} {n : Nat} (weighs : 0 < w n)
    (there : 0 < s (.part j n)) :
    ∃ q, q ∈ acts ls ∧ 0 < M.forms q j ∧ ∃ n', n' + 1 = M.span j ∧ 0 < w n' := by
  have short : n ≤ N := (Nat.lt_or_ge N n).elim
    (fun far => absurd there (by rw [bound j n far]; exact Nat.lt_irrefl 0)) id
  have hBook := ((forming M kinds N).books (tallyAdds N w j)
    (tallyWears M kinds N j rising) ls g).2
    (here _ (tallyFalls M kinds N j rising short weighs (by rw [partsRest]; exact there)))
  have hTallyBack : tally N w j m ≤ tally N w j ((forming M kinds N).doing.run ls m) :=
    totalLe (upto (N + 1)) (fun i _ => Nat.mul_le_mul_left (w i) (partsBack j i))
  have hPos : 0 < sum (tally N w j) (forming M kinds N).give (acts ls) :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (ltOfAddLtAddLeft (Nat.lt_of_le_of_lt (Nat.add_le_add_right hTallyBack _) hBook))
  obtain ⟨q, hq, hqPos⟩ := somePos (tally N w j) (forming M kinds N).give hPos
  exact ⟨q, hq, tallyFresh hqPos⟩

/-- Part-only monotonicity of `Renewal.ahead`. -/
private theorem aheadLeOfParts {M : Make Kind Stock P} {kinds : List Kind} {N : Nat}
    {m m' : Item Kind Stock → Nat} (hParts : ∀ k n, m (.part k n) ≤ m' (.part k n)) (s : Stock) :
    ahead M kinds N s m ≤ ahead M kinds N s m' :=
  totalLe kinds (fun k _ =>
    totalLe (upto (N + 1)) (fun n _ => Nat.mul_le_mul_left (M.brings k s * n) (hParts k n)))

/-- **Exact Rate Equivalence:** a finite dynamic exchange rate `(a, b)` from `s₁` to `s₂` inside a
renewing regime of `Renewal.turns` exists iff a `ConversionGroup` at rate `(a, b)` exists. -/
theorem dynamicRateIffConversionGroup {M : Make Kind Stock P} {kinds : List Kind} {N : Nat}
    (fits : ∀ k, M.span k ≤ N + 1) (s₁ s₂ : Stock) (a b : Nat) :
    DynamicConversionRate M kinds N s₁ s₂ a b ↔ ∃ conv, ConversionGroup M kinds s₁ s₂ a b conv := by
  constructor
  · intro ⟨hPos, m, a₀, ls, bnd, hGoes, hParts, hOther, hGain, hSpend⟩
    let conv := acts (a₀ :: ls)
    have g := turnsGoes hGoes
    have hRunEq : (turns M kinds N).run (a₀ :: ls) m = (forming M kinds N).doing.run (a₀ :: ls) m :=
      turnsRun (a₀ :: ls) m
    rw [hRunEq] at hParts hOther hGain hSpend
    let m' := (forming M kinds N).doing.run (a₀ :: ls) m
    have hSupp : InternallySupported M conv := by
      intro p hp
      obtain ⟨l, hl, hpl⟩ := ofActs hp
      obtain ⟨s, bs, can, here⟩ := doneAt fits bnd hl hGoes
      refine (can.1 p hpl).imp id (fun ⟨j, n, sup, there⟩ => ?_)
      obtain ⟨q, hq, f, n', hn, pos⟩ := formedAgainOfPartsBack g hParts bs here (w := fun n => n)
        (fun n => Nat.lt_succ_self n) (Nat.succ_pos n) there
      exact ⟨q, j, hq, f, sup, by rw [← hn]; exact Nat.succ_le_succ pos⟩
    have hStockBook : ∀ s, m' (.stock s) + total conv (fun p => M.takes p s) ≤
        m (.stock s) + total conv (yields M kinds s) := by
      intro s
      have book := ((forming M kinds N).books (worthAdds M kinds N s)
        (fun x => Nat.le_of_eq (worthOlder M kinds N s x)) (a₀ :: ls) g).1
      rw [sumTaken, sumGiven fits] at book
      have hAhead : ahead M kinds N s m ≤ ahead M kinds N s m' := aheadLeOfParts hParts s
      have hStep1 : m' (.stock s) + total conv (fun p => M.takes p s) + ahead M kinds N s m ≤
          m' (.stock s) + ahead M kinds N s m' + total conv (fun p => M.takes p s) := by
        rw [Nat.add_right_comm (m' (.stock s)) (ahead M kinds N s m')]
        exact Nat.add_le_add_left hAhead _
      have hStep2 : m' (.stock s) + total conv (fun p => M.takes p s) + ahead M kinds N s m ≤
          m (.stock s) + total conv (yields M kinds s) + ahead M kinds N s m := by
        have e : m (.stock s) + ahead M kinds N s m + total conv (yields M kinds s) =
            m (.stock s) + total conv (yields M kinds s) + ahead M kinds N s m := by
          rw [Nat.add_right_comm]
        exact Nat.le_trans hStep1 (e ▸ book)
      exact leOfAddLeAddRight (ahead M kinds N s m) hStep2
    refine ⟨conv, hSupp, hPos, ?_, ?_, ?_⟩
    · have h1 := hStockBook s₁
      have h2 : m (.stock s₁) + total conv (yields M kinds s₁) ≤
          m' (.stock s₁) + (total conv (yields M kinds s₁) + a) := by
        rw [Nat.add_comm (total conv (yields M kinds s₁)) a, ← Nat.add_assoc]
        exact Nat.add_le_add_right hSpend _
      exact leOfAddLeAddLeft (Nat.le_trans h1 h2)
    · have h1 := hStockBook s₂
      have h2 : m (.stock s₂) + (total conv (fun p => M.takes p s₂) + b) ≤
          m' (.stock s₂) + total conv (fun p => M.takes p s₂) := by
        rw [Nat.add_comm (total conv (fun p => M.takes p s₂)) b, ← Nat.add_assoc]
        exact Nat.add_le_add_right hGain _
      exact leOfAddLeAddLeft (Nat.le_trans h2 h1)
    · intro s hNe
      have h1 := hStockBook s
      exact leOfAddLeAddLeft (Nat.le_trans (Nat.add_le_add_right (hOther s hNe) _) h1)
  · intro ⟨conv, hSupp, hPos, hSpend, hGain, hOther⟩
    let m := Upkeep.total (standing M) conv
    have mine : ∀ s, m (.stock s) = total conv (fun p => M.takes p s) := fun s => totalIs _ _ _
    have can : (forming M kinds N).doing.can conv m := by
      refine ⟨fun c => ?_, fun _ _ _ => Nat.zero_le _⟩
      show Upkeep.total (forming M kinds N).take conv c ≤ Upkeep.total (standing M) conv c
      cases c with
      | stock s => rw [totalIs, totalIs]; exact Nat.le_refl _
      | part j n => rw [partsUntaken]; exact Nat.zero_le _
    have parts : ∀ j n, (forming M kinds N).doing.after conv m (.part j n) = m (.part j n) := by
      intro j n
      show Upkeep.total (fresh M kinds) conv (.part j n) +
        (if n < N then (forming M kinds N).rest conv m (.part j (n + 1)) else 0) =
          Upkeep.total (standing M) conv _
      rw [partsRest]
      show _ + (if n < N then Upkeep.total (standing M) conv (.part j (n + 1)) else 0) = _
      rw [totalIs, totalIs, totalIs]
      have one : ∀ p, standing M p (.part j n) = fresh M kinds p (.part j n) +
          (if n < N then standing M p (.part j (n + 1)) else 0) := fun p => agesOn _ (fits j)
      rw [totalCongr one conv, totalAdd]
      refine congrArg _ ?_
      cases Nat.decLt n N with
      | isTrue l => rw [if_pos l]; exact totalCongr (fun p => by rw [if_pos l]) _
      | isFalse l => rw [if_neg l]; exact (totalEqZero (fun p _ => by rw [if_neg l])).symm
    have stock : ∀ s, (forming M kinds N).doing.after conv m (.stock s) =
        total conv (yields M kinds s) := by
      intro s
      have book := (forming M kinds N).bookOne (worthAdds M kinds N s) can
      rw [sumTaken, sumGiven fits] at book
      have e := addRightCancel (worth M kinds N s ((forming M kinds N).rest conv m))
        (book.trans (congrArg _ (worthOlder M kinds N s ((forming M kinds N).rest conv m))))
      have same : ahead M kinds N s ((forming M kinds N).doing.after conv m) =
          ahead M kinds N s m :=
        totalCongr (fun k => totalCongr (p := fun n => M.brings k s * n *
          (forming M kinds N).doing.after conv m (.part k n))
            (fun n => congrArg _ (parts k n)) (upto (N + 1))) kinds
      have e' : (forming M kinds N).doing.after conv m (.stock s) +
          ahead M kinds N s ((forming M kinds N).doing.after conv m) +
            total conv (fun p => M.takes p s) =
          m (.stock s) + ahead M kinds N s m + total conv (yields M kinds s) := e
      rw [same, mine] at e'
      generalize ahead M kinds N s m = T at e'
      generalize total conv (fun p => M.takes p s) = t at e'
      rw [Nat.add_right_comm, Nat.add_right_comm t, Nat.add_comm t] at e'
      exact addRightCancel _ (addRightCancel _ e')
    have beside : Beside M conv m := fun p hp => (hSupp p hp).imp id
      (fun ⟨_, j, hq, f, sup, two⟩ => ⟨j, 0, sup, standingThere hq f two⟩)
    refine ⟨hPos, m, conv, [], standingBounded fits conv, ⟨⟨beside, can⟩, trivial⟩, ?_, ?_, ?_, ?_⟩
    · intro k n
      show m (.part k n) ≤ (forming M kinds N).doing.after conv m (.part k n)
      rw [parts]; exact Nat.le_refl _
    · intro s hNe
      show m (.stock s) ≤ (forming M kinds N).doing.after conv m (.stock s)
      rw [mine, stock]; exact hOther s hNe
    · show m (.stock s₂) + b ≤ (forming M kinds N).doing.after conv m (.stock s₂)
      rw [mine, stock]; exact hGain
    · show m (.stock s₁) ≤ (forming M kinds N).doing.after conv m (.stock s₁) + a
      rw [mine, stock]; exact hSpend

/-- **Main Theorem (Part II — Commensurability):** two stocks admit a finite dynamic exchange rate
inside a renewing regime of `Renewal.turns` exactly when they are `LocallySubstitutable` (connected
by an internally supported, non-draining `ConversionGroup`). -/
theorem commensurableIffFeasibleConversionGroup {M : Make Kind Stock P} {kinds : List Kind}
    {N : Nat} (fits : ∀ k, M.span k ≤ N + 1) (s₁ s₂ : Stock) :
    HasFiniteExchangeRate M kinds N s₁ s₂ ↔ LocallySubstitutable M kinds s₁ s₂ :=
  ⟨fun ⟨a, b, hRate⟩ =>
     let ⟨conv, hConv⟩ := (dynamicRateIffConversionGroup fits s₁ s₂ a b).mp hRate
     ⟨a, b, conv, hConv⟩,
   fun ⟨a, b, conv, hConv⟩ =>
     ⟨a, b, (dynamicRateIffConversionGroup fits s₁ s₂ a b).mpr ⟨conv, hConv⟩⟩⟩

/-- Appending a `ConversionGroup` at rate `(a, b)` to a renewing group `base` whose surplus in `s₁`
is at least `a` yields a renewing group whose net surplus in `s₂` increases by at least `b`. -/
theorem conversionOffsetsDeficit {M : Make Kind Stock P} {kinds : List Kind}
    {s₁ s₂ : Stock} {a b : Nat} {base conv : List P}
    (decEqS : ∀ x y : Stock, Decidable (x = y))
    (hBase : Renews M kinds base)
    (hSlack : total base (fun p => M.takes p s₁) + a ≤ total base (yields M kinds s₁))
    (hConv : ConversionGroup M kinds s₁ s₂ a b conv) :
    Renews M kinds (base ++ conv) ∧
    total (base ++ conv) (fun p => M.takes p s₂) + b ≤
      total (base ++ conv) (yields M kinds s₂) := by
  refine ⟨⟨fun p hp => ?_, fun s => ?_⟩, ?_⟩
  · cases memSplit hp with
    | inl hb =>
        exact (hBase.1 p hb).imp id fun ⟨q, j, hq, hf, hs, htwo⟩ =>
          ⟨q, j, memLeft conv hq, hf, hs, htwo⟩
    | inr hc =>
        exact (hConv.1 p hc).imp id fun ⟨q, j, hq, hf, hs, htwo⟩ =>
          ⟨q, j, memRight base hq, hf, hs, htwo⟩
  · rw [Dao.Core.Kernel.Arithmetic.totalAppend, Dao.Core.Kernel.Arithmetic.totalAppend]
    cases decEqS s s₁ with
    | isTrue hEq =>
        subst hEq
        have hSum := Nat.add_le_add hSlack hConv.2.2.1
        have e1 : total base (fun p => M.takes p s) + a + total conv (fun p => M.takes p s) =
            (total base (fun p => M.takes p s) + total conv (fun p => M.takes p s)) + a := by
          rw [Nat.add_right_comm]
        have e2 : total base (yields M kinds s) + (total conv (yields M kinds s) + a) =
            (total base (yields M kinds s) + total conv (yields M kinds s)) + a := by
          rw [Nat.add_assoc]
        rw [e1, e2] at hSum
        exact leOfAddLeAddRight a hSum
    | isFalse hNe =>
        exact Nat.add_le_add (hBase.2 s) (hConv.2.2.2.2 s hNe)
  · rw [Dao.Core.Kernel.Arithmetic.totalAppend, Dao.Core.Kernel.Arithmetic.totalAppend, Nat.add_assoc]
    exact Nat.add_le_add (hBase.2 s₂) hConv.2.2.2.1

/-! ### Multi-Kind Supporter Dependency Closure and Extinction Irreversibility -/

/-- A set of kinds `closed` is supporter-closed when every act that forms any kind in `closed` is
non-free and every kind that can support that act also belongs to `closed`. -/
def SupporterClosed (M : Make Kind Stock P) (closed : Kind → Prop) : Prop :=
  ∀ p k, closed k → 0 < M.forms p k →
    ¬ M.free p ∧ ∀ j, M.supports j p → closed j

/-- An act `p` depends strictly on `closed`: it is non-free and every supporter of `p` lies in
`closed`. -/
def NeedsClosed (M : Make Kind Stock P) (closed : Kind → Prop) (p : P) : Prop :=
  ¬ M.free p ∧ ∀ j, M.supports j p → closed j

/-- Restriction of a `Make` system to acts that do not require an extinct supporter closure. -/
def postExtinctionMake (M : Make Kind Stock P) (closed : Kind → Prop) :
    Make Kind Stock {p : P // ¬ NeedsClosed M closed p} where
  span := M.span
  brings := M.brings
  takes p := M.takes p.1
  gives p := M.gives p.1
  forms p := M.forms p.1
  free p := M.free p.1
  supports j p := M.supports j p.1

private theorem besideForbidsNeedsClosed {M : Make Kind Stock P} {closed : Kind → Prop}
    {l : List P} {m : Item Kind Stock → Nat}
    (hEmpty : ∀ k n, closed k → m (.part k n) = 0)
    (hBeside : Beside M l m) :
    ∀ p, p ∈ l → ¬ NeedsClosed M closed p := by
  intro p hp hNeed
  cases hBeside p hp with
  | inl hFree => exact hNeed.1 hFree
  | inr hSup =>
      obtain ⟨j, n, hSupJ, hPos⟩ := hSup
      rw [hEmpty j (n + 1) (hNeed.2 j hSupJ)] at hPos
      exact Nat.lt_irrefl 0 hPos

private theorem stepKeepsClosedEmpty {M : Make Kind Stock P} {kinds : List Kind} {N : Nat}
    {closed : Kind → Prop} (hClosed : SupporterClosed M closed)
    {l : List P} {m : Item Kind Stock → Nat}
    (hEmpty : ∀ k n, closed k → m (.part k n) = 0)
    (hCan : (turns M kinds N).can l m) :
    ∀ k n, closed k → (turns M kinds N).after l m (.part k n) = 0 := by
  intro k n hk
  show Upkeep.total (fresh M kinds) l (.part k n) +
    (if n < N then (forming M kinds N).rest l m (.part k (n + 1)) else 0) = 0
  have hNoFresh : Upkeep.total (fresh M kinds) l (.part k n) = 0 := by
    rw [totalIs]
    refine totalEqZero (fun p hp => ?_)
    show (if n + 1 = M.span k then M.forms p k else 0) = 0
    cases Nat.decEq (n + 1) (M.span k) with
    | isFalse hNe => exact if_neg hNe
    | isTrue hEq =>
        rw [if_pos hEq]
        cases zeroOrPos (M.forms p k) with
        | inl hZ => exact hZ
        | inr hPos =>
            exact absurd (hClosed p k hk hPos) (besideForbidsNeedsClosed hEmpty hCan.1 p hp)
  have hNoOld : (if n < N then (forming M kinds N).rest l m (.part k (n + 1)) else 0) = 0 := by
    cases Nat.decLt n N with
    | isFalse hGe => exact if_neg hGe
    | isTrue hLt =>
        rw [if_pos hLt, partsRest]
        exact hEmpty k (n + 1) hk
  rw [hNoFresh, hNoOld]

/-- **Multi-Kind Supporter-Closure Extinction Trap:** once every kind in a `SupporterClosed` set
`closed` has count `0`, along EVERY feasible course `ls` in `Renewal.turns` (for ANY stock counts
whatsoever), every kind in `closed` stays `0` and no act requiring `closed` is ever executed. -/
theorem supporterClosedGoneForGood {M : Make Kind Stock P} {kinds : List Kind} {N : Nat}
    {closed : Kind → Prop} (hClosed : SupporterClosed M closed) :
    ∀ (ls : List (List P)) {m : Item Kind Stock → Nat},
      (∀ k n, closed k → m (.part k n) = 0) →
      (turns M kinds N).Goes ls m →
      (∀ k n, closed k → (turns M kinds N).run ls m (.part k n) = 0) ∧
      (∀ p, p ∈ acts ls → ¬ NeedsClosed M closed p)
  | [], _, hEmpty, _ => ⟨hEmpty, fun _ h => nomatch h⟩
  | l :: ls, m, hEmpty, hGoes => by
      have hNextEmpty := stepKeepsClosedEmpty hClosed hEmpty hGoes.1
      have ih := supporterClosedGoneForGood hClosed ls hNextEmpty hGoes.2
      refine ⟨ih.1, fun p hp => ?_⟩
      cases memSplit hp with
      | inl hInL => exact besideForbidsNeedsClosed hEmpty hGoes.1.1 p hInL
      | inr hInRest => exact ih.2 p hInRest

/-- Once a `SupporterClosed` set hits count `0`, no act requiring `closed` can ever be sustained
from that state (regardless of how huge any stock is). -/
theorem supporterExtinctionKillsReachablySustains {M : Make Kind Stock P} {kinds : List Kind}
    {N : Nat} {closed : Kind → Prop} (hClosed : SupporterClosed M closed)
    {sort : P → Prop} (hNeeds : ∀ p, sort p → NeedsClosed M closed p)
    {m : Item Kind Stock → Nat} (hEmpty : ∀ k n, closed k → m (.part k n) = 0) :
    ¬ ReachablySustains M kinds N m sort := by
  intro ⟨does, hEnd, hAgain⟩
  obtain ⟨t, _, p, hp, hSort⟩ := hAgain 0
  have hGoes := (turns M kinds N).stretchGoes hEnd (t + 1) 0
  have hMem : p ∈ acts (Doing.stretch does 0 (t + 1)) :=
    memActs hp (Doing.inStretch does (Nat.zero_le t) (by rw [Nat.zero_add]; exact Nat.lt_succ_self t))
  exact (supporterClosedGoneForGood hClosed (Doing.stretch does 0 (t + 1)) hEmpty hGoes).2
    p hMem (hNeeds p hSort)

/-- If every act with positive net yield in stock `s₂` requires `closed`, then from ANY
`closed`-extinct state `m` (with arbitrarily huge surplus of every other stock), no feasible course
ever increases `worth M kinds N s₂`. -/
theorem supporterExtinctionNoNetGain {M : Make Kind Stock P} {kinds : List Kind} {N : Nat}
    (fits : ∀ k, M.span k ≤ N + 1)
    {closed : Kind → Prop} (hClosed : SupporterClosed M closed)
    {s₂ : Stock}
    (hDeps : ∀ p, M.takes p s₂ < yields M kinds s₂ p → NeedsClosed M closed p)
    {m : Item Kind Stock → Nat} (hEmpty : ∀ k n, closed k → m (.part k n) = 0)
    {ls : List (List P)} (hGoes : (turns M kinds N).Goes ls m) :
    worth M kinds N s₂ ((turns M kinds N).run ls m) ≤ worth M kinds N s₂ m := by
  have hNoNeed := (supporterClosedGoneForGood hClosed ls hEmpty hGoes).2
  have hYieldLe : total (acts ls) (yields M kinds s₂) ≤
      total (acts ls) (fun p => M.takes p s₂) :=
    totalLe (acts ls) (fun p hp =>
      Nat.le_of_not_lt (fun hLt => hNoNeed p hp (hDeps p hLt)))
  have hBook := ((forming M kinds N).books (worthAdds M kinds N s₂)
    (fun x => Nat.le_of_eq (worthOlder M kinds N s₂ x)) ls (turnsGoes hGoes)).1
  rw [sumTaken, sumGiven fits, ← turnsRun ls m] at hBook
  exact leOfAddLeAddRight (total (acts ls) (yields M kinds s₂))
    (Nat.le_trans (Nat.add_le_add_left hYieldLe _) hBook)

/-- In the post-extinction restricted `Make` system, no `sort` act requiring `closed` is
sustainable and no `LocallySubstitutable` conversion into a `closed`-dependent stock `s₂` exists. -/
theorem postExtinctionNoSustainNoConvert {M : Make Kind Stock P} {kinds : List Kind}
    {closed : Kind → Prop} {sort : P → Prop} {s₁ s₂ : Stock}
    (hNeeds : ∀ p, sort p → NeedsClosed M closed p)
    (hDeps : ∀ p, M.takes p s₂ < yields M kinds s₂ p → NeedsClosed M closed p) :
    ¬ CanSustain (postExtinctionMake M closed) kinds (fun p => sort p.1) ∧
    ¬ LocallySubstitutable (postExtinctionMake M closed) kinds s₁ s₂ := by
  refine ⟨fun ⟨_, _, p, _, hSort⟩ => p.2 (hNeeds p.1 hSort), fun ⟨_, b, conv, hConv⟩ => ?_⟩
  have hLe : total conv (yields (postExtinctionMake M closed) kinds s₂) ≤
      total conv (fun p => (postExtinctionMake M closed).takes p s₂) :=
    totalLe conv (fun p _ =>
      Nat.le_of_not_lt (fun hLt => p.2 (hDeps p.1 hLt)))
  have hGt := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hConv.2.1) hConv.2.2.2.1
  exact Nat.not_lt_of_le hLe hGt

/-! ### Concrete Multi-Kind Witness on One `Make` System and Refutation of Static Scalar Pricing -/

/-- Three kinds: mutually dependent `bee` and `flower` (a 2-kind dependency closure), plus a free
background kind `lichen`. -/
inductive EcoKind
  | bee
  | flower
  | lichen

/-- Two stocks: raw substrate `raw` (`s₁`) and dependent product `nectar` (`s₂`). -/
inductive EcoStock
  | raw
  | nectar

/-- Three acts: `raiseBee` (needs `flower`), `raiseFlower` (needs `bee`, produces `nectar`), and
free `growLichen` (produces `raw`). -/
inductive EcoAct
  | raiseBee
  | raiseFlower
  | growLichen

def ecoKinds : List EcoKind := [.bee, .flower, .lichen]
def ecoStocks : List EcoStock := [.raw, .nectar]

/-- Concrete multi-kind, two-stock `Make` system contrasting reachable pre-extinction finite
conversion (`2 raw -> 2 nectar`) against irreversible post-extinction breakdown. -/
def ecoMake : Make EcoKind EcoStock EcoAct where
  span _ := 2
  brings
    | .flower, .nectar => 1
    | .lichen, .raw => 1
    | _, _ => 0
  takes
    | .raiseBee, .raw => 1
    | .raiseFlower, .raw => 1
    | .growLichen, .raw => 1
    | _, .nectar => 0
  gives _ _ := 0
  forms
    | .raiseBee, .bee => 1
    | .raiseFlower, .flower => 1
    | .growLichen, .lichen => 1
    | _, _ => 0
  free
    | .growLichen => True
    | _ => False
  supports
    | .flower, .raiseBee => True
    | .bee, .raiseFlower => True
    | _, _ => False

def ecoClosed (k : EcoKind) : Prop := k = .bee ∨ k = .flower

theorem ecoFits : ∀ k, ecoMake.span k ≤ 1 + 1 := fun _ => Nat.le_refl 2

/-- `ecoClosed = {.bee, .flower}` is a genuine 2-kind `SupporterClosed` dependency closure:
neither singleton `{.bee}` nor `{.flower}` is supporter-closed (explicitly excluding a 1-kind
`Beside` tautology). -/
theorem ecoClosedIsMultiKind :
    SupporterClosed ecoMake ecoClosed ∧
    ¬ SupporterClosed ecoMake (fun k => k = .bee) ∧
    ¬ SupporterClosed ecoMake (fun k => k = .flower) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hk hForm
    cases p <;> cases k <;> simp only [ecoMake] at hForm
    · exact ⟨fun h => h, fun j hj => by cases j <;> first | exact Or.inr rfl | exact False.elim hj⟩
    · exact absurd hForm (Nat.lt_irrefl 0)
    · exact absurd hForm (Nat.lt_irrefl 0)
    · exact absurd hForm (Nat.lt_irrefl 0)
    · exact ⟨fun h => h, fun j hj => by cases j <;> first | exact Or.inl rfl | exact False.elim hj⟩
    · exact absurd hForm (Nat.lt_irrefl 0)
    · exact absurd hForm (Nat.lt_irrefl 0)
    · exact absurd hForm (Nat.lt_irrefl 0)
    · cases hk with
      | inl h => exact EcoKind.noConfusion h
      | inr h => exact EcoKind.noConfusion h
  · intro hSingle
    have hBee := (hSingle .raiseBee .bee rfl (Nat.succ_pos 0)).2 .flower trivial
    exact EcoKind.noConfusion hBee
  · intro hSingle
    have hFlower := (hSingle .raiseFlower .flower rfl (Nat.succ_pos 0)).2 .bee trivial
    exact EcoKind.noConfusion hFlower

private theorem ecoConversionGroupWitness :
    ConversionGroup ecoMake ecoKinds .raw .nectar 2 2 [.raiseBee, .raiseFlower] := by
  refine ⟨fun p hp => ?_, Nat.succ_pos 1, by decide, by decide, fun s hNe => ?_⟩
  · cases hp with
    | head => exact Or.inr ⟨.raiseFlower, .flower, .tail _ (.head _), Nat.succ_pos 0, trivial, Nat.le_refl 2⟩
    | tail _ hp' =>
        cases hp' with
        | head => exact Or.inr ⟨.raiseBee, .bee, .head _, Nat.succ_pos 0, trivial, Nat.le_refl 2⟩
        | tail _ h => exact nomatch h
  · cases s with
    | raw => exact absurd rfl hNe
    | nectar => decide

def ecoFullGroup : List EcoAct := [.growLichen, .growLichen, .raiseBee, .raiseFlower]

private theorem ecoFullGroupRenews : Renews ecoMake ecoKinds ecoFullGroup := by
  refine ⟨fun p hp => ?_, fun s => ?_⟩
  · cases hp with
    | head => exact Or.inl trivial
    | tail _ hp =>
      cases hp with
      | head => exact Or.inl trivial
      | tail _ hp =>
        cases hp with
        | head => exact Or.inr ⟨.raiseFlower, .flower, .tail _ (.tail _ (.tail _ (.head _))),
            Nat.succ_pos 0, trivial, Nat.le_refl 2⟩
        | tail _ hp =>
          cases hp with
          | head => exact Or.inr ⟨.raiseBee, .bee, .tail _ (.tail _ (.head _)),
              Nat.succ_pos 0, trivial, Nat.le_refl 2⟩
          | tail _ h => exact nomatch h
  · cases s <;> decide

/-- Pre-extinction sustaining state of `ecoMake`: `standing ecoFullGroup` (`4` units of `raw`, `0`
`nectar`, live `bee`, `flower`, and `lichen` at ages `0, 1`). -/
def ecoPreState : Item EcoKind EcoStock → Nat :=
  Upkeep.total (standing ecoMake) ecoFullGroup

/-- Post-extinction state with `K` extra units of `raw`, `0` `nectar`, and `0` bees and flowers. -/
def ecoExtinctState (K : Nat) : Item EcoKind EcoStock → Nat
  | .stock .raw => ecoPreState (.stock .raw) + K
  | .stock .nectar => 0
  | .part .lichen n => ecoPreState (.part .lichen n)
  | .part .bee _ => 0
  | .part .flower _ => 0

private theorem ecoPreSustainsFlower :
    ReachablySustains ecoMake ecoKinds 1 ecoPreState (fun p => p = .raiseFlower) := by
  refine ⟨Doing.over [] ecoFullGroup [], renewsEndless ecoFits ecoFullGroupRenews, fun i => ?_⟩
  refine ⟨i, Nat.le_refl i, .raiseFlower, ?_, rfl⟩
  rw [overOne]
  exact .tail _ (.tail _ (.tail _ (.head _)))

private theorem ecoNectarDeps (p : EcoAct)
    (hLt : ecoMake.takes p .nectar < yields ecoMake ecoKinds .nectar p) :
    NeedsClosed ecoMake ecoClosed p := by
  cases p with
  | raiseFlower =>
      exact ⟨fun h => h, fun j hj => by cases j <;> first | exact Or.inl rfl | exact False.elim hj⟩
  | raiseBee => exact absurd hLt (by decide)
  | growLichen => exact absurd hLt (by decide)

private theorem ecoFlowerNeedsClosed (p : EcoAct) (h : p = .raiseFlower) :
    NeedsClosed ecoMake ecoClosed p := by
  subst h
  exact ⟨fun h => h, fun j hj => by cases j <;> first | exact Or.inl rfl | exact False.elim hj⟩

/-- **Main Theorem (Part II — Multi-Kind Extinction vs. Pre-Extinction Conversion on One `Make`):**
On the same `ecoMake` system with genuine 2-kind dependency closure `ecoClosed = {.bee, .flower}`:
1. **Pre-extinction:** `raw` and `nectar` have finite dynamic exchange rate `(2, 2)`,
   `LocallySubstitutable ecoMake ecoKinds .raw .nectar`, `CanSustain` holds, and `ecoPreState`
   reachably sustains `.raiseFlower`.
2. **Post-extinction:** for EVERY state `m` where `ecoClosed` has count `0` (regardless of how huge
   `m (.stock .raw)` is!), `m` cannot reachably sustain `.raiseFlower`, no feasible course from `m`
   ever increases `worth .nectar`, and the post-extinction system admits neither `CanSustain` for
   `.raiseFlower` nor `LocallySubstitutable` from `.raw` to `.nectar`. -/
theorem supporterExtinctionBreaksSubstitutability :
    (SupporterClosed ecoMake ecoClosed ∧
      ¬ SupporterClosed ecoMake (fun k => k = .bee) ∧
      ¬ SupporterClosed ecoMake (fun k => k = .flower)) ∧
    (DynamicConversionRate ecoMake ecoKinds 1 .raw .nectar 2 2 ∧
      LocallySubstitutable ecoMake ecoKinds .raw .nectar ∧
      CanSustain ecoMake ecoKinds (fun p => p = .raiseFlower) ∧
      ReachablySustains ecoMake ecoKinds 1 ecoPreState (fun p => p = .raiseFlower)) ∧
    (∀ m : Item EcoKind EcoStock → Nat, (∀ k n, ecoClosed k → m (.part k n) = 0) →
      ¬ ReachablySustains ecoMake ecoKinds 1 m (fun p => p = .raiseFlower) ∧
      ∀ ls, (turns ecoMake ecoKinds 1).Goes ls m →
        worth ecoMake ecoKinds 1 .nectar ((turns ecoMake ecoKinds 1).run ls m) ≤
          worth ecoMake ecoKinds 1 .nectar m) ∧
    (¬ CanSustain (postExtinctionMake ecoMake ecoClosed) ecoKinds (fun p => p.1 = .raiseFlower) ∧
      ¬ LocallySubstitutable (postExtinctionMake ecoMake ecoClosed) ecoKinds .raw .nectar) := by
  have hPost := postExtinctionNoSustainNoConvert (M := ecoMake) (kinds := ecoKinds)
    (closed := ecoClosed) (sort := fun p => p = .raiseFlower) (s₁ := .raw) (s₂ := .nectar)
    ecoFlowerNeedsClosed ecoNectarDeps
  refine ⟨ecoClosedIsMultiKind,
    ⟨(dynamicRateIffConversionGroup ecoFits .raw .nectar 2 2).mpr ⟨_, ecoConversionGroupWitness⟩,
     ⟨2, 2, [.raiseBee, .raiseFlower], ecoConversionGroupWitness⟩,
     ⟨ecoFullGroup, ecoFullGroupRenews, .raiseFlower, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩,
     ecoPreSustainsFlower⟩,
    fun m hEmpty =>
      ⟨supporterExtinctionKillsReachablySustains ecoClosedIsMultiKind.1 ecoFlowerNeedsClosed hEmpty,
       fun ls hGoes => supporterExtinctionNoNetGain ecoFits ecoClosedIsMultiKind.1 ecoNectarDeps hEmpty hGoes⟩,
    hPost⟩

/-! ### Refutation of Static Scalar Pricing and `Boundaries.ParamIndep` Instantiation (`独 ⊭`) -/

/-- Total static scalar valuation of a state's stocks under a fixed price vector `price : Stock → Nat`. -/
def stockValue (price : Stock → Nat) (stocks : List Stock) (m : Item Kind Stock → Nat) : Nat :=
  total stocks (fun s => price s * m (.stock s))

private theorem ecoExtinctEmpty (K : Nat) :
    ∀ k n, ecoClosed k → ecoExtinctState K (.part k n) = 0 := by
  intro k n hk
  cases hk with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

private theorem ecoExtinctWorthNectarZero (K : Nat) :
    worth ecoMake ecoKinds 1 .nectar (ecoExtinctState K) = 0 := by
  show 0 + ((0 + (0 + 0)) + ((0 + (0 + 0)) + ((0 + (0 + 0)) + 0))) = 0
  rfl

/-- **Main Theorem (Part II — Refutation of Static Scalar Pricing):**
1. **Blindspot wall for every static price `price : EcoStock → Nat`:** `ecoPreState` and
   `ecoExtinctState 0` have identical stocks and hence identical `stockValue`, so by
   `Boundaries.extractorBlindspotWall` no classifier factored through `stockValue price ecoStocks`
   can be both sound and complete for `ReachablySustains` on `ecoMake`.
2. **Threshold collapse under arbitrary surplus:** for every static price with `0 < price .raw` and
   every finite threshold `T : Nat`, `ecoExtinctState T` satisfies `T ≤ stockValue price ecoStocks`
   (with `0` nectar), yet still cannot sustain `.raiseFlower` or produce even `1` unit of `nectar`
   worth along any feasible course. -/
theorem noStaticScalarPriceTracksExtinction :
    (∀ (price : EcoStock → Nat) (clf : Nat → Prop),
      stockValue price ecoStocks ecoPreState = stockValue price ecoStocks (ecoExtinctState 0) ∧
      ¬ ((∀ m, ReachablySustains ecoMake ecoKinds 1 m (fun p => p = .raiseFlower) →
            clf (stockValue price ecoStocks m)) ∧
         (∀ m, clf (stockValue price ecoStocks m) →
            ReachablySustains ecoMake ecoKinds 1 m (fun p => p = .raiseFlower)))) ∧
    (∀ (price : EcoStock → Nat), 0 < price .raw → ∀ T : Nat,
      T ≤ stockValue price ecoStocks (ecoExtinctState T) ∧
      ecoExtinctState T (.stock .nectar) = 0 ∧
      ¬ ReachablySustains ecoMake ecoKinds 1 (ecoExtinctState T) (fun p => p = .raiseFlower) ∧
      ∀ ls, (turns ecoMake ecoKinds 1).Goes ls (ecoExtinctState T) →
        worth ecoMake ecoKinds 1 .nectar ((turns ecoMake ecoKinds 1).run ls (ecoExtinctState T)) = 0) := by
  constructor
  · intro price clf
    have hSameStocks : ∀ s : EcoStock, ecoPreState (.stock s) = ecoExtinctState 0 (.stock s) := by
      intro s
      cases s with
      | raw => show ecoPreState (.stock .raw) = ecoPreState (.stock .raw) + 0; rw [Nat.add_zero]
      | nectar => rfl
    have hWall := extractorBlindspotWall
      (Agree := fun a b : Item EcoKind EcoStock → Nat => ∀ s, a (.stock s) = b (.stock s))
      (TailProp := fun m => ReachablySustains ecoMake ecoKinds 1 m (fun p => p = .raiseFlower))
      (extract := stockValue price ecoStocks)
      (fun x y hEq => totalCongr (fun s => congrArg (price s * ·) (hEq s)) ecoStocks)
      hSameStocks ecoPreSustainsFlower
      (supporterExtinctionKillsReachablySustains ecoClosedIsMultiKind.1 ecoFlowerNeedsClosed
        (ecoExtinctEmpty 0))
    exact ⟨hWall.1, (hWall.2 clf).2.2⟩
  · intro price hPos T
    have hValGe : T ≤ stockValue price ecoStocks (ecoExtinctState T) := by
      show T ≤ price .raw * (ecoPreState (.stock .raw) + T) + (price .nectar * 0 + 0)
      have h1 : T ≤ price .raw * T := by
        have h := Nat.mul_le_mul_right T hPos
        rw [Nat.one_mul] at h
        exact h
      have h2 : price .raw * T ≤ price .raw * (ecoPreState (.stock .raw) + T) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left T _)
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_right _ _)
    refine ⟨hValGe, rfl,
      supporterExtinctionKillsReachablySustains ecoClosedIsMultiKind.1 ecoFlowerNeedsClosed
        (ecoExtinctEmpty T),
      fun ls hGoes => Nat.eq_zero_of_le_zero ?_⟩
    rw [← ecoExtinctWorthNectarZero T]
    exact supporterExtinctionNoNetGain ecoFits ecoClosedIsMultiKind.1 ecoNectarDeps
      (ecoExtinctEmpty T) hGoes

/-- Descriptive conversion-commensurability law independent of evaluative parameter `V`. -/
def descriptiveConversionLaw {V : Type v}
    (d : Make EcoKind EcoStock EcoAct × List EcoKind × EcoStock × EcoStock) (_ : V) : Prop :=
  LocallySubstitutable d.1 d.2.1 d.2.2.1 d.2.2.2

/-- Descriptive supporter-extinction law independent of evaluative parameter `V`. -/
def descriptiveExtinctionLaw {V : Type v} (m : Item EcoKind EcoStock → Nat) (_ : V) : Prop :=
  (∀ k n, ecoClosed k → m (.part k n) = 0) ∧
  ¬ ReachablySustains ecoMake ecoKinds 1 m (fun p => p = .raiseFlower)

/-- **Instantiation of `Boundaries.ParamIndep` (`独 ⊭`):** both the descriptive conversion law and
the descriptive supporter-extinction law are independent of any evaluative parameter `V`, and
therefore neither can entail any normative predicate `Ought : V → Prop` that fails at some rival
value `v₀ : V`. -/
theorem conversionAndExtinctionLawsCannotEntailOught {V : Type v}
    (Ought : V → Prop) {v₀ : V} (hFail : ¬ Ought v₀) :
    ParamIndep (descriptiveConversionLaw (V := V)) ∧
    ParamIndep (descriptiveExtinctionLaw (V := V)) ∧
    ¬ (∀ d v, descriptiveConversionLaw d v → Ought v) ∧
    ¬ (∀ m v, descriptiveExtinctionLaw m v → Ought v) := by
  have hIndConv : ParamIndep (descriptiveConversionLaw (V := V)) :=
    paramIndepOfDynamics _
  have hIndExt : ParamIndep (descriptiveExtinctionLaw (V := V)) :=
    paramIndepOfDynamics _
  have hConvHolds : descriptiveConversionLaw (ecoMake, ecoKinds, .raw, .nectar) v₀ :=
    ⟨2, 2, [.raiseBee, .raiseFlower], ecoConversionGroupWitness⟩
  have hExtHolds : descriptiveExtinctionLaw (ecoExtinctState 0) v₀ :=
    ⟨ecoExtinctEmpty 0,
     supporterExtinctionKillsReachablySustains ecoClosedIsMultiKind.1 ecoFlowerNeedsClosed
       (ecoExtinctEmpty 0)⟩
  exact ⟨hIndConv, hIndExt,
    hIndConv.cannotEntail hConvHolds hFail,
    hIndExt.cannotEntail hExtHolds hFail⟩

end StockConversionAndExtinction

end Dao.Core.SelfKeeping.CapacityAndConversion
