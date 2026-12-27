import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines

set_option autoImplicit false
set_option genInjectivity false

/-!
# Compositional Refinement–Delay Phase Dichotomy and Re-Revisable Rule Revision

Distinguishing more states helps when observation is instantaneous, yet can destroy control when
extra distinction adds latency past a drift deadline. Likewise, rescuing a doomed state by
removing a bad rule can permanently lock another state out of recovery unless a bounded escape
corridor survives.

**Main theorem.** `refinementDelayPhaseDichotomy`: under ordered observation refinements
`Refines`, a coarse window fails even without delay when it merges conflicting states, a fine
window succeeds instantaneously yet fails once its latency meets a `CutAt` drift deadline, and
an intermediate window inside the deadline succeeds whenever it admits a post-fixed choice set.

**Main theorem.** `sweetSpotIff`: a 1-step greatest-fixed-point unfolding combined with the
`CutAt` deadline rewrite: given an antitone margin cutoff `N`, a timed window `(w, τ)` admits
`CanKeep` at `s` iff `τ < N` and some action works across the entire `w`-fiber of `s` landing back
in `CanKeep` (the right-hand side retains `CanKeep`, so it is a recursive fixed-point condition).

**Main theorem.** `surgicalRevisionIff`: assuming `s₁` is initially doomed
(`¬ ViabilityKernel P G s₁`), `G` is double-negation stable, and `bad` is decidable on `P`-steps,
deleting `bad` strictly rescues `s₁` with a genuine deletion (`¬ ∀ x a y, P.step x a y → ¬ bad x a y`,
derived via `strictRescueRefutesNoDeletion`) and preserves a `B`-step escape corridor from `s₂` iff
`s₁` lies in a stable `G`-contained set whose every exiting `P`-edge belongs to `bad` and `s₂`
retains a `B`-step path inside the corridor avoiding `bad`.

## Source -> Transformation -> Cost Ledger

- **Observation & latency source:** external state distinction (`w`) and physical drift steps
  (`drift`) with exogenously assigned sensing/actuation delay `τ`.
- **Transformation:** choosing a coarsening inside the `CutAt` horizon (Section 1), and replacing
  a leaking transition by surgical edge deletion `removeEdge` (Section 2).
- **Cost:** finer distinction trades blindness against latency `τ`; surgical deletion avoids
  global lockout only by paying to distinguish the rescued origin from states that still depend on
  the deleted action label.

## Assumes / Does Not Show

- **Assumes.** Discrete memoryless choice (`CanKeep`), deterministic drift before actuation,
  exogenous window latencies `τ₁, τ₂, τ₃` (strict dominance of an intermediate window requires an
  external latency assignment `τ(wMid) < N ≤ τ(wFine)`), and explicitly supplied transition
  removals (`bad`) on a fixed carrier. Unlike conservative extensions with no step deletion,
  transitions on old states may be removed; unlike periodic cache unpacking, delay here acts on
  every decision cycle.
- **Does not show (`验 ⊭`, `独 ⊭`).** Finite-prefix logs cannot rule out late drift breaches
  (`delayPrefixAlarmMissesBreach` via `FiniteLog.splitPassesBad`). Nor does any descriptive law
  independent of an evaluative parameter select which trade-off between blindness, delay, and
  re-revision freedom ought to be chosen (`delayLawIndepOfPriority` via `Boundaries.ParamIndep`).
  This module does not model how a system discovers `bad` or chooses a new observation map in
  reality.
-/

namespace Dao.Core.Structure.RefinementDelayPhase

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines

universe u v w₁ w₂ w₃

/-! ## 1. Observation Refinement Ordering & Delayed Actuation -/

/-- `w₂` refines `w₁` when equal fine readings imply equal coarse readings. -/
def Refines {S : Type u} {O₁ : Type w₁} {O₂ : Type w₂}
    (w₁ : S → O₁) (w₂ : S → O₂) : Prop :=
  ∀ x y, w₂ x = w₂ y → w₁ x = w₁ y

theorem Refines.refl {S : Type u} {O : Type w₁} (w : S → O) : Refines w w :=
  fun _ _ h => h

theorem Refines.trans {S : Type u} {O₁ : Type w₁} {O₂ : Type w₂} {O₃ : Type w₃}
    {w₁ : S → O₁} {w₂ : S → O₂} {w₃ : S → O₃}
    (h₁₂ : Refines w₁ w₂) (h₂₃ : Refines w₂ w₃) : Refines w₁ w₃ :=
  fun x y h => h₁₂ x y (h₂₃ x y h)

theorem refinesOfFactor {S : Type u} {O₁ : Type w₁} {O₂ : Type w₂}
    {w₁ : S → O₁} {w₂ : S → O₂} (coarsen : O₂ → O₁)
    (hFactor : ∀ s, w₁ s = coarsen (w₂ s)) : Refines w₁ w₂ :=
  fun x y h => (hFactor x).trans ((congrArg coarsen h).trans (hFactor y).symm)

theorem refinesPreservesFiberSplit {S : Type u} {O₁ : Type w₁} {O₂ : Type w₂}
    {w₁ : S → O₁} {w₂ : S → O₂} {P : S → Prop}
    (hRef : Refines w₁ w₂) (hSplit : FiberSplit w₂ P) : FiberSplit w₁ P :=
  fiberSplitMapCoarsen hRef hSplit

/-- At identical process and guard, refining the observation window is monotone in `CanKeep`. -/
theorem refinesMonotoneCanKeep {S : Type u} {A : Type v} {O₁ : Type w₁} {O₂ : Type w₂}
    (P : Process S A) (G : S → Prop) {w₁ : S → O₁} {w₂ : S → O₂}
    (hRef : Refines w₁ w₂) {s : S}
    (hKeep : CanKeep ⟨P, w₁, G⟩ s) : CanKeep ⟨P, w₂, G⟩ s :=
  gfpMono (fun _ x ⟨a, ok⟩ => ⟨a, fun r hr => ok r (hRef x r hr)⟩) s hKeep

/-- A margin/drift plant: between sensing and actuation, `drift` runs uncontrollably; `actuate`
then applies the chosen action; `margin` must stay at or above `floor`. -/
structure DriftPlant (S : Type u) (A : Type v) where
  drift : S → S
  actuate : S → A → S
  margin : S → Nat
  floor : Nat

/-- Iterate uncontrollable drift `k` times before actuation lands. -/
def driftIter {S : Type u} {A : Type v} (M : DriftPlant S A) : Nat → S → S
  | 0, s => s
  | k + 1, s => M.drift (driftIter M k s)

/-- Guard for delay `τ`: margin stays at or above `floor` throughout all `τ` drift steps. -/
def delayGuard {S : Type u} {A : Type v} (M : DriftPlant S A) (τ : Nat) (s : S) : Prop :=
  ∀ k, k ≤ τ → M.floor ≤ M.margin (driftIter M k s)

/-- Delayed actuation process: action chosen from reading at time `t` lands after `τ` drifts. -/
def delayProcess {S : Type u} {A : Type v} (M : DriftPlant S A) (τ : Nat) : Process S A where
  step s a t := t = M.actuate (driftIter M τ s) a

/-- Combined `Triple` for memoryless control of `M` through window `w` at latency `τ`. -/
def delayTriple {S : Type u} {A : Type v} {O : Type w₁}
    (M : DriftPlant S A) (w : S → O) (τ : Nat) : Triple S A O where
  proc := delayProcess M τ
  window := w
  guard := delayGuard M τ

theorem delayGuardMono {S : Type u} {A : Type v} (M : DriftPlant S A) {τ₁ τ₂ : Nat}
    (hLe : τ₁ ≤ τ₂) {s : S} (hG : delayGuard M τ₂ s) : delayGuard M τ₁ s :=
  fun k hk => hG k (Nat.le_trans hk hLe)

theorem delayGuardIffLtCutAt {S : Type u} {A : Type v} (M : DriftPlant S A) {s : S} {N τ : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N) :
    delayGuard M τ s ↔ τ < N :=
  ⟨fun hG => (hCut.iffLt hAnti).mp (hG τ (Nat.le_refl τ)),
   fun hLt _ hk => (hCut.iffLt hAnti).mpr (Nat.lt_of_le_of_lt hk hLt)⟩

theorem delayGuardFailsOfCutAt {S : Type u} {A : Type v} (M : DriftPlant S A) {s : S} {N τ : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N)
    (hLate : N ≤ τ) : ¬ delayGuard M τ s :=
  fun hG => Nat.not_lt_of_ge hLate ((delayGuardIffLtCutAt M hAnti hCut).mp hG)

/-- Margin history induced by uncontrollable drift from `s` (for `Deadlines.NoReturnAt`). -/
def driftCourse {S : Type u} {A : Type v} (M : DriftPlant S A) (s : S) : Nat → Unit → Nat :=
  fun k _ => M.margin (driftIter M k s)

/-- Viability predicate on a margin history: margin stays at or above `floor` forever. -/
def floorViable (floor : Nat) (l : Nat → Unit → Nat) : Prop :=
  ∀ k, floor ≤ l k ()

theorem noReturnBlocksDelay {S : Type u} {A : Type v} {O : Type w₁}
    (M : DriftPlant S A) (w : S → O)
    {feasible : (Nat → Unit → Nat) → Prop} {s : S} {N τ : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N)
    (hNoRet : NoReturnAt feasible (floorViable M.floor) (driftCourse M s) N)
    (hLate : N ≤ τ) :
    ¬ Recoverable feasible (floorViable M.floor) (driftCourse M s) τ ∧
    ¬ delayGuard M τ s ∧
    ¬ CanKeep (delayTriple M w τ) s := by
  have hNotRec : ¬ Recoverable feasible (floorViable M.floor) (driftCourse M s) τ :=
    fun hRec => Nat.not_lt_of_ge hLate (hNoRet.recoverableIff.mp hRec)
  have hNotGuard : ¬ delayGuard M τ s := delayGuardFailsOfCutAt M hAnti hCut hLate
  have hNotKeep : ¬ CanKeep (delayTriple M w τ) s := fun hKeep =>
    let ⟨_, ok⟩ := (gfpFixed (chooseOpMono (delayTriple M w τ)) s).mp hKeep
    hNotGuard (ok s rfl).1
  exact ⟨hNotRec, hNotGuard, hNotKeep⟩

/-- Any `Observation.FiberSplit` on `delayGuard M τ` refutes `CanKeep` at the safe partner. -/
theorem fiberSplitOnGuardRefutesCanKeep {S : Type u} {A : Type v} {O : Type w₁}
    (M : DriftPlant S A) (w : S → O) (τ : Nat)
    (hSplit : FiberSplit w (delayGuard M τ)) :
    ∃ s, delayGuard M τ s ∧ ¬ CanKeep (delayTriple M w τ) s :=
  let ⟨s₁, s₂, hEq, hSafe, hUnsafe⟩ := hSplit
  ⟨s₁, hSafe, fun hKeep =>
    let ⟨_, ok⟩ := (gfpFixed (chooseOpMono (delayTriple M w τ)) s₁).mp hKeep
    hUnsafe (ok s₂ hEq).1⟩

/-- Merging two states that admit no single safe action under delay `τ` refutes `CanKeep`. -/
theorem fiberConflictRefutesCanKeep {S : Type u} {A : Type v} {O : Type w₁}
    (M : DriftPlant S A) (w : S → O) (τ : Nat) {s₁ s₂ : S}
    (hEq : w s₁ = w s₂)
    (hNoCommon : ∀ a : A, ¬ (delayGuard M τ s₁ ∧ delayGuard M τ s₂ ∧
      CanKeep (delayTriple M w τ) (M.actuate (driftIter M τ s₁) a) ∧
      CanKeep (delayTriple M w τ) (M.actuate (driftIter M τ s₂) a))) :
    ¬ CanKeep (delayTriple M w τ) s₁ := fun hKeep =>
  let ⟨a, ok⟩ := (gfpFixed (chooseOpMono (delayTriple M w τ)) s₁).mp hKeep
  hNoCommon a
    ⟨(ok s₁ rfl).1, (ok s₂ hEq).1, (ok s₁ rfl).2.2 _ rfl, (ok s₂ hEq).2.2 _ rfl⟩

/-- **Exact 1-step greatest-fixed-point sweet-spot unfolding (`sweetSpotIff`):**
given an antitone margin cutoff `N` at `s`, `(w, τ)` keeps `s` viable iff `τ < N` and some single
action satisfies the delayed guard and lands inside `CanKeep` across every state sharing `w s`.
Because `CanKeep` recurs on the right-hand side, this is a 1-step fixed-point unfolding plus the
`CutAt` deadline rewrite rather than a non-recursive formula. -/
theorem sweetSpotIff {S : Type u} {A : Type v} {O : Type w₁}
    (M : DriftPlant S A) (w : S → O) (τ N : Nat) (s : S)
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N) :
    CanKeep (delayTriple M w τ) s ↔
      τ < N ∧ ∃ a : A, ∀ r, w s = w r →
        delayGuard M τ r ∧ CanKeep (delayTriple M w τ) (M.actuate (driftIter M τ r) a) := by
  constructor
  · intro hKeep
    obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (delayTriple M w τ)) s).mp hKeep
    have hLt : τ < N := (delayGuardIffLtCutAt M hAnti hCut).mp (ok s rfl).1
    exact ⟨hLt, a, fun r hr => ⟨(ok r hr).1, (ok r hr).2.2 _ rfl⟩⟩
  · rintro ⟨_, a, ok⟩
    exact (gfpFixed (chooseOpMono (delayTriple M w τ)) s).mpr
      ⟨a, fun r hr => ⟨(ok r hr).1, ⟨_, rfl⟩, fun t ht => ht ▸ (ok r hr).2⟩⟩

/-- **Compositional Refinement–Delay Phase Dichotomy:**
for ordered refinements `w₁ ≤ w₂ ≤ w₃` with latencies `τ₁, τ₂, τ₃` and drift cutoff `N`:
1. Coarse `w₁` fails even at zero delay when it merges conflicting states.
2. Fine `w₃` succeeds at zero delay (whenever `w₂` does) yet fails once `τ₃ ≥ N`.
3. Intermediate `w₂` inside the deadline (`τ₂ < N`) with a fiber-valid action landing in `CanKeep`
   strictly dominates both `w₁` (at `τ₁ = 0`) and `w₃` (at `τ₃`). -/
theorem refinementDelayPhaseDichotomy
    {S : Type u} {A : Type v} {O₁ : Type w₁} {O₂ : Type w₂} {O₃ : Type w₃}
    (M : DriftPlant S A)
    {w₁ : S → O₁} {w₂ : S → O₂} {w₃ : S → O₃}
    (hRef₁₂ : Refines w₁ w₂) (hRef₂₃ : Refines w₂ w₃)
    {s s' : S} {N τ₂ τ₃ : Nat}
    (hAnti : AntitoneNat (fun k => M.floor ≤ M.margin (driftIter M k s)))
    (hCut : CutAt (fun k => M.floor ≤ M.margin (driftIter M k s)) N)
    (hCoarseEq : w₁ s = w₁ s')
    (hCoarseConflict : ∀ a : A, ¬ (delayGuard M 0 s ∧ delayGuard M 0 s' ∧
      CanKeep (delayTriple M w₁ 0) (M.actuate s a) ∧
      CanKeep (delayTriple M w₁ 0) (M.actuate s' a)))
    (hFineLate : N ≤ τ₃)
    (hMidKeepZero : CanKeep (delayTriple M w₂ 0) s)
    (hMidLt : τ₂ < N)
    (hMidAct : ∃ a : A, ∀ r, w₂ s = w₂ r →
      delayGuard M τ₂ r ∧ CanKeep (delayTriple M w₂ τ₂) (M.actuate (driftIter M τ₂ r) a)) :
    Refines w₁ w₃ ∧
    ¬ CanKeep (delayTriple M w₁ 0) s ∧
    CanKeep (delayTriple M w₃ 0) s ∧
    ¬ CanKeep (delayTriple M w₃ τ₃) s ∧
    CanKeep (delayTriple M w₂ τ₂) s :=
  ⟨hRef₁₂.trans hRef₂₃,
   fiberConflictRefutesCanKeep M w₁ 0 hCoarseEq hCoarseConflict,
   refinesMonotoneCanKeep (delayProcess M 0) (delayGuard M 0) hRef₂₃ hMidKeepZero,
   fun hKeep => Nat.not_lt_of_ge hFineLate ((sweetSpotIff M w₃ τ₃ N s hAnti hCut).mp hKeep).1,
   (sweetSpotIff M w₂ τ₂ N s hAnti hCut).mpr ⟨hMidLt, hMidAct⟩⟩

/-! ### Concrete Non-Vacuous Phase-Dominance Witness & Boundary Sharpness -/

/-- State with safety-relevant `kind`, irrelevant nuisance bit `detail`, and depleting `margin`. -/
structure PhaseState where
  kind : Bool
  detail : Bool
  margin : Nat

/-- Concrete drift plant: each drift drops `margin` by `1`; choosing `a = kind` restores `margin`
to `2`, while the opposite action drops `margin` to `0`; safety floor is `1`. -/
def phasePlant : DriftPlant PhaseState Bool where
  drift s := ⟨s.kind, s.detail, s.margin - 1⟩
  actuate s a := ⟨s.kind, s.detail, if a = s.kind then 2 else 0⟩
  margin s := s.margin
  floor := 1

/-- Blind coarse window: reads only `margin`. -/
def wCoarse (s : PhaseState) : Nat := s.margin

/-- Intermediate sweet-spot window: reads `(kind, margin)`, dropping nuisance `detail`. -/
def wMid (s : PhaseState) : Bool × Nat := (s.kind, s.margin)

/-- Fully informed fine window: reads `(kind, detail, margin)`. -/
def wFine (s : PhaseState) : Bool × Bool × Nat := (s.kind, s.detail, s.margin)

theorem phaseRefinements : Refines wCoarse wMid ∧ Refines wMid wFine :=
  ⟨refinesOfFactor Prod.snd (fun _ => rfl),
   refinesOfFactor (fun p => (p.1, p.2.2)) (fun _ => rfl)⟩

theorem phaseStartCutAt :
    let s₀ : PhaseState := ⟨true, false, 2⟩
    AntitoneNat (fun k => phasePlant.floor ≤ phasePlant.margin (driftIter phasePlant k s₀)) ∧
    CutAt (fun k => phasePlant.floor ≤ phasePlant.margin (driftIter phasePlant k s₀)) 2 := by
  have hIter : ∀ k : Nat, (driftIter phasePlant k ⟨true, false, 2⟩).margin = 2 - k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (driftIter phasePlant k ⟨true, false, 2⟩).margin - 1 = 2 - (k + 1)
      rw [ih, subSub]
  refine ⟨fun m n hLe hHold => ?_, ?_, ?_⟩
  · change 1 ≤ (driftIter phasePlant m ⟨true, false, 2⟩).margin
    change 1 ≤ (driftIter phasePlant n ⟨true, false, 2⟩).margin at hHold
    rw [hIter] at hHold ⊢
    exact Nat.le_trans hHold (subAntitone 2 hLe)
  · change ¬ (1 ≤ (driftIter phasePlant 2 ⟨true, false, 2⟩).margin)
    rw [hIter]; exact fun h => Nat.not_succ_le_zero 0 h
  · intro n hn
    change 1 ≤ (driftIter phasePlant n ⟨true, false, 2⟩).margin
    rw [hIter]
    match n with
    | 0 => exact Nat.succ_le_succ (Nat.zero_le 1)
    | 1 => exact Nat.le_refl 1
    | k + 2 => exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 2 k))

theorem phaseMidCanKeepAt (τ : Nat) (hLe : τ ≤ 1) (s : PhaseState) (hm : s.margin = 2) :
    CanKeep (delayTriple phasePlant wMid τ) s := by
  refine (canKeepIff (delayTriple phasePlant wMid τ) s).mpr
    ⟨fun x => x.margin = 2, hm, fun r hr => ⟨r.kind, fun x hx => ?_⟩⟩
  have hKind : x.kind = r.kind := (congrArg Prod.fst hx).symm
  have hMarg : x.margin = 2 := (congrArg Prod.snd hx).symm.trans hr
  have hIter : ∀ k : Nat, (driftIter phasePlant k x).margin = 2 - k := by
    intro k
    induction k with
    | zero => exact hMarg
    | succ k ih =>
      change (driftIter phasePlant k x).margin - 1 = 2 - (k + 1)
      rw [ih, subSub]
  have hGuard : delayGuard phasePlant τ x := fun k hk => by
    change 1 ≤ (driftIter phasePlant k x).margin
    rw [hIter]
    have hk1 : k ≤ 1 := Nat.le_trans hk hLe
    match k with
    | 0 => exact Nat.succ_le_succ (Nat.zero_le 1)
    | 1 => exact Nat.le_refl 1
    | j + 2 => exact absurd (Nat.le_of_succ_le_succ hk1) (Nat.not_succ_le_zero j)
  have hDriftKind : ∀ k : Nat, (driftIter phasePlant k x).kind = x.kind := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  refine ⟨hGuard, ⟨_, rfl⟩, fun t ht => ?_⟩
  subst ht
  change (if r.kind = (driftIter phasePlant τ x).kind then 2 else 0) = 2
  rw [hDriftKind, hKind, itePos' rfl]

/-- **Concrete sweet-spot dominance with sharpness at both boundaries:**
at `s₀ := ⟨true, false, 2⟩`:
1. `wCoarse` fails even at `τ = 0` (blindness boundary).
2. `wMid` at `τ = 1` succeeds forever (`CanKeep`).
3. `wFine` succeeds at `τ = 1` yet fails at `τ = 2` (delay boundary `N = 2`).
4. Increasing `wMid`'s own latency from `1` to `2` also breaks `CanKeep`, confirming that crossing
   `N = 2` — not the `detail` bit — causes the phase collapse. -/
theorem intermediateWindowDominatesWitness :
    let s₀ : PhaseState := ⟨true, false, 2⟩
    (Refines wCoarse wMid ∧ Refines wMid wFine) ∧
    (∃ x y, wCoarse x = wCoarse y ∧ wMid x ≠ wMid y) ∧
    (∃ x y, wMid x = wMid y ∧ wFine x ≠ wFine y) ∧
    ¬ CanKeep (delayTriple phasePlant wCoarse 0) s₀ ∧
    CanKeep (delayTriple phasePlant wMid 1) s₀ ∧
    CanKeep (delayTriple phasePlant wFine 1) s₀ ∧
    ¬ CanKeep (delayTriple phasePlant wMid 2) s₀ ∧
    ¬ CanKeep (delayTriple phasePlant wFine 2) s₀ := by
  have ⟨hAnti, hCut⟩ := phaseStartCutAt
  have hCoarseFail : ¬ CanKeep (delayTriple phasePlant wCoarse 0) ⟨true, false, 2⟩ := by
    refine fiberConflictRefutesCanKeep phasePlant wCoarse 0 (s₂ := ⟨false, false, 2⟩) rfl ?_
    intro a ⟨_, _, h1, h2⟩
    cases a with
    | true =>
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (delayTriple phasePlant wCoarse 0)) _).mp h2
      exact Nat.not_succ_le_zero 0 ((ok ⟨false, false, 0⟩ rfl).1 0 (Nat.le_refl 0))
    | false =>
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (delayTriple phasePlant wCoarse 0)) _).mp h1
      exact Nat.not_succ_le_zero 0 ((ok ⟨true, false, 0⟩ rfl).1 0 (Nat.le_refl 0))
  have hMid1 : CanKeep (delayTriple phasePlant wMid 1) ⟨true, false, 2⟩ :=
    phaseMidCanKeepAt 1 (Nat.le_refl 1) ⟨true, false, 2⟩ rfl
  have hFine1 : CanKeep (delayTriple phasePlant wFine 1) ⟨true, false, 2⟩ :=
    refinesMonotoneCanKeep (delayProcess phasePlant 1) (delayGuard phasePlant 1)
      phaseRefinements.2 hMid1
  have hMid2 : ¬ CanKeep (delayTriple phasePlant wMid 2) ⟨true, false, 2⟩ :=
    fun h => Nat.not_lt_of_ge (Nat.le_refl 2)
      ((sweetSpotIff phasePlant wMid 2 2 ⟨true, false, 2⟩ hAnti hCut).mp h).1
  have hFine2 : ¬ CanKeep (delayTriple phasePlant wFine 2) ⟨true, false, 2⟩ :=
    fun h => Nat.not_lt_of_ge (Nat.le_refl 2)
      ((sweetSpotIff phasePlant wFine 2 2 ⟨true, false, 2⟩ hAnti hCut).mp h).1
  refine ⟨phaseRefinements,
    ⟨⟨true, false, 2⟩, ⟨false, false, 2⟩, rfl, fun h => Bool.noConfusion (congrArg Prod.fst h)⟩,
    ⟨⟨true, false, 2⟩, ⟨true, true, 2⟩, rfl,
      fun h => Bool.noConfusion (congrArg (fun p => p.2.1) h)⟩,
    hCoarseFail, hMid1, hFine1, hMid2, hFine2⟩

/-! ## 2. True Non-Conservative Rule Revision & Bounded Re-Revisability -/

/-- A non-conservative revision on a fixed carrier genuinely removes at least one old transition. -/
structure NonConservativeRevision {S : Type u} {A : Type v} (P₁ P₂ : Process S A) : Prop where
  removedWitness : ∃ s a t, P₁.step s a t ∧ ¬ P₂.step s a t

/-- No non-conservative revision admits an identity-embedding conservative carrier expansion. -/
theorem nonConservativeNotIdExpansion {S : Type u} {A : Type v} {P₁ P₂ : Process S A}
    (hRev : NonConservativeRevision P₁ P₂) :
    ¬ ∀ s a t, P₁.step s a t → P₂.step s a t := by
  intro hPres
  obtain ⟨s, a, t, hOld, hNotNew⟩ := hRev.removedWitness
  exact hNotNew (hPres s a t hOld)

/-- Surgical edge removal: delete exactly the transitions satisfying `bad`. -/
def removeEdge {S : Type u} {A : Type v} (P : Process S A)
    (bad : S → A → S → Prop) : Process S A where
  step s a t := P.step s a t ∧ ¬ bad s a t

/-- `P₂` strictly rescues `s` into `ViabilityKernel` for guard `G`. -/
def StrictlyRescues {S : Type u} {A : Type v} (P₁ P₂ : Process S A) (G : S → Prop) (s : S) : Prop :=
  ¬ ViabilityKernel P₁ G s ∧ ViabilityKernel P₂ G s

/-- `ViabilityKernel` inherits double-negation stability pointwise from its guard `G`. -/
theorem viabilityKernelStable {S : Type u} {A : Type v} (P : Process S A) {G : S → Prop}
    (hStable : ∀ x, ¬¬ G x → G x) :
    ∀ x, ¬¬ ViabilityKernel P G x → ViabilityKernel P G x :=
  fun _ hnn t ht => hStable t fun hng => hnn fun hk => hng (hk t ht)

/-- Without decidability, any strict rescue under `removeEdge P bad` refutes the claim that no
transition was removed. -/
theorem strictRescueRefutesNoDeletion {S : Type u} {A : Type v}
    (P : Process S A) (bad : S → A → S → Prop) (G : S → Prop) {s : S}
    (hResc : StrictlyRescues P (removeEdge P bad) G s) :
    ¬ ∀ x a y, P.step x a y → ¬ bad x a y := by
  intro hNone
  obtain ⟨K, hKs, hCert⟩ := kernelIffCert.mp hResc.2
  have hInv : Invariant P K := fun x a y hStep hx =>
    hCert.closed x a y ⟨hStep, hNone x a y hStep⟩ hx
  exact hResc.1 (ViabilityCert.kernel ⟨hCert.within, hInv⟩ hKs)

/-- Given an explicit breach trace in `P` and decidable removal predicate `bad`, rescuing `s`
under `removeEdge P bad` constructively extracts a genuine deleted transition. -/
theorem traceBreachForcesNonConservative {S : Type u} {A : Type v}
    (P : Process S A) (bad : S → A → S → Prop) (G : S → Prop)
    (hDecBad : ∀ x a y, P.step x a y → bad x a y ∨ ¬ bad x a y)
    {s t : S} {w : List A} (hTrace : Trace P s w t) (hBreach : ¬ G t)
    (hResc : ViabilityKernel (removeEdge P bad) G s) :
    NonConservativeRevision P (removeEdge P bad) := by
  induction hTrace with
  | nil u => exact False.elim (hBreach (hResc u (Reach.refl _ _)))
  | @cons x m u a as hStep _ ih =>
    cases hDecBad x a m hStep with
    | inl hBad => exact ⟨⟨x, a, m, hStep, fun h => h.2 hBad⟩⟩
    | inr hNotBad =>
      exact ih hBreach fun v hr => hResc v (Reach.trans (Reach.ofStep ⟨hStep, hNotBad⟩) hr)

/-- Bounded escape corridor: reach `Target` in at most `B` steps while remaining inside `Corridor`
(e.g., reaching a safe checkpoint or re-revision port without permanent lockout). -/
inductive BoundedEscape {S : Type u} {A : Type v} (P : Process S A)
    (Corridor Target : S → Prop) : Nat → S → Prop where
  | done {B s} : Corridor s → Target s → BoundedEscape P Corridor Target B s
  | step {B s a m} : Corridor s → P.step s a m →
      BoundedEscape P Corridor Target B m → BoundedEscape P Corridor Target (B + 1) s

/-- Bounded escape in `P` that never traverses any edge in `bad`. -/
inductive BoundedEscapeAvoiding {S : Type u} {A : Type v} (P : Process S A)
    (bad : S → A → S → Prop) (Corridor Target : S → Prop) : Nat → S → Prop where
  | done {B s} : Corridor s → Target s → BoundedEscapeAvoiding P bad Corridor Target B s
  | step {B s a m} : Corridor s → P.step s a m → ¬ bad s a m →
      BoundedEscapeAvoiding P bad Corridor Target B m →
      BoundedEscapeAvoiding P bad Corridor Target (B + 1) s

theorem boundedEscapeRemoveEdgeIff {S : Type u} {A : Type v}
    (P : Process S A) (bad : S → A → S → Prop) (Corridor Target : S → Prop)
    (B : Nat) (s : S) :
    BoundedEscape (removeEdge P bad) Corridor Target B s ↔
      BoundedEscapeAvoiding P bad Corridor Target B s := by
  constructor
  · intro h
    induction h with
    | done hc ht => exact .done hc ht
    | step hc hst _ ih => exact .step hc hst.1 hst.2 ih
  · intro h
    induction h with
    | done hc ht => exact .done hc ht
    | step hc hst hnb _ ih => exact .step hc ⟨hst, hnb⟩ ih

/-- A closed trap disjoint from `Target` permanently blocks `BoundedEscape` for every bound `B`. -/
theorem closedTrapBlocksEscape {S : Type u} {A : Type v} {P : Process S A}
    {Corridor Target Trap : S → Prop}
    (hClosed : Closed (stepRel P) Trap) (hDisj : ∀ u, Trap u → ¬ Target u) :
    ∀ B s, Trap s → ¬ BoundedEscape P Corridor Target B s
  | _, _, hs, .done _ ht => hDisj _ hs ht
  | B + 1, _, hs, .step _ hst rest =>
    closedTrapBlocksEscape hClosed hDisj B _ (hClosed _ hs _ ⟨_, hst⟩) rest

/-- **Constructive characterization of strict surgical rescue with preserved re-revision corridor:**
assuming `s₁` is initially doomed (`¬ ViabilityKernel P G s₁`), `G` is double-negation stable, and
`bad` is decidable on `P`-steps, removing `bad` strictly rescues `s₁` into `ViabilityKernel`,
performs a genuine deletion (`¬ ∀ x a y, P.step x a y → ¬ bad x a y`), and preserves a `B`-step
escape corridor from `s₂` to `Target` iff (i) `s₁` sits in a double-negation-stable `G`-contained
set whose every exiting `P`-edge belongs to `bad`, and (ii) `s₂` retains a `B`-step `P`-escape
inside `Corridor` that avoids every edge in `bad`. -/
theorem surgicalRevisionIff {S : Type u} {A : Type v}
    (P : Process S A) (bad : S → A → S → Prop) (G Corridor Target : S → Prop)
    (hGStable : ∀ x, ¬¬ G x → G x)
    (hDecBad : ∀ x a y, P.step x a y → bad x a y ∨ ¬ bad x a y)
    (B : Nat) (s₁ s₂ : S) (hDoomed : ¬ ViabilityKernel P G s₁) :
    (StrictlyRescues P (removeEdge P bad) G s₁ ∧
      (¬ ∀ x a y, P.step x a y → ¬ bad x a y) ∧
      BoundedEscape (removeEdge P bad) Corridor Target B s₂) ↔
    (∃ K : S → Prop, (∀ y, ¬¬ K y → K y) ∧ K s₁ ∧ (∀ x, K x → G x) ∧
      (∀ x a y, P.step x a y → K x → ¬ K y → bad x a y)) ∧
    BoundedEscapeAvoiding P bad Corridor Target B s₂ := by
  constructor
  · rintro ⟨hStrict, _, hEsc⟩
    let K := ViabilityKernel (removeEdge P bad) G
    have hCert := kernelCert (removeEdge P bad) G
    refine ⟨⟨K, viabilityKernelStable (removeEdge P bad) hGStable, hStrict.2, hCert.within, ?_⟩,
      (boundedEscapeRemoveEdgeIff P bad Corridor Target B s₂).mp hEsc⟩
    intro x a y hStep hx hny
    cases hDecBad x a y hStep with
    | inl hBad => exact hBad
    | inr hNotBad => exact absurd (hCert.closed x a y ⟨hStep, hNotBad⟩ hx) hny
  · rintro ⟨⟨K, hKStable, hKs, hWithin, hCut⟩, hAvoid⟩
    have hViab : ViabilityKernel (removeEdge P bad) G s₁ :=
      ViabilityCert.kernel (P := removeEdge P bad)
        ⟨hWithin, fun x a y hRem hx =>
          hKStable y fun hny => hRem.2 (hCut x a y hRem.1 hx hny)⟩
        hKs
    have hStrict : StrictlyRescues P (removeEdge P bad) G s₁ := ⟨hDoomed, hViab⟩
    exact ⟨hStrict, strictRescueRefutesNoDeletion P bad G hStrict,
      (boundedEscapeRemoveEdgeIff P bad Corridor Target B s₂).mpr hAvoid⟩

/-! ### Sharpness Counterexample: Naive Global Rule Deletion Locks Out Case 2 -/

/-- Four states distinguishing rescue case 1 (`rescue`), recovery hub (`safeHub`), case 2
(`case2`), and failure (`bad`). -/
inductive RevState where
  | rescue
  | safeHub
  | case2
  | bad

/-- Two actions: `actFix` (dangerous at `rescue`, sole escape at `case2`) and `actEsc`. -/
inductive RevAct where
  | actFix
  | actEsc

/-- Base process before revision (`Bool`-backed with exhaustive cases for constructive reduction). -/
def revBaseStepBool (s : RevState) (a : RevAct) (t : RevState) : Bool :=
  match s with
  | .rescue => match a with
    | .actFix => match t with
      | .rescue => false | .safeHub => false | .case2 => false | .bad => true
    | .actEsc => match t with
      | .rescue => false | .safeHub => true | .case2 => false | .bad => false
  | .safeHub => match a with
    | .actFix => false
    | .actEsc => match t with
      | .rescue => false | .safeHub => true | .case2 => false | .bad => false
  | .case2 => match a with
    | .actFix => match t with
      | .rescue => false | .safeHub => true | .case2 => false | .bad => false
    | .actEsc => match t with
      | .rescue => false | .safeHub => false | .case2 => true | .bad => false
  | .bad => match t with
    | .rescue => false | .safeHub => false | .case2 => false | .bad => true

def revBaseProc : Process RevState RevAct where
  step s a t := revBaseStepBool s a t = true

def revGuard (s : RevState) : Prop := s ≠ .bad
def revTarget (s : RevState) : Prop := s = .safeHub

/-- Naive global deletion: removes the entire `actFix` action everywhere. -/
def badNaive (_ : RevState) (a : RevAct) (_ : RevState) : Prop := a = .actFix

/-- Targeted surgical deletion: removes only the leaking step `rescue --actFix--> bad`. -/
def badTargeted (s : RevState) (a : RevAct) (t : RevState) : Prop :=
  s = .rescue ∧ a = .actFix ∧ t = .bad

/-- **Sharpness witness (`naiveFixLocksOutCase2Witness`):**
1. Before revision, `rescue` is doomed (can hit `bad`).
2. Naive global removal of `actFix` is a genuine `NonConservativeRevision` that strictly rescues
   `rescue` into `ViabilityKernel`, **yet** permanently locks `case2` out of `safeHub` for every
   bound `B : Nat`.
3. Targeted surgical removal of `(rescue, actFix, bad)` is also a genuine `NonConservativeRevision`
   that strictly rescues `rescue` **and** keeps `case2`'s 1-step escape corridor to `safeHub`. -/
theorem naiveFixLocksOutCase2Witness :
    ¬ ViabilityKernel revBaseProc revGuard .rescue ∧
    NonConservativeRevision revBaseProc (removeEdge revBaseProc badNaive) ∧
    StrictlyRescues revBaseProc (removeEdge revBaseProc badNaive) revGuard .rescue ∧
    (∀ B, ¬ BoundedEscape (removeEdge revBaseProc badNaive) revGuard revTarget B .case2) ∧
    NonConservativeRevision revBaseProc (removeEdge revBaseProc badTargeted) ∧
    StrictlyRescues revBaseProc (removeEdge revBaseProc badTargeted) revGuard .rescue ∧
    BoundedEscape (removeEdge revBaseProc badTargeted) revGuard revTarget 1 .case2 := by
  have hDoomed : ¬ ViabilityKernel revBaseProc revGuard .rescue := fun h =>
    h .bad (Reach.ofStep (a := .actFix) rfl) rfl
  have hNaiveRev : NonConservativeRevision revBaseProc (removeEdge revBaseProc badNaive) :=
    ⟨⟨.rescue, .actFix, .bad, rfl, fun h => h.2 rfl⟩⟩
  have hTargRev : NonConservativeRevision revBaseProc (removeEdge revBaseProc badTargeted) :=
    ⟨⟨.rescue, .actFix, .bad, rfl, fun h => h.2 ⟨rfl, rfl, rfl⟩⟩⟩
  have hNaiveRescue : ViabilityKernel (removeEdge revBaseProc badNaive) revGuard .rescue :=
    ViabilityCert.kernel (K := fun s => s = .rescue ∨ s = .safeHub)
      ⟨fun s hs => hs.elim (fun e => by subst e; exact fun h => nomatch h)
          (fun e => by subst e; exact fun h => nomatch h),
       fun s a t hRem hs => by
         have hStep := hRem.1; have hNotBad := hRem.2
         cases hs with
         | inl he =>
           subst he
           cases a with
           | actFix => exact absurd rfl hNotBad
           | actEsc => cases t <;> first | exact Or.inr rfl | exact Bool.noConfusion hStep
         | inr he =>
           subst he
           cases a with
           | actFix => exact absurd rfl hNotBad
           | actEsc => cases t <;> first | exact Or.inr rfl | exact Bool.noConfusion hStep⟩
      (Or.inl rfl)
  have hNaiveLock : ∀ B, ¬ BoundedEscape (removeEdge revBaseProc badNaive) revGuard revTarget B .case2 := by
    intro B
    refine closedTrapBlocksEscape (Trap := fun s => s = RevState.case2) ?_
      (fun u hu ht => by subst hu; exact nomatch ht) B RevState.case2 rfl
    intro s hs t ⟨a, hStep, hNotBad⟩
    subst hs
    cases a with
    | actFix => exact absurd rfl hNotBad
    | actEsc => cases t <;> first | rfl | exact Bool.noConfusion hStep
  have hTargRescue : ViabilityKernel (removeEdge revBaseProc badTargeted) revGuard .rescue :=
    ViabilityCert.kernel (K := fun s => s = .rescue ∨ s = .safeHub)
      ⟨fun s hs => hs.elim (fun e => by subst e; exact fun h => nomatch h)
          (fun e => by subst e; exact fun h => nomatch h),
       fun s a t hRem hs => by
         have hStep := hRem.1; have hNotBad := hRem.2
         cases hs with
         | inl he =>
           subst he
           cases a with
           | actFix =>
             cases t with
             | bad => exact absurd ⟨rfl, rfl, rfl⟩ hNotBad
             | _ => exact Bool.noConfusion hStep
           | actEsc => cases t <;> first | exact Or.inr rfl | exact Bool.noConfusion hStep
         | inr he =>
           subst he
           cases a with
           | actFix => exact Bool.noConfusion hStep
           | actEsc => cases t <;> first | exact Or.inr rfl | exact Bool.noConfusion hStep⟩
      (Or.inl rfl)
  have hTargEsc : BoundedEscape (removeEdge revBaseProc badTargeted) revGuard revTarget 1 .case2 :=
    .step (a := .actFix) (m := .safeHub) (fun h => nomatch h)
      ⟨rfl, fun h => nomatch h.1⟩
      (.done (fun h => nomatch h) rfl)
  exact ⟨hDoomed, hNaiveRev, ⟨hDoomed, hNaiveRescue⟩, hNaiveLock,
    hTargRev, ⟨hDoomed, hTargRescue⟩, hTargEsc⟩

/-! ## 3. Links to `FiniteLog.splitPassesBad`, `Boundaries.ParamIndep` & Dumb Baselines -/

/-- **Finite-prefix link (`FiniteLog.splitPassesBad`) for a `DriftPlant` margin floor:**
when `0 < M.floor`, a safe margin `safeM ≥ M.floor` (e.g. `phasePlant.margin ⟨true, false, 2⟩ = 2`)
and a late breach `late safeM 0 T` dropping to `0 < M.floor` at `T + 1` share the same `T`-prefix;
every sound `T`-prefix alarm for `∀ n, M.floor ≤ x n` stays silent on the late-breaching stream. -/
theorem delayPrefixAlarmMissesBreach {S : Type} {A : Type} (M : DriftPlant S A)
    (hPos : 0 < M.floor) {safeM : Nat} (hSafeM : M.floor ≤ safeM)
    (D : (Nat → Nat) → Prop) (T : Nat)
    (hGood : D (fun _ => safeM)) (hLate : D (late safeM 0 T))
    (alarm : List Nat → Bool)
    (hSound : SoundAlarm streamPrefix D (fun x => ∀ n, M.floor ≤ x n) T alarm) :
    ∃ b, D b ∧ ¬ (∀ n, M.floor ≤ b n) ∧ alarm (streamPrefix T b) = false := by
  have hSplit : PrefixSplit streamPrefix D (fun x => ∀ n, M.floor ≤ x n) T :=
    ⟨fun _ => safeM, late safeM 0 T, hGood, hLate,
     streamPrefixEqOfAgree fun n hn => (lateAgrees safeM 0 T n hn).symm,
     fun _ => hSafeM,
     fun hAll => Nat.not_lt_of_ge ((lateAfter safeM 0 T) ▸ hAll (T + 1)) hPos⟩
  obtain ⟨b, hbD, hbBad, hbSilent⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨b, hbD, hbBad, hbSilent⟩

/-- Concrete `FiniteLog.splitPassesBad` witness on `phasePlant`'s literal `driftCourse`:
the drifting trajectory from `⟨true, false, 2⟩` shares the exact `T = 1` margin prefix `[2, 1]`
with a safe stream that plateaus at `1`, yet breaches `phasePlant.floor = 1` at `t = 2`, silencing
every sound `T = 1` prefix alarm. -/
theorem phasePlantPrefixAlarmMisses
    (D : (Nat → Nat) → Prop)
    (hSafe : D (fun k => if k = 0 then 2 else 1))
    (hDrift : D (fun k => driftCourse phasePlant ⟨true, false, 2⟩ k ()))
    (alarm : List Nat → Bool)
    (hSound : SoundAlarm streamPrefix D (fun x => ∀ n, phasePlant.floor ≤ x n) 1 alarm) :
    ∃ b, D b ∧ ¬ (∀ n, phasePlant.floor ≤ b n) ∧ alarm (streamPrefix 1 b) = false := by
  have hSplit : PrefixSplit streamPrefix D (fun x => ∀ n, phasePlant.floor ≤ x n) 1 :=
    ⟨fun k => if k = 0 then 2 else 1, fun k => driftCourse phasePlant ⟨true, false, 2⟩ k (),
     hSafe, hDrift, rfl,
     fun n => by
       cases n with
       | zero => exact Nat.succ_le_succ (Nat.zero_le 1)
       | succ _ => exact Nat.le_refl 1,
     fun hAll => Nat.not_succ_le_zero 0 (hAll 2)⟩
  exact splitPassesBad hSplit alarm hSound

/-- **Parameter-independence link (`Boundaries.ParamIndep`):**
any descriptive law of plant drift/delay alone is independent of an evaluative priority `V`, so
it cannot entail a priority-sensitive target (e.g., choosing blindness vs. latency) whenever a
rival priority fails that target. -/
theorem delayLawIndepOfPriority {D : Type u} {V : Type v}
    (law : D → Prop) {Target : V → Prop} {d : D} {v v₀ : V}
    (hLaw : law d) (hYes : Target v) (hNo : ¬ Target v₀) :
    ParamIndep (fun x (_ : V) => law x) ∧
    ¬ (∀ d' v', law d' → Target v') ∧
    ¬ ((∀ p : D × V, Target p.2 → law p.1) ∧ (∀ p : D × V, law p.1 → Target p.2)) :=
  have hInd : ParamIndep (fun x (_ : V) => law x) := paramIndepOfDynamics law
  ⟨hInd,
   hInd.cannotEntail (v := v) hLaw hNo,
   (paramIndepRefutesClosedCert hInd (d := d) hYes hNo).2.2⟩

/-- **Dumb-baseline comparison:**
1. On `phasePlant`, the blind coarse window `wCoarse` grants no more control than a dumb constant
   action (`fun _ => a`): neither keeps `s₀ := ⟨true, false, 2⟩` viable even at `τ = 0`.
2. In revision, `badNaive` ignores origin state and locks `case2` out of `safeHub` for every bound
   `B`, whereas `badTargeted` keeps `case2` escapable in 1 step solely by distinguishing `rescue`
   from `case2` (the exact observation cost analyzed in Section 1). -/
theorem dumbBaselineComparison :
    let s₀ : PhaseState := ⟨true, false, 2⟩
    (∀ a : Bool, ¬ CanKeep (delayTriple phasePlant (fun _ => ()) 0) s₀ ∧
      ¬ CanKeep (delayTriple phasePlant wCoarse 0) s₀ ∧
      (∀ s, s = s₀ → (phasePlant.actuate s a).margin = 2 →
        (phasePlant.actuate ⟨false, false, 2⟩ a).margin = 0)) ∧
    (∀ B, ¬ BoundedEscape (removeEdge revBaseProc badNaive) revGuard revTarget B .case2) ∧
    BoundedEscape (removeEdge revBaseProc badTargeted) revGuard revTarget 1 .case2 := by
  have hCoarse := intermediateWindowDominatesWitness.2.2.2.1
  have hNaiveLock := naiveFixLocksOutCase2Witness.2.2.2.1
  have hTargEsc := naiveFixLocksOutCase2Witness.2.2.2.2.2.2
  have hConstFail : ¬ CanKeep (delayTriple phasePlant (fun _ => ()) 0) ⟨true, false, 2⟩ :=
    fun h => hCoarse (refinesMonotoneCanKeep (delayProcess phasePlant 0) (delayGuard phasePlant 0)
      (fun _ _ _ => rfl) h)
  refine ⟨fun a => ⟨hConstFail, hCoarse, fun s hs hGood => ?_⟩, hNaiveLock, hTargEsc⟩
  subst hs
  cases a with
  | true => rfl
  | false => exact Nat.noConfusion hGood

end Dao.Core.Structure.RefinementDelayPhase
