import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Viability
import Becoming.DeadlineCore
import Becoming.FinitePrefixFirewall

/-!
# Asymmetric Attrition, Colonel Blotto Concentration, Protracted Reversal, and Positional Endgames (`ReflexiveEpistemicGame.AsymmetricAttritionAndReversal`)

Row `SD1`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Formalizes asymmetric strategic struggle across four core pillars in constructive `Init`-only
`Nat` dynamics:
1. **Single-Sector Concentration vs. Thin-Everywhere Defense (`集中优势兵力` vs. `无所不备`):**
   - `local_concentration_beats_uniform_defense`: against a uniform defense `u` over `n ≥ 2`
     distinct sectors, a globally outnumbered attacker (`A < n * u` possible, with `u < A`)
     concentrating `A` on a single target sector achieves strict local breakthrough (`u < A`)
     within total attacker force `A` (single-sector breakthrough; full multi-battle Colonel Blotto
     majority is modeled separately in the empirical lab).
   - `uniform_defense_thin_everywhere_wall`: for ANY defense allocation over `sectors` whose
     total is strictly below `sectors.length * A`, there constructively exists a weak sector
     `s ∈ sectors` breached by a concentrated strike of size `A` (`defAlloc s < A`).
2. **Stylized Three-Stage Protracted Reversal (`论持久战`) & Net-Attrition Flip:**
   - `principal_aspect_flip_iff_net_attrition_gap`: exact `Nat` characterization of when
     cumulative attrition reverses dominance from `ours0 < theirs0` to `theirsAfter < oursAfter`.
   - `protracted_reversal_three_stage_witness`: concrete stylized 3-stage trajectory (`protractedStep`
     adds `+1` ours and `-1` theirs under fixed ratio cutoffs `2 * ours ≤ theirs`) transitioning
     through `.strategicDefense` (`t = 0`), `.strategicStalemate` (`t = 1`), and
     `.strategicCounteroffensive` (`t = 3`) while preserving `Becoming.Viability.Kernel` and
     `Kernel.Modal.Closed`.
   - `premature_decisive_clash_loses_wall`: stylized whole-force decisive clash (`decisiveClashStep`)
     collapses `ours` to `0` whenever `ours < theirs`, refuting `Becoming.Viability.Kernel`.
3. **Scarcity Proxy for Antagonistic ↔ Non-Antagonistic Regime Shift (`contradiction_antagonism_transition_iff`):**
   - Under the resource-scarcity coexistence proxy (`CoexistenceExists cfg`), a configuration is
     antagonistic (`¬ CoexistenceExists cfg`) iff `cfg.sharedCapacity < cfg.minNeedA + cfg.minNeedB`;
     `contradiction_two_way_regime_shift` proves both contraction (non-antagonistic → antagonistic)
     and capacity expansion (antagonistic → non-antagonistic).
4. **Five-Endgame Classification of Positional Conflict (`positional_conflict_five_endgames_witness`):**
   - Exact constructive 5-way partition into `.mutualRuin`, `.deadlock`, `.collapse`,
     `.winnerTakeAll`, and `.jointReopening` parameterized by an explicit `canReopen : Bool` flag,
     each witnessed by an inhabited terminal configuration.

## Limitations & Failure Walls (Rule 2)
- Theorems hold strictly inside discrete `Init`-only `Nat` sector-allocation, attrition, and
  coexistence-capacity models; empirical correspondence to actual military campaigns or political
  conflicts is not established inside the formalism (`验 ⊭`, `独 ⊭`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.AsymmetricAttritionAndReversal

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Viability

/-! ## 1. Discrete Colonel Blotto: Local Concentration vs. Thin-Everywhere Defense -/

/-- Total over a constant function equals `xs.length * c`. -/
theorem total_const_mul {α : Type} (c : Nat) :
    ∀ xs : List α, total xs (fun _ => c) = xs.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: xs => by
    show c + total xs (fun _ => c) = (xs.length + 1) * c
    rw [total_const_mul c xs, Nat.succ_mul, Nat.add_comm]

/-- If every sector in `xs` has defense at least `A`, then total defense is at least `xs.length * A`. -/
theorem total_ge_mul_of_all_ge {α : Type} (f : α → Nat) (A : Nat) :
    ∀ {xs : List α}, (∀ x, x ∈ xs → A ≤ f x) → xs.length * A ≤ total xs f
  | [], _ => Nat.le_of_eq (Nat.zero_mul A)
  | x :: xs, hAll => by
    have hx : A ≤ f x := hAll x (.head xs)
    have hRest : xs.length * A ≤ total xs f :=
      total_ge_mul_of_all_ge f A (fun y hy => hAll y (.tail x hy))
    show (xs.length + 1) * A ≤ f x + total xs f
    rw [Nat.succ_mul, Nat.add_comm (xs.length * A) A]
    exact Nat.add_le_add hx hRest

/-- Concentrated single-target allocation placing full force `A` on sectors matching `isTarget`. -/
def concentratedAlloc {α : Type} (isTarget : α → Bool) (A : Nat) (x : α) : Nat :=
  if isTarget x then A else 0

/-- Total force used by `concentratedAlloc` over a `Distinct` list equals `A` when `isTarget` picks
exactly `target ∈ xs`. -/
theorem total_concentrated_eq {α : Type} (isTarget : α → Bool) (A : Nat) (target : α)
    (hHit : isTarget target = true)
    (hUnique : ∀ x, isTarget x = true → x = target) :
    ∀ {xs : List α}, Distinct xs → target ∈ xs → total xs (concentratedAlloc isTarget A) = A
  | [], _, hMem => absurd hMem ListTests.not_mem_nil
  | x :: xs, ⟨hFresh, hDist⟩, hMem => by
    show concentratedAlloc isTarget A x + total xs (concentratedAlloc isTarget A) = A
    match hTx : isTarget x with
    | true =>
      have hxEq : x = target := hUnique x hTx
      have hRestZero : total xs (concentratedAlloc isTarget A) = 0 := by
        apply total_eq_zero
        intro y hy
        show (if isTarget y then A else 0) = 0
        match hTy : isTarget y with
        | true =>
          exfalso
          have hyEq : y = target := hUnique y hTy
          exact hFresh (hxEq ▸ hyEq ▸ hy)
        | false => rfl
      have hHead : concentratedAlloc isTarget A x = A := by
        show (if isTarget x then A else 0) = A
        rw [hTx]
        rfl
      rw [hHead, hRestZero, Nat.add_zero]
    | false =>
      have hHeadZero : concentratedAlloc isTarget A x = 0 := by
        show (if isTarget x then A else 0) = 0
        rw [hTx]
        rfl
      have hTailMem : target ∈ xs :=
        match mem_cons_cases hMem with
        | .inl hEq => absurd (hEq ▸ hHit) (by rw [hTx]; exact Bool.noConfusion)
        | .inr hIn => hIn
      rw [hHeadZero, Nat.zero_add]
      exact total_concentrated_eq isTarget A target hHit hUnique hDist hTailMem

/-- Named witness showing a globally outnumbered concentrated strike (`A < n * u`) breaches
uniform defense (`u < A`) within total attacker force `A`. -/
structure LocalConcentrationWitness {α : Type} (sectors : List α)
    (isTarget : α → Bool) (target : α) (u A : Nat) : Prop where
  allocForceExact : total sectors (concentratedAlloc isTarget A) = A
  localBreakthrough : u < concentratedAlloc isTarget A target
  uniformDefenseTotal : total sectors (fun _ => u) = sectors.length * u
  beatsGlobalSuperiority : A < sectors.length * u →
    total sectors (concentratedAlloc isTarget A) < total sectors (fun _ => u) ∧
    u < concentratedAlloc isTarget A target

/-- **Local Concentration Beats Uniform Defense (`local_concentration_beats_uniform_defense`, `0` axioms):**
Over any `Distinct` sector list containing `target` with uniform per-sector defense `u` and
attacker force `A` satisfying `u < A`, concentrating `A` on `target` spends exact total force `A`
and achieves strict local superiority (`u < alloc target`), even when globally outnumbered
(`A < sectors.length * u`). -/
theorem local_concentration_beats_uniform_defense {α : Type} (sectors : List α)
    (isTarget : α → Bool) (target : α) (u A : Nat)
    (hDistinct : Distinct sectors) (hMem : target ∈ sectors)
    (hHit : isTarget target = true) (hUnique : ∀ x, isTarget x = true → x = target)
    (hLocal : u < A) :
    LocalConcentrationWitness sectors isTarget target u A := by
  have hAlloc : total sectors (concentratedAlloc isTarget A) = A :=
    total_concentrated_eq isTarget A target hHit hUnique hDistinct hMem
  have hAtTarget : concentratedAlloc isTarget A target = A := by
    show (if isTarget target then A else 0) = A
    rw [hHit]
    rfl
  have hBreak : u < concentratedAlloc isTarget A target := by
    rw [hAtTarget]
    exact hLocal
  have hUnif : total sectors (fun _ => u) = sectors.length * u :=
    total_const_mul u sectors
  exact {
    allocForceExact := hAlloc
    localBreakthrough := hBreak
    uniformDefenseTotal := hUnif
    beatsGlobalSuperiority := fun hOut => ⟨by rw [hAlloc, hUnif]; exact hOut, hBreak⟩
  }

/-- **Uniform Defense Thin-Everywhere Wall (`uniform_defense_thin_everywhere_wall`, `0` axioms):**
"无所不备，则无所不寡" — for ANY defense allocation `defAlloc` over `sectors` whose total is
strictly below `sectors.length * A`, there constructively exists a sector `s ∈ sectors` breached by
a concentrated strike of size `A` (`defAlloc s < A`). -/
theorem uniform_defense_thin_everywhere_wall {α : Type} (defAlloc : α → Nat) (A : Nat) :
    ∀ {sectors : List α}, total sectors defAlloc < sectors.length * A →
      ∃ s, s ∈ sectors ∧ defAlloc s < A
  | [], hLt => absurd hLt (by show ¬ (0 < 0 * A); rw [Nat.zero_mul]; exact Nat.lt_irrefl 0)
  | x :: xs, hLt =>
    match Nat.decLt (defAlloc x) A with
    | isTrue hBreak => ⟨x, .head xs, hBreak⟩
    | isFalse hNotBreak =>
      have hGe : A ≤ defAlloc x := Nat.ge_of_not_lt hNotBreak
      have hTailLt : total xs defAlloc < xs.length * A := by
        have hSum : A + total xs defAlloc ≤ defAlloc x + total xs defAlloc :=
          Nat.add_le_add_right hGe (total xs defAlloc)
        have hLen : A + xs.length * A = (xs.length + 1) * A := by
          rw [Nat.succ_mul, Nat.add_comm]
        exact Nat.lt_of_add_lt_add_left
          (Nat.lt_of_le_of_lt hSum (by rw [hLen]; exact hLt))
      match uniform_defense_thin_everywhere_wall defAlloc A hTailLt with
      | ⟨s, hs, hBreak⟩ => ⟨s, .tail x hs, hBreak⟩

/-! ## 2. Protracted Three-Stage War & Principal-Aspect Flip -/

/-- Bilateral strength state `(ours, theirs)` in an attrition contest. -/
structure AttritionBalance where
  ours : Nat
  theirs : Nat

/-- Three classical stages of protracted war (`论持久战`): Strategic Defense, Strategic
Stalemate, and Strategic Counteroffensive. -/
inductive ProtractedStage where
  | strategicDefense
  | strategicStalemate
  | strategicCounteroffensive

/-- Stage classifier:
- `2 * ours ≤ theirs` -> `.strategicDefense`
- `theirs < ours` -> `.strategicCounteroffensive`
- otherwise (`ours ≤ theirs ∧ theirs < 2 * ours`) -> `.strategicStalemate`. -/
def classifyProtractedStage (st : AttritionBalance) : ProtractedStage :=
  if 2 * st.ours ≤ st.theirs then .strategicDefense
  else if st.theirs < st.ours then .strategicCounteroffensive
  else .strategicStalemate

/-- **Principal-Aspect Flip Criterion (`principal_aspect_flip_iff_net_attrition_gap`, `0` axioms):**
Given gains and losses `(ourGain, ourLoss, theirGain, theirLoss)` bounded by respective gross
totals, the principal aspect flips (`theirsAfter < oursAfter`) if and only if cumulative net
attrition reversal bridges the initial gap:
`theirs0 + theirGain + ourLoss < ours0 + ourGain + theirLoss`. -/
theorem principal_aspect_flip_iff_net_attrition_gap
    (ours0 theirs0 ourGain ourLoss theirGain theirLoss : Nat)
    (hOurBound : ourLoss ≤ ours0 + ourGain)
    (hTheirBound : theirLoss ≤ theirs0 + theirGain) :
    theirs0 + theirGain - theirLoss < ours0 + ourGain - ourLoss ↔
      theirs0 + theirGain + ourLoss < ours0 + ourGain + theirLoss := by
  have hOurEq : (ours0 + ourGain - ourLoss) + ourLoss = ours0 + ourGain :=
    Naturals.sub_add_cancel hOurBound
  have hTheirEq : (theirs0 + theirGain - theirLoss) + theirLoss = theirs0 + theirGain :=
    Naturals.sub_add_cancel hTheirBound
  constructor
  · intro hFlip
    have h1 : (theirs0 + theirGain - theirLoss) + (theirLoss + ourLoss) <
        (ours0 + ourGain - ourLoss) + (theirLoss + ourLoss) :=
      Nat.add_lt_add_right hFlip (theirLoss + ourLoss)
    have hL : (theirs0 + theirGain - theirLoss) + (theirLoss + ourLoss) =
        theirs0 + theirGain + ourLoss := by
      rw [← Nat.add_assoc, hTheirEq]
    have hR : (ours0 + ourGain - ourLoss) + (theirLoss + ourLoss) =
        ours0 + ourGain + theirLoss := by
      rw [Nat.add_comm theirLoss ourLoss, ← Nat.add_assoc, hOurEq]
    rw [hL, hR] at h1
    exact h1
  · intro hGap
    have h1 : (theirs0 + theirGain - theirLoss) + (theirLoss + ourLoss) <
        (ours0 + ourGain - ourLoss) + (theirLoss + ourLoss) := by
      have hL : (theirs0 + theirGain - theirLoss) + (theirLoss + ourLoss) =
          theirs0 + theirGain + ourLoss := by
        rw [← Nat.add_assoc, hTheirEq]
      have hR : (ours0 + ourGain - ourLoss) + (theirLoss + ourLoss) =
          ours0 + ourGain + theirLoss := by
        rw [Nat.add_comm theirLoss ourLoss, ← Nat.add_assoc, hOurEq]
      rw [hL, hR]
      exact hGap
    exact Nat.lt_of_add_lt_add_right h1

/-- One protracted guerrilla/attrition step: protagonist builds `+1` strength while wearing
adversary down by `1`. -/
def protractedStep (st : AttritionBalance) : AttritionBalance :=
  { ours := st.ours + 1
    theirs := st.theirs - 1 }

/-- Deterministic `Generative.Process` for protracted attrition steps. -/
def protractedProc : Process AttritionBalance Unit :=
  detProcess protractedStep

/-- Iterated protracted state after `t` rounds from `st`. -/
def protractedIter : Nat → AttritionBalance → AttritionBalance
  | 0, st => st
  | n + 1, st => protractedIter n (protractedStep st)

/-- Initial asymmetric balance `⟨2, 6⟩`: enemy has `3x` superiority (`2 * 2 ≤ 6`). -/
def protractedInit : AttritionBalance where
  ours := 2
  theirs := 6

/-- Protracted viable band (`2 ≤ st.ours`). -/
def protractedViable (st : AttritionBalance) : Prop :=
  2 ≤ st.ours

/-- Premature decisive clash step (`decisiveClash`): when `st.ours < st.theirs`, forcing a
head-on decisive engagement collapses our reserve to `0`. -/
def decisiveClashStep (st : AttritionBalance) : AttritionBalance :=
  if st.ours < st.theirs then { ours := 0, theirs := st.theirs } else st

/-- Process executing a premature decisive clash. -/
def decisiveClashProc : Process AttritionBalance Unit :=
  detProcess decisiveClashStep

/-- Named witness capturing the full 3-stage protracted reversal from `protractedInit = ⟨2, 6⟩`. -/
structure ProtractedReversalWitness : Prop where
  stage0Defense : classifyProtractedStage (protractedIter 0 protractedInit) = .strategicDefense
  stage1Stalemate : classifyProtractedStage (protractedIter 1 protractedInit) = .strategicStalemate
  stage3Counteroffensive :
    classifyProtractedStage (protractedIter 3 protractedInit) = .strategicCounteroffensive
  principalFlipped :
    (protractedIter 3 protractedInit).theirs < (protractedIter 3 protractedInit).ours
  viableClosed : Closed (procStepRel protractedProc) protractedViable
  viableKernelMaintained : Viability.Kernel protractedProc protractedViable protractedInit

/-- **Protracted Reversal Three-Stage Witness (`protracted_reversal_three_stage_witness`, `0` axioms):**
Demonstrates from `⟨2, 6⟩` all three stages (`strategicDefense` → `strategicStalemate` →
`strategicCounteroffensive`), principal-aspect reversal (`3 < 5`), `Modal.Closed` invariance, and
`Becoming.Viability.Kernel`. -/
theorem protracted_reversal_three_stage_witness : ProtractedReversalWitness := by
  have hClosed : Closed (procStepRel protractedProc) protractedViable := by
    intro st hViable st' ⟨_, hStep⟩
    rw [hStep]
    exact Nat.le_trans hViable (Nat.le_succ st.ours)
  have hKer : Viability.Kernel protractedProc protractedViable protractedInit :=
    (Viability.kernel_iff_certificate).mpr
      ⟨protractedViable, Nat.le_refl 2,
        ⟨fun _ h => h, (closed_iff_process_invariant).mp hClosed⟩⟩
  exact {
    stage0Defense := rfl
    stage1Stalemate := rfl
    stage3Counteroffensive := rfl
    principalFlipped := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.zero_le 1))))
    viableClosed := hClosed
    viableKernelMaintained := hKer
  }

/-- Named wall showing a premature decisive clash under inferiority (`st.ours < st.theirs`) fails
`Becoming.Viability.Kernel` in one step while `protractedInit` survives under protracted steps. -/
structure PrematureClashWall (st : AttritionBalance) (floor : Nat) : Prop where
  oneStepCollapse : (decisiveClashStep st).ours < floor
  violatesKernel : ¬ Viability.Kernel decisiveClashProc (fun s => floor ≤ s.ours) st
  protractedInitSurvives : Viability.Kernel protractedProc protractedViable protractedInit

/-- **Premature Decisive Clash Loses Wall (`premature_decisive_clash_loses_wall`, `0` axioms):**
Whenever `0 < floor` and `st.ours < st.theirs`, launching a premature decisive clash collapses
`ours` below `floor` in one step and refutes `Becoming.Viability.Kernel`, in contrast with
`protracted_reversal_three_stage_witness`. -/
theorem premature_decisive_clash_loses_wall (st : AttritionBalance) (floor : Nat)
    (hFloor : 0 < floor) (hInferior : st.ours < st.theirs) :
    PrematureClashWall st floor := by
  have hClash : decisiveClashStep st = { ours := 0, theirs := st.theirs } := by
    unfold decisiveClashStep
    exact if_pos hInferior
  have hCol : (decisiveClashStep st).ours < floor := by
    rw [hClash]
    exact hFloor
  have hFail : ¬ Viability.Kernel decisiveClashProc (fun s => floor ≤ s.ours) st := by
    intro hKer
    have hReach : Reach decisiveClashProc st (decisiveClashStep st) :=
      Reach.of_step (a := ()) rfl
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hKer _ hReach) hCol)
  exact {
    oneStepCollapse := hCol
    violatesKernel := hFail
    protractedInitSurvives := protracted_reversal_three_stage_witness.viableKernelMaintained
  }

/-! ## 3. Antagonistic ↔ Non-Antagonistic Contradiction Transition (`矛盾论`) -/

/-- Two-party contradiction capacity configuration: minimal essential needs `(minNeedA, minNeedB)`
vs. joint coexistence capacity `sharedCapacity`. -/
structure ContradictionConfig where
  minNeedA : Nat
  minNeedB : Nat
  sharedCapacity : Nat

/-- A contradiction is non-antagonistic when a joint allocation `(xA, xB)` satisfies both essential
needs within `sharedCapacity`. -/
def CoexistenceExists (cfg : ContradictionConfig) : Prop :=
  ∃ xA xB : Nat, cfg.minNeedA ≤ xA ∧ cfg.minNeedB ≤ xB ∧ xA + xB ≤ cfg.sharedCapacity

/-- A contradiction is antagonistic when no joint allocation covers both minimal needs within
`sharedCapacity`. -/
def IsAntagonistic (cfg : ContradictionConfig) : Prop :=
  ¬ CoexistenceExists cfg

/-- **Contradiction Antagonism Transition (`contradiction_antagonism_transition_iff`, `0` axioms):**
A contradiction is antagonistic (`¬ CoexistenceExists cfg`) if and only if
`cfg.sharedCapacity < cfg.minNeedA + cfg.minNeedB`. Consequently, any transformation shifting
`sharedCapacity` across `minNeedA + minNeedB` switches between non-antagonistic and antagonistic
regimes. -/
theorem contradiction_antagonism_transition_iff (cfg : ContradictionConfig) :
    IsAntagonistic cfg ↔ cfg.sharedCapacity < cfg.minNeedA + cfg.minNeedB := by
  constructor
  · intro hAntag
    match Nat.lt_or_ge cfg.sharedCapacity (cfg.minNeedA + cfg.minNeedB) with
    | .inl hLt => exact hLt
    | .inr hGe =>
      exfalso
      exact hAntag ⟨cfg.minNeedA, cfg.minNeedB, Nat.le_refl _, Nat.le_refl _, hGe⟩
  · intro hLt ⟨xA, xB, hA, hB, hSum⟩
    have hNeed : cfg.minNeedA + cfg.minNeedB ≤ cfg.sharedCapacity :=
      Nat.le_trans (Nat.add_le_add hA hB) hSum
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLt hNeed)

/-- Named Prop-witness (`Gate 3b`) for bidirectional contradiction regime shifts under capacity
contraction and expansion. -/
structure ContradictionRegimeShiftWitness
    (cfgNon cfgAntag : ContradictionConfig) (capLow capHigh : Nat) : Prop where
  originallyNonAntagonistic : CoexistenceExists cfgNon
  contractionMakesAntagonistic : IsAntagonistic { cfgNon with sharedCapacity := capLow }
  originallyAntagonistic : IsAntagonistic cfgAntag
  expansionMakesNonAntagonistic : CoexistenceExists { cfgAntag with sharedCapacity := capHigh }

/-- Companion two-way regime-shift theorem: shrinking `sharedCapacity` below
`cfgNon.minNeedA + cfgNon.minNeedB` turns a non-antagonistic configuration (`CoexistenceExists cfgNon`)
antagonistic (`IsAntagonistic`), while expanding `sharedCapacity` to at least
`cfgAntag.minNeedA + cfgAntag.minNeedB` turns an antagonistic configuration (`IsAntagonistic cfgAntag`)
non-antagonistic (`CoexistenceExists`). -/
theorem contradiction_two_way_regime_shift (cfgNon cfgAntag : ContradictionConfig)
    (capLow capHigh : Nat)
    (hNon : CoexistenceExists cfgNon) (hAntag : IsAntagonistic cfgAntag)
    (hShrink : capLow < cfgNon.minNeedA + cfgNon.minNeedB)
    (hExpand : cfgAntag.minNeedA + cfgAntag.minNeedB ≤ capHigh) :
    ContradictionRegimeShiftWitness cfgNon cfgAntag capLow capHigh :=
  { originallyNonAntagonistic := hNon
    contractionMakesAntagonistic := (contradiction_antagonism_transition_iff _).mpr hShrink
    originallyAntagonistic := hAntag
    expansionMakesNonAntagonistic :=
      ⟨cfgAntag.minNeedA, cfgAntag.minNeedB, Nat.le_refl _, Nat.le_refl _, hExpand⟩ }

/-! ## 4. Five-Endgame Classification of Positional Conflict -/

/-- Five structural endgames of positional conflict:
1. `mutualRuin`: both sides drop below viability floor.
2. `deadlock`: both sides survive above floor yet reopening channel is closed.
3. `collapse`: protagonist drops below floor while adversary survives.
4. `winnerTakeAll`: protagonist survives while adversary drops below floor.
5. `jointReopening`: both sides survive above floor AND reopening channel is open (`OpenFuture`). -/
inductive ConflictEndgame where
  | mutualRuin
  | deadlock
  | collapse
  | winnerTakeAll
  | jointReopening

/-- Terminal positional conflict state. -/
structure PositionalTerminal where
  ours : Nat
  theirs : Nat
  floor : Nat
  canReopen : Bool

/-- Total constructive classifier mapping every `PositionalTerminal` into one of the five
`ConflictEndgame` outcomes. -/
def classifyEndgame (s : PositionalTerminal) : ConflictEndgame :=
  if s.ours < s.floor then
    if s.theirs < s.floor then .mutualRuin else .collapse
  else if s.theirs < s.floor then .winnerTakeAll
  else if s.canReopen then .jointReopening
  else .deadlock

def IsMutualRuin (s : PositionalTerminal) : Prop := s.ours < s.floor ∧ s.theirs < s.floor
def IsCollapse (s : PositionalTerminal) : Prop := s.ours < s.floor ∧ s.floor ≤ s.theirs
def IsWinnerTakeAll (s : PositionalTerminal) : Prop := s.floor ≤ s.ours ∧ s.theirs < s.floor
def IsJointReopening (s : PositionalTerminal) : Prop :=
  s.floor ≤ s.ours ∧ s.floor ≤ s.theirs ∧ s.canReopen = true
def IsDeadlock (s : PositionalTerminal) : Prop :=
  s.floor ≤ s.ours ∧ s.floor ≤ s.theirs ∧ s.canReopen = false

def termMutualRuin : PositionalTerminal := ⟨1, 1, 2, false⟩
def termDeadlock : PositionalTerminal := ⟨3, 3, 2, false⟩
def termCollapse : PositionalTerminal := ⟨1, 4, 2, false⟩
def termWinnerTakeAll : PositionalTerminal := ⟨4, 1, 2, false⟩
def termJointReopening : PositionalTerminal := ⟨3, 3, 2, true⟩

/-- Named witness verifying the exact 5-endgame partition and inhabited concrete terminal
realizations for all five positional conflict outcomes. -/
structure FiveEndgamesWitness : Prop where
  mutualRuinExact : classifyEndgame termMutualRuin = .mutualRuin ∧ IsMutualRuin termMutualRuin
  deadlockExact : classifyEndgame termDeadlock = .deadlock ∧ IsDeadlock termDeadlock
  collapseExact : classifyEndgame termCollapse = .collapse ∧ IsCollapse termCollapse
  winnerTakeAllExact : classifyEndgame termWinnerTakeAll = .winnerTakeAll ∧ IsWinnerTakeAll termWinnerTakeAll
  jointReopeningExact : classifyEndgame termJointReopening = .jointReopening ∧ IsJointReopening termJointReopening
  exhaustivePartition : ∀ s : PositionalTerminal,
    IsMutualRuin s ∨ IsCollapse s ∨ IsWinnerTakeAll s ∨ IsJointReopening s ∨ IsDeadlock s
  mutualRuinSound : ∀ s : PositionalTerminal, classifyEndgame s = .mutualRuin → IsMutualRuin s
  collapseSound : ∀ s : PositionalTerminal, classifyEndgame s = .collapse → IsCollapse s
  winnerTakeAllSound : ∀ s : PositionalTerminal, classifyEndgame s = .winnerTakeAll → IsWinnerTakeAll s
  jointReopeningSound : ∀ s : PositionalTerminal, classifyEndgame s = .jointReopening → IsJointReopening s
  deadlockSound : ∀ s : PositionalTerminal, classifyEndgame s = .deadlock → IsDeadlock s

/-- **Positional Conflict Five-Endgames Witness (`positional_conflict_five_endgames_witness`, `0` axioms):**
Establishes that every `PositionalTerminal` falls cleanly into one of the five positional endgames
(`mutualRuin`, `deadlock`, `collapse`, `winnerTakeAll`, `jointReopening`) with sound classification
and five concrete inhabited witnesses. -/
theorem positional_conflict_five_endgames_witness : FiveEndgamesWitness := by
  have hPart : ∀ s : PositionalTerminal,
      IsMutualRuin s ∨ IsCollapse s ∨ IsWinnerTakeAll s ∨ IsJointReopening s ∨ IsDeadlock s := by
    intro s
    match Nat.lt_or_ge s.ours s.floor, Nat.lt_or_ge s.theirs s.floor with
    | .inl hO, .inl hT => exact Or.inl ⟨hO, hT⟩
    | .inl hO, .inr hT => exact Or.inr (Or.inl ⟨hO, hT⟩)
    | .inr hO, .inl hT => exact Or.inr (Or.inr (Or.inl ⟨hO, hT⟩))
    | .inr hO, .inr hT =>
      match hR : s.canReopen with
      | true => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hO, hT, hR⟩)))
      | false => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hO, hT, hR⟩)))
  have hMR : ∀ s : PositionalTerminal, classifyEndgame s = .mutualRuin → IsMutualRuin s := by
    intro s hEq
    unfold classifyEndgame at hEq
    match Nat.decLt s.ours s.floor with
    | isTrue hO =>
      rw [if_pos hO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => exact ⟨hO, hT⟩
      | isFalse hNT => rw [if_neg hNT] at hEq; exact ConflictEndgame.noConfusion hEq
    | isFalse hNO =>
      rw [if_neg hNO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT =>
        rw [if_neg hNT] at hEq
        match hR : s.canReopen with
        | true => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
        | false => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
  have hCol : ∀ s : PositionalTerminal, classifyEndgame s = .collapse → IsCollapse s := by
    intro s hEq
    unfold classifyEndgame at hEq
    match Nat.decLt s.ours s.floor with
    | isTrue hO =>
      rw [if_pos hO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT => exact ⟨hO, Nat.ge_of_not_lt hNT⟩
    | isFalse hNO =>
      rw [if_neg hNO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT =>
        rw [if_neg hNT] at hEq
        match hR : s.canReopen with
        | true => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
        | false => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
  have hWin : ∀ s : PositionalTerminal, classifyEndgame s = .winnerTakeAll → IsWinnerTakeAll s := by
    intro s hEq
    unfold classifyEndgame at hEq
    match Nat.decLt s.ours s.floor with
    | isTrue hO =>
      rw [if_pos hO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT => rw [if_neg hNT] at hEq; exact ConflictEndgame.noConfusion hEq
    | isFalse hNO =>
      rw [if_neg hNO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => exact ⟨Nat.ge_of_not_lt hNO, hT⟩
      | isFalse hNT =>
        rw [if_neg hNT] at hEq
        match hR : s.canReopen with
        | true => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
        | false => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
  have hReopen : ∀ s : PositionalTerminal, classifyEndgame s = .jointReopening → IsJointReopening s := by
    intro s hEq
    unfold classifyEndgame at hEq
    match Nat.decLt s.ours s.floor with
    | isTrue hO =>
      rw [if_pos hO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT => rw [if_neg hNT] at hEq; exact ConflictEndgame.noConfusion hEq
    | isFalse hNO =>
      rw [if_neg hNO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT =>
        rw [if_neg hNT] at hEq
        match hR : s.canReopen with
        | true => exact ⟨Nat.ge_of_not_lt hNO, Nat.ge_of_not_lt hNT, hR⟩
        | false => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
  have hDead : ∀ s : PositionalTerminal, classifyEndgame s = .deadlock → IsDeadlock s := by
    intro s hEq
    unfold classifyEndgame at hEq
    match Nat.decLt s.ours s.floor with
    | isTrue hO =>
      rw [if_pos hO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT => rw [if_neg hNT] at hEq; exact ConflictEndgame.noConfusion hEq
    | isFalse hNO =>
      rw [if_neg hNO] at hEq
      match Nat.decLt s.theirs s.floor with
      | isTrue hT => rw [if_pos hT] at hEq; exact ConflictEndgame.noConfusion hEq
      | isFalse hNT =>
        rw [if_neg hNT] at hEq
        match hR : s.canReopen with
        | true => rw [hR] at hEq; exact ConflictEndgame.noConfusion hEq
        | false => exact ⟨Nat.ge_of_not_lt hNO, Nat.ge_of_not_lt hNT, hR⟩
  exact {
    mutualRuinExact := ⟨rfl, Nat.succ_lt_succ (Nat.zero_lt_succ 0), Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    deadlockExact := ⟨rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)),
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)), rfl⟩
    collapseExact := ⟨rfl, Nat.succ_lt_succ (Nat.zero_lt_succ 0),
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))⟩
    winnerTakeAllExact := ⟨rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)),
      Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    jointReopeningExact := ⟨rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)),
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)), rfl⟩
    exhaustivePartition := hPart
    mutualRuinSound := hMR
    collapseSound := hCol
    winnerTakeAllSound := hWin
    jointReopeningSound := hReopen
    deadlockSound := hDead
  }

end ReflexiveEpistemicGame.AsymmetricAttritionAndReversal
