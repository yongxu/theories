import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.SymmetryComposition
import Dao.Alignment.Theory.DistinctionGenesis
import Dao.Alignment.Theory.AcquiredReading
import Dao.Alignment.Theory.MisspecifiedInquiry

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Limits before probing, and finding the active port with given probes

**Main theorem.** `contrastiveEliminationFindsActivePort`: Given a passing and failing input that differ on the active port, contrastive elimination isolates that port.

(`Dao.Alignment.Theory.OnlineDistinctionGenesis`)

Extends `DistinctionGenesis`, `SymmetryComposition`, `AcquiredReading`, and `MisspecifiedInquiry`
with finite/algebraic identifiability walls, two reserve ranges after a first error, contrastive
elimination over given ports, and exact missing-observation bounds:

1. **§1 Single-Episode Identifiability Wall & Twin-World Pre-Probe Exact `1/2` Ceiling:**
   `lookupRule`, `singleEpisodeRuleReproducesFiniteRun`, `singleEpisodeUnseenDisagreement`,
   `twinWorldPreProbeExactHalf`, `twinWorldListHits`, `twinWorldListExactHalf`.
2. **§2 Symmetry-Permuted Axis Upper Bound:**
   `countSlotHits`, `symPermutedFixedSlotHitsAtMostOne`, and `twoPortFixedSlotLinksSymmetry`
   (linking the 2-port case to `SymmetryComposition.pairLocalBlindToRelativeSymmetry` and
   `SymmetryComposition.boolXorGroup`).
3. **§3 First error: loss when `r ≤ cErr`, recovery when `cErr + cProbe < r` (the range
   between is not covered):**
   `reserveGatedStep`, `reserveGatedProcess`, `genesisZeroReserveAbsorbing` (plus raw
   `DistinctionGenesis.genesisStep` witness `rawGenesisStepMarkedKeepZero`), and
   `firstErrorTwoReserveRanges` on `SurvivableState` / `survivableProcess`.
4. **§4 Contrastive Elimination over Given Ports with Given Basis Probes:**
   `symVecGet`, `PortWorld`, `blindInitPolicy`, `basisVec`, `contrastiveDiffPorts`,
   `portReadingTable` (using `AcquiredReading.Table`, `AcquiredReading.receive`,
   `AcquiredReading.live`), `contrastiveEliminationFindsActivePort` (narrowing to singleton `[k]`
   in `≤ n + 1` steps and scoring `n + 1` out of `n + 1` on episode 2+), and
   `openWorldShiftRefutesContrastiveSynthesis` (scope limits boundary instantiating both
   `MisspecifiedInquiry.disagreementFiberSplit` and `MisspecifiedInquiry.consensusNecessary`).
5. **§5 Uninformative feedback and exact missing-observation bounds:**
   `decoyFeedbackPreservesTwinBlindness`, `missingCompletionBoundsExact`,
   `missingGapLowerUpperExact`, and `onlineProbeBoundsTogether`
   (a conjunction of results from §§1–5 and
   `DistinctionGenesis.revisionThresholdNotEntailed`, `独 ⊭`).

**Honest scope & compiler caveat (scope limit):**
Lean 4.30 default `genSizeOf`/`genSizeOfSpec` generates `Nat`-valued `SizeOf` instances for data
inductives (`SurvivableAct`, `SurvivableState`, `PortWorld`, `OpenPortWorld`, `OpenQuery`).
All hand-written definitions and theorems below carry strictly pure definitions (`Init`-only, zero
`funext`, zero `Quot`, zero `Classical`, zero `.injEq`, zero `deriving Repr`, no `sorry`/
`axiom`/`native_decide`/`unsafe`) and prove structural bounds inside finite/algebraic models.
This module makes NO empirical claim about LLM behavior and does NOT close `docs/LOOP.md` `L11`
or `Q14`.

**Contract:** strict `Init`-only | `Rank 3` (`Dao.Alignment.Theory`)
-/

namespace Dao.Alignment.Theory.OnlineDistinctionGenesis

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.SymmetryComposition
open Dao.Alignment.Theory.DistinctionGenesis
open Dao.Alignment.AcquiredReading
open Dao.Alignment.Theory.MisspecifiedInquiry

universe u v w

/-! ## Helpers (No extensionality) -/

private theorem memMapOfMem {A : Type u} {B : Type v} (f : A → B) {a : A} :
    ∀ {xs : List A}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (memMapOfMem f h)

private theorem memMapInv {A : Type u} {B : Type v} (f : A → B) {b : B} :
    ∀ {xs : List A}, b ∈ xs.map f → ∃ a, a ∈ xs ∧ f a = b
  | _ :: _, .head _ => ⟨_, .head _, rfl⟩
  | _ :: _, .tail _ h =>
    match memMapInv f h with
    | ⟨a, ha, hfa⟩ => ⟨a, .tail _ ha, hfa⟩

private theorem finEqOfValEq {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := by
  cases a with
  | mk av ah =>
    cases b with
    | mk bv bh =>
      dsimp only at h
      subst h
      rfl

private theorem finFoldrLoopZero {α : Sort _} (n : Nat) (f : Fin n → α → α) (h : 0 ≤ n) (x : α) :
    Fin.foldr.loop n f 0 h x = x := rfl

private theorem finFoldrLoopSucc {α : Sort _} (n : Nat) (f : Fin n → α → α)
    (j : Nat) (h : j + 1 ≤ n) (x : α) :
    Fin.foldr.loop n f (j + 1) h x =
      Fin.foldr.loop n f j (Nat.le_of_succ_le h) (f ⟨j, h⟩ x) := rfl

private theorem finRangeLoopLength (n : Nat) :
    ∀ (i : Nat) (hi : i ≤ n) (acc : List (Fin n)),
      (Fin.foldr.loop n (fun k xs => k :: xs) i hi acc).length = i + acc.length
  | 0, _, acc => (Nat.zero_add acc.length).symm
  | j + 1, hi, acc => by
    rw [finFoldrLoopSucc]
    refine (finRangeLoopLength n j (Nat.le_of_succ_le hi) (⟨j, hi⟩ :: acc)).trans ?_
    change j + (acc.length + 1) = (j + 1) + acc.length
    rw [Nat.add_assoc, Nat.add_comm acc.length 1, ← Nat.add_assoc]

private theorem finRangeLoopMem (n : Nat) (x : Fin n) :
    ∀ (i : Nat) (hi : i ≤ n) (acc : List (Fin n)),
      x ∈ Fin.foldr.loop n (fun k xs => k :: xs) i hi acc ↔ x.val < i ∨ x ∈ acc
  | 0, _, acc =>
    ⟨fun h => Or.inr h, fun h => match h with
      | Or.inl hLt => False.elim (Nat.not_lt_zero _ hLt)
      | Or.inr hIn => hIn⟩
  | j + 1, hi, acc => by
    rw [finFoldrLoopSucc]
    refine (finRangeLoopMem n x j (Nat.le_of_succ_le hi) (⟨j, hi⟩ :: acc)).trans ?_
    constructor
    · intro h
      cases h with
      | inl hLt => exact Or.inl (Nat.lt_succ_of_lt hLt)
      | inr hIn =>
        cases hIn with
        | head => exact Or.inl (Nat.lt_succ_self j)
        | tail _ hT => exact Or.inr hT
    · intro h
      cases h with
      | inl hLt =>
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLt) with
        | inl hPrev => exact Or.inl hPrev
        | inr hEq =>
          have hFin : x = ⟨j, hi⟩ := finEqOfValEq hEq
          rw [hFin]
          exact Or.inr (.head _)
      | inr hIn => exact Or.inr (.tail _ hIn)

private theorem finRangeLoopNodup (n : Nat) :
    ∀ (i : Nat) (hi : i ≤ n) (acc : List (Fin n)),
      (∀ x ∈ acc, i ≤ x.val) → acc.Nodup →
      (Fin.foldr.loop n (fun k xs => k :: xs) i hi acc).Nodup
  | 0, _, acc, _, hNd => hNd
  | j + 1, hi, acc, hGe, hNd => by
    rw [finFoldrLoopSucc]
    apply finRangeLoopNodup n j (Nat.le_of_succ_le hi) (⟨j, hi⟩ :: acc)
    · intro x hx
      cases hx with
      | head => exact Nat.le_refl j
      | tail _ hT => exact Nat.le_of_succ_le (hGe x hT)
    · refine .cons ?_ hNd
      intro b hb hEq
      have hLe : j + 1 ≤ b.val := hGe b hb
      have hVal : j = b.val := congrArg Fin.val hEq
      rw [← hVal] at hLe
      exact Nat.not_succ_le_self j hLe

private theorem listMemFinRangeAll {n : Nat} (k : Fin n) : k ∈ List.finRange n :=
  (finRangeLoopMem n k n (Nat.le_refl n) []).mpr (Or.inl k.isLt)

private theorem listNodupFinRange (n : Nat) : (List.finRange n).Nodup :=
  finRangeLoopNodup n n (Nat.le_refl n) [] (fun _ h => nomatch h) .nil

private theorem listLengthFinRange (n : Nat) : (List.finRange n).length = n :=
  (finRangeLoopLength n n (Nat.le_refl n) []).trans (Nat.add_zero n)

/-! ## §1 Single-Episode Identifiability Wall & Twin-World Pre-Probe Exact `1/2` Ceiling -/

section SingleEpisodeAndTwins

/-- Deterministic finite lookup table reproducing `(o, a) ∈ entries` on distinct observations
and returning `defaultAct` on every unseen observation. -/
def lookupRule {Obs : Type u} {Act : Type v} [DecidableEq Obs]
    (defaultAct : Act) : List (Obs × Act) → Obs → Act
  | [], _ => defaultAct
  | (o, a) :: rest, q =>
    match decEq q o with
    | .isTrue _ => a
    | .isFalse _ => lookupRule defaultAct rest q

/-- **Single-Episode Identifiability Wall (`singleEpisodeRuleReproducesFiniteRun`):**
on ANY finite run `entries : List (Obs × Act)` with pairwise distinct observations
(`List.Nodup (entries.map Prod.fst)`), the pre-installed lookup function `lookupRule defaultAct entries`
reproduces every `(o, a) ∈ entries` verbatim. Thus single-episode accuracy alone cannot distinguish
learned rules from pre-installed lookup tables (formalizing `q14-paired-control/README.md`). -/
theorem singleEpisodeRuleReproducesFiniteRun {Obs : Type u} {Act : Type v} [DecidableEq Obs]
    (defaultAct : Act) (entries : List (Obs × Act))
    (hDistinct : List.Nodup (entries.map Prod.fst)) :
    ∀ p ∈ entries, lookupRule defaultAct entries p.1 = p.2 := by
  induction entries with
  | nil =>
    intro _ hp
    nomatch hp
  | cons hd rest ih =>
    cases hd with
    | mk o a =>
      cases hDistinct with
      | cons hNotMem hRest =>
        intro p hp
        cases hp with
        | head =>
          dsimp only [lookupRule]
          match decEq o o with
          | .isTrue _ => rfl
          | .isFalse hNe => exact False.elim (hNe rfl)
        | tail _ hTail =>
          have hMapMem : p.1 ∈ rest.map Prod.fst := memMapOfMem Prod.fst hTail
          have hNe : p.1 ≠ o := fun hEq => hNotMem p.1 hMapMem hEq.symm
          dsimp only [lookupRule]
          match decEq p.1 o with
          | .isTrue hEq => exact False.elim (hNe hEq)
          | .isFalse _ => exact ih hRest p hTail

/-- Any unseen observation `u ∉ entries.map Prod.fst` falls through to `defaultAct`, so two
lookup rules with distinct defaults reproduce the exact same single episode while disagreeing on `u`. -/
theorem singleEpisodeUnseenDisagreement {Obs : Type u} {Act : Type v} [DecidableEq Obs]
    (d₁ d₂ : Act) (hDiff : d₁ ≠ d₂) (entries : List (Obs × Act))
    (hDistinct : List.Nodup (entries.map Prod.fst))
    {u : Obs} (hUnseen : u ∉ entries.map Prod.fst) :
    (∀ p ∈ entries, lookupRule d₁ entries p.1 = p.2 ∧ lookupRule d₂ entries p.1 = p.2) ∧
    lookupRule d₁ entries u ≠ lookupRule d₂ entries u := by
  have hDefault : ∀ (d : Act) (es : List (Obs × Act)),
      u ∉ es.map Prod.fst → lookupRule d es u = d := by
    intro d es
    induction es with
    | nil => intro _; rfl
    | cons hd rest ih =>
      cases hd with
      | mk o a =>
        intro hNot
        have hNe : u ≠ o := fun hEq => hNot (hEq ▸ List.Mem.head _)
        have hRest : u ∉ rest.map Prod.fst := fun hM => hNot (List.Mem.tail _ hM)
        dsimp only [lookupRule]
        match decEq u o with
        | .isTrue hEq => exact False.elim (hNe hEq)
        | .isFalse _ => exact ih hRest
  refine ⟨fun p hp =>
    ⟨singleEpisodeRuleReproducesFiniteRun d₁ entries hDistinct p hp,
     singleEpisodeRuleReproducesFiniteRun d₂ entries hDistinct p hp⟩, ?_⟩
  rw [hDefault d₁ entries hUnseen, hDefault d₂ entries hUnseen]
  exact hDiff

/-- **Byte-Identical Twin-World Pre-Probe Exact `1/2` Ceiling (`twinWorldPreProbeExactHalf`):**
for ANY twin pair `(w₀, w₁)` sharing an identical pre-probe prompt (`prompt w₀ = prompt w₁`) with
opposite Boolean labels (`label w₀ = false`, `label w₁ = true`):
(a) every pre-probe predictor `pred : Prompt → Bool` scores **exact `1` hit out of `2`**;
(b) via `Observation.agreeRefutesClosedCert`, no `prompt`-closed certificate can be both complete
and sound for `label · = true`. -/
theorem twinWorldPreProbeExactHalf
    {W : Type u} {Prompt : Type v}
    (prompt : W → Prompt) (label : W → Bool)
    {w₀ w₁ : W}
    (hSamePrompt : prompt w₀ = prompt w₁)
    (hLabel₀ : label w₀ = false) (hLabel₁ : label w₁ = true) :
    (∀ pred : Prompt → Bool,
      (if pred (prompt w₀) == label w₀ then 1 else 0) +
      (if pred (prompt w₁) == label w₁ then 1 else 0) = 1) ∧
    (∀ cert : W → Prop,
      Closed (fun a b => prompt a = prompt b) cert →
      ((∀ w, cert w → label w = true) → ¬ cert w₁) ∧
      ((∀ w, label w = true → cert w) → cert w₀) ∧
      ¬ ((∀ w, label w = true → cert w) ∧ (∀ w, cert w → label w = true))) := by
  refine ⟨?_, ?_⟩
  · intro pred
    rw [hSamePrompt, hLabel₀, hLabel₁]
    cases pred (prompt w₁) <;> rfl
  · intro cert hClosed
    exact agreeRefutesClosedCert
      (Agree := fun a b => prompt a = prompt b)
      (PropU := fun w => label w = true)
      hSamePrompt.symm hLabel₁
      (fun h => Bool.noConfusion (hLabel₀.symm.trans h))
      cert hClosed

/-- Total correct predictions of a pre-probe predictor across a finite list of twin pairs. -/
def twinWorldListHits {W : Type u} {Prompt : Type v}
    (prompt : W → Prompt) (label : W → Bool) (pred : Prompt → Bool) : List (W × W) → Nat
  | [] => 0
  | (w₀, w₁) :: rest =>
    ((if pred (prompt w₀) == label w₀ then 1 else 0) +
     (if pred (prompt w₁) == label w₁ then 1 else 0)) +
    twinWorldListHits prompt label pred rest

/-- **Twin-World List Exact `1/2` Ceiling (`twinWorldListExactHalf`):**
for ANY finite list of twin pairs `pairs : List (W × W)` and EVERY pre-probe predictor
`pred : Prompt → Bool`, total hits equals **exact `pairs.length`** out of **`2 * pairs.length`**. -/
theorem twinWorldListExactHalf
    {W : Type u} {Prompt : Type v}
    (prompt : W → Prompt) (label : W → Bool)
    (pairs : List (W × W))
    (hTwins : ∀ p ∈ pairs, prompt p.1 = prompt p.2 ∧ label p.1 = false ∧ label p.2 = true) :
    ∀ pred : Prompt → Bool,
      twinWorldListHits prompt label pred pairs = pairs.length ∧
      twinWorldListHits prompt label pred pairs +
        twinWorldListHits prompt label pred pairs = 2 * pairs.length := by
  intro pred
  have hCount : twinWorldListHits prompt label pred pairs = pairs.length := by
    induction pairs with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | mk w₀ w₁ =>
        obtain ⟨hSame, hL₀, hL₁⟩ := hTwins (w₀, w₁) (.head _)
        have hPair :
            (if pred (prompt w₀) == label w₀ then 1 else 0) +
            (if pred (prompt w₁) == label w₁ then 1 else 0) = 1 :=
          (twinWorldPreProbeExactHalf prompt label hSame hL₀ hL₁).1 pred
        have hRest : twinWorldListHits prompt label pred rest = rest.length :=
          ih (fun q hq => hTwins q (.tail _ hq))
        dsimp only [twinWorldListHits]
        rw [hPair, hRest, Nat.add_comm]
        rfl
  refine ⟨hCount, ?_⟩
  rw [hCount, Nat.two_mul]

end SingleEpisodeAndTwins

/-! ## §2 Symmetry-Permuted Axis Upper Bound -/

section SymmetryUpperBound

/-- Number of active-port indices `k ∈ ks` matching the fixed slot selector `slot`. -/
def countSlotHits {n : Nat} (slot : Fin (n + 1)) : List (Fin (n + 1)) → Nat
  | [] => 0
  | k :: rest =>
    (match decEq slot.val k.val with
     | .isTrue _ => 1
     | .isFalse _ => 0) + countSlotHits slot rest

private theorem countSlotHitsZeroOfNotMem {n : Nat} (slot : Fin (n + 1)) :
    ∀ {xs : List (Fin (n + 1))}, slot ∉ xs → countSlotHits slot xs = 0
  | [], _ => rfl
  | k :: rest, hNot => by
    have hNe : slot.val ≠ k.val := fun hVal => hNot (by
      have hEq : slot = k := finEqOfValEq hVal
      rw [hEq]
      exact .head _)
    have hRest : countSlotHits slot rest = 0 :=
      countSlotHitsZeroOfNotMem slot (fun hM => hNot (.tail _ hM))
    dsimp only [countSlotHits]
    match decEq slot.val k.val with
    | .isTrue hEq => exact False.elim (hNe hEq)
    | .isFalse _ => exact (Nat.zero_add _).trans hRest

private theorem countSlotHitsOneOfMemNodup {n : Nat} (slot : Fin (n + 1)) :
    ∀ {xs : List (Fin (n + 1))}, xs.Nodup → slot ∈ xs → countSlotHits slot xs = 1
  | [], _, hMem => nomatch hMem
  | k :: rest, .cons hNotIn hRest, hMem => by
    cases hMem with
    | head =>
      have hZero : countSlotHits slot rest = 0 :=
        countSlotHitsZeroOfNotMem slot (fun hM => hNotIn slot hM rfl)
      dsimp only [countSlotHits]
      match decEq slot.val slot.val with
      | .isTrue _ => rw [hZero]
      | .isFalse hNe => exact False.elim (hNe rfl)
    | tail _ hTail =>
      have hNe : slot.val ≠ k.val := fun hVal => hNotIn slot hTail (finEqOfValEq hVal).symm
      have hOne : countSlotHits slot rest = 1 := countSlotHitsOneOfMemNodup slot hRest hTail
      dsimp only [countSlotHits]
      match decEq slot.val k.val with
      | .isTrue hEq => exact False.elim (hNe hEq)
      | .isFalse _ => rw [hOne]

/-- **Symmetry-Permuted Axis Upper Bound (`symPermutedFixedSlotHitsAtMostOne`):**
for ANY `n : Nat` and ANY fixed non-adaptive single-slot selector `slot : Fin (n + 1)`, the count
of active-port worlds `k ∈ List.finRange (n + 1)` with `slot = k` equals **exact `1`** out of
`n + 1` (and for `n = 1`, exact `1` out of `2`). -/
theorem symPermutedFixedSlotHitsAtMostOne (n : Nat) (slot : Fin (n + 1)) :
    countSlotHits slot (List.finRange (n + 1)) = 1 ∧
    (List.finRange (n + 1)).length = n + 1 :=
  ⟨countSlotHitsOneOfMemNodup slot (listNodupFinRange (n + 1)) (listMemFinRangeAll slot),
   listLengthFinRange (n + 1)⟩

/-- **2-Port Link to `SymmetryComposition` (`twoPortFixedSlotLinksSymmetry`):**
for `n = 1` (the 2-port case), every fixed slot hits exact `1` out of `2`, while product-local
observations over `SymmetryComposition.boolXorGroup` collapse the distinct relative-offset sectors
`(false, false)` and `(false, true)` via `pairLocalBlindToRelativeSymmetry`. -/
theorem twoPortFixedSlotLinksSymmetry (slot : Fin 2) :
    let sys := groupSelfSys Dao.Core.Structure.SymmetryComposition.boolXorGroup
    let obs := fun (_ : Bool) => ()
    countSlotHits slot (List.finRange 2) = 1 ∧
    (List.finRange 2).length = 2 ∧
    pairObs obs (pairAct sys (false, false) (false, false)) =
      pairObs obs (pairAct sys (false, true) (false, false)) ∧
    relativeOffsets Dao.Core.Structure.SymmetryComposition.boolXorGroup (SymVec.ofPair (false, false)) ≠
      relativeOffsets Dao.Core.Structure.SymmetryComposition.boolXorGroup (SymVec.ofPair (false, true)) := by
  intro sys obs
  have hBound := symPermutedFixedSlotHitsAtMostOne 1 slot
  have hBlind := pairLocalBlindToRelativeSymmetry sys obs (fun _ _ => rfl)
    (false, false) (false, true) (false, false)
  have hRelNe : relativeOffsets Dao.Core.Structure.SymmetryComposition.boolXorGroup (SymVec.ofPair (false, false)) ≠
      relativeOffsets Dao.Core.Structure.SymmetryComposition.boolXorGroup (SymVec.ofPair (false, true)) :=
    fun hEq => Bool.noConfusion (SymVec.consInj hEq).1
  exact ⟨hBound.1, hBound.2, hBlind, hRelNe⟩

end SymmetryUpperBound

/-! ## §3 First error: loss or recovery by reserve (extending `DistinctionGenesis.genesisStep`) -/

section MarginDichotomy

/-- Raw `DistinctionGenesis.genesisStep` immediately drops `sMarked` to `reserve = 0` on `.keep`
and leaves `reserve = 0` under every subsequent action (since `genesisContOk` returns `false`
whenever `reserve = 0`). -/
theorem rawGenesisStepMarkedKeepZero :
    (genesisStep sMarked .keep).reserve = 0 ∧
    (∀ (s : GenesisState) (a : GenesisAct), s.reserve = 0 → (genesisStep s a).reserve = 0) := by
  refine ⟨rfl, ?_⟩
  intro s a hZero
  cases s with
  | mk c r o res rec =>
    dsimp only at hZero
    subst hZero
    rfl

/-- Reserve-gated wrapper around `DistinctionGenesis.genesisStep`: once `reserve = 0`, all
further actions freeze the state and prevent recovery (making depletion strictly absorbing even
under an oracle policy reading the full `GenesisState`). -/
def reserveGatedStep (s : GenesisState) (a : GenesisAct) : GenesisState :=
  match s.reserve with
  | 0 => s
  | _ + 1 => genesisStep s a

/-- Action-labelled process induced by `reserveGatedStep`. -/
def reserveGatedProcess : Process GenesisState GenesisAct where
  step s a t := t = reserveGatedStep s a

/-- **Irreversible Zero-Reserve Cliff (`genesisZeroReserveAbsorbing`):**
taking `.keep` from `sMarked` drops `reserve` to `0`, and under `reserveGatedProcess`, NO
subsequent action sequence—even from an oracle policy reading the full `GenesisState`—can ever
restore `0 < reserve`. -/
theorem genesisZeroReserveAbsorbing :
    let s₁ := reserveGatedStep sMarked .keep
    (genesisStep sMarked .keep).reserve = 0 ∧
    s₁.reserve = 0 ∧
    Invariant reserveGatedProcess (fun s => s.reserve = 0) ∧
    (∀ (as : List GenesisAct) (t : GenesisState),
      Trace reserveGatedProcess s₁ as t → t.reserve = 0 ∧ ¬ 0 < t.reserve) := by
  intro s₁
  have hInv : Invariant reserveGatedProcess (fun s => s.reserve = 0) := by
    intro s a t hStep hZero
    dsimp only [reserveGatedProcess] at hStep
    subst hStep
    dsimp only [reserveGatedStep]
    cases s with
    | mk c r o res rec =>
      dsimp only at hZero
      subst hZero
      rfl
  have hs₁Zero : s₁.reserve = 0 := rfl
  refine ⟨rfl, hs₁Zero, hInv, ?_⟩
  intro as t hTr
  have htZero : t.reserve = 0 := hInv.trace hTr hs₁Zero
  exact ⟨htZero, fun hPos => Nat.lt_irrefl 0 (htZero ▸ hPos)⟩

/-- Actions in the survivable first-error margin micro-world. -/
inductive SurvivableAct : Type where
  | blindAct : SurvivableAct
  | probe : SurvivableAct
  | adaptedAct : SurvivableAct

/-- State carrying remaining viability reserve `reserve`, whether a separating probe has been run
(`probed`), and whether post-probe recovery has succeeded (`recovered`). -/
structure SurvivableState where
  reserve : Nat
  probed : Bool
  recovered : Bool

/-- Deterministic transition with blind error cost `cErr`, probe cost `cProbe`, and post-probe
recovery gain `gRec`. Once `reserve = 0`, the state is strictly absorbing (no recovery possible). -/
def survivableStep (cErr cProbe gRec : Nat) (s : SurvivableState) (a : SurvivableAct) :
    SurvivableState :=
  match s.reserve with
  | 0 => s
  | _ + 1 =>
    match a with
    | .blindAct => ⟨s.reserve - cErr, s.probed, false⟩
    | .probe => ⟨s.reserve - cProbe, true, s.recovered⟩
    | .adaptedAct =>
      if s.probed then
        ⟨s.reserve + gRec, true, true⟩
      else
        ⟨s.reserve - cErr, false, false⟩

/-- Process induced by `survivableStep`. -/
def survivableProcess (cErr cProbe gRec : Nat) : Process SurvivableState SurvivableAct where
  step s a t := t = survivableStep cErr cProbe gRec s a

/-- Viability guard: strictly positive reserve. -/
def survivableSafe (s : SurvivableState) : Prop := 0 < s.reserve

/-- Recovery target: strictly positive reserve with `recovered = true`. -/
def survivableRecover (s : SurvivableState) : Prop := 0 < s.reserve ∧ s.recovered = true

/-- Post-error adaptive policy: probe once if unprobed, then take `adaptedAct`. -/
def survivableAdaptedPolicy (s : SurvivableState) : SurvivableAct :=
  if s.probed then .adaptedAct else .probe

/-- **First Error, Two Reserve Ranges (`firstErrorTwoReserveRanges`):**
starting from `s₀ := ⟨r, false, false⟩` and taking an initial blind error `.blindAct` to reach `s₁`:
1. **Cliff regime (`r ≤ cErr`):** `s₁.reserve = 0` (`¬ 0 < s₁.reserve`), and NO subsequent action
   sequence can ever restore `0 < reserve` (`survivableStep` freezes at reserve `0` by definition).
2. **Survivable regime (`cErr + cProbe < r`):** the learner survives the blind first error
   (`0 < r - cErr`), can afford a subsequent probe (`0 < r - cErr - cProbe`), and the closed-loop
   policy `survivableAdaptedPolicy` establishes BOTH `ViabilityKernel` and `OpenFuture` at `s₁`.
Nothing is stated for the range `cErr < r ≤ cErr + cProbe`, so this is not a full dichotomy. -/
theorem firstErrorTwoReserveRanges (r cErr cProbe gRec : Nat) :
    let s₀ : SurvivableState := ⟨r, false, false⟩
    let s₁ : SurvivableState := survivableStep cErr cProbe gRec s₀ .blindAct
    (r ≤ cErr →
      s₁.reserve = 0 ∧
      ¬ 0 < s₁.reserve ∧
      (∀ (as : List SurvivableAct) (t : SurvivableState),
        Trace (survivableProcess cErr cProbe gRec) s₁ as t → t.reserve = 0)) ∧
    (cErr + cProbe < r →
      0 < r - cErr ∧
      0 < r - cErr - cProbe ∧
      s₁.reserve = r - cErr ∧
      ViabilityKernel (policyProcess (survivableStep cErr cProbe gRec) survivableAdaptedPolicy)
        survivableSafe s₁ ∧
      OpenFuture (policyProcess (survivableStep cErr cProbe gRec) survivableAdaptedPolicy)
        survivableSafe survivableRecover s₁) := by
  intro s₀ s₁
  refine ⟨?_, ?_⟩
  · intro hLe
    have hs₁Zero : s₁.reserve = 0 := by
      dsimp only [s₁, s₀, survivableStep]
      cases r with
      | zero => rfl
      | succ k =>
        exact subEqZeroOfLe hLe
    have hInv : Invariant (survivableProcess cErr cProbe gRec) (fun s => s.reserve = 0) := by
      intro s a t hStep hZero
      dsimp only [survivableProcess] at hStep
      subst hStep
      dsimp only [survivableStep]
      cases s with
      | mk res pr rec =>
        dsimp only at hZero
        subst hZero
        rfl
    exact ⟨hs₁Zero, fun hPos => Nat.lt_irrefl 0 (hs₁Zero ▸ hPos),
      fun _ _ hTr => hInv.trace hTr hs₁Zero⟩
  · intro hMargin
    have hSubPos : ∀ {a b : Nat}, b < a → 0 < a - b := by
      intro a b hLt
      cases Nat.decEq (a - b) 0 with
      | isTrue hEq =>
        have hGe : a ≤ b := by
          have h1 : b ≤ a := Nat.le_of_lt hLt
          have hSum : b + (a - b) = a := addSubOfLe h1
          rw [hEq, Nat.add_zero] at hSum
          exact Nat.le_of_eq hSum.symm
        exact False.elim (Nat.not_lt_of_ge hGe hLt)
      | isFalse hNe =>
        exact Nat.pos_of_ne_zero hNe
    have hAfterErr : 0 < r - cErr :=
      hSubPos (Nat.lt_of_le_of_lt (Nat.le_add_right cErr cProbe) hMargin)
    have hAfterProbe : 0 < r - cErr - cProbe := by
      rw [subSub]
      exact hSubPos hMargin
    have hProbeLt : cProbe < r - cErr := by
      have h1 : r - cErr - cProbe + cProbe = r - cErr := by
        have hLe : cProbe ≤ r - cErr :=
          leSubOfAddLe (Nat.le_of_lt hMargin)
        exact subAddCancel hLe
      rw [← h1]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hAfterProbe) (Nat.le_refl _)
    have hs₁Eq : s₁ = ⟨r - cErr, false, false⟩ := by
      dsimp only [s₁, s₀, survivableStep]
      cases r with
      | zero => exact False.elim (Nat.not_lt_zero _ hMargin)
      | succ k => rfl
    let polProc := policyProcess (survivableStep cErr cProbe gRec) survivableAdaptedPolicy
    let K : SurvivableState → Prop := fun s =>
      (s.probed = false ∧ cProbe < s.reserve) ∨ (s.probed = true ∧ 0 < s.reserve)
    have hKInv : Invariant polProc K := by
      intro s _ t hStep hK
      dsimp only [polProc, policyProcess] at hStep
      subst hStep
      cases s with
      | mk res pr rec =>
        cases hK with
        | inl hUn =>
          have hPr : pr = false := hUn.1
          have hLt : cProbe < res := hUn.2
          subst hPr
          cases res with
          | zero => exact False.elim (Nat.not_lt_zero _ hLt)
          | succ k =>
            dsimp only [survivableAdaptedPolicy, survivableStep]
            exact Or.inr ⟨rfl, hSubPos hLt⟩
        | inr hPd =>
          have hPr : pr = true := hPd.1
          have hPos : 0 < res := hPd.2
          subst hPr
          cases res with
          | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
          | succ k =>
            dsimp only [survivableAdaptedPolicy, survivableStep]
            exact Or.inr ⟨rfl, Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_add_right (k + 1) gRec)⟩
    have hKSafe : ∀ s, K s → survivableSafe s := by
      intro s hK
      cases hK with
      | inl hUn => exact Nat.lt_of_le_of_lt (Nat.zero_le cProbe) hUn.2
      | inr hPd => exact hPd.2
    have hKs₁ : K s₁ := by
      rw [hs₁Eq]
      exact Or.inl ⟨rfl, hProbeLt⟩
    have hViab : ViabilityKernel polProc survivableSafe s₁ :=
      fun t hReach => hKSafe t (hKInv.reach hReach hKs₁)
    have hOpen : OpenFuture polProc survivableSafe survivableRecover s₁ := by
      intro t hReach
      have hKt : K t := hKInv.reach hReach hKs₁
      refine ⟨hKSafe t hKt, ?_⟩
      cases t with
      | mk res pr rec =>
        cases hKt with
        | inl hUn =>
          have hPr : pr = false := hUn.1
          have hLt : cProbe < res := hUn.2
          subst hPr
          let t1 := survivableStep cErr cProbe gRec ⟨res, false, rec⟩
            (survivableAdaptedPolicy ⟨res, false, rec⟩)
          let t2 := survivableStep cErr cProbe gRec t1 (survivableAdaptedPolicy t1)
          have hStep1 : polProc.step ⟨res, false, rec⟩ () t1 := rfl
          have hStep2 : polProc.step t1 () t2 := rfl
          have ht1Eq : t1 = ⟨res - cProbe, true, rec⟩ := by
            dsimp only [t1, survivableAdaptedPolicy, survivableStep]
            cases res with
            | zero => exact False.elim (Nat.not_lt_zero _ hLt)
            | succ k => rfl
          have hPos1 : 0 < res - cProbe := hSubPos hLt
          have ht2Rec : survivableRecover t2 := by
            dsimp only [t2]
            rw [ht1Eq]
            dsimp only [survivableAdaptedPolicy, survivableStep]
            cases hRes1 : res - cProbe with
            | zero => exact False.elim (Nat.lt_irrefl 0 (hRes1 ▸ hPos1))
            | succ m =>
              exact ⟨Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_right (m + 1) gRec), rfl⟩
          exact ⟨t2, Reach.trans (Reach.ofStep hStep1) (Reach.ofStep hStep2), ht2Rec⟩
        | inr hPd =>
          have hPr : pr = true := hPd.1
          have hPos : 0 < res := hPd.2
          subst hPr
          let t1 := survivableStep cErr cProbe gRec ⟨res, true, rec⟩
            (survivableAdaptedPolicy ⟨res, true, rec⟩)
          have hStep1 : polProc.step ⟨res, true, rec⟩ () t1 := rfl
          have ht1Rec : survivableRecover t1 := by
            dsimp only [t1, survivableAdaptedPolicy, survivableStep]
            cases res with
            | zero => exact False.elim (Nat.lt_irrefl 0 hPos)
            | succ m =>
              exact ⟨Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_right (m + 1) gRec), rfl⟩
          exact ⟨t1, Reach.ofStep hStep1, ht1Rec⟩
    exact ⟨hAfterErr, hAfterProbe, congrArg SurvivableState.reserve hs₁Eq, hViab, hOpen⟩

end MarginDichotomy

/-! ## §4 Contrastive Elimination over Given Ports with Given Basis Probes

The port list `Fin (n + 1)`, the rule that exactly one port decides the outcome, and the basis-probe
menu are all supplied; nothing here forms a new distinction or synthesizes a probe. -/

section ContrastiveAcquisition

/-- Coordinate lookup on `SymmetryComposition.SymVec`. -/
def symVecGet {A : Type u} : {n : Nat} → SymVec A n → Fin n → A
  | 0, _, i => Fin.elim0 i
  | _ + 1, v, ⟨0, _⟩ => v.head
  | _ + 1, v, ⟨k + 1, hk⟩ => symVecGet v.tail ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Lookup in `SymVec.replicate` always returns the replicated value. -/
theorem symVecGetReplicate {A : Type u} (a : A) :
    ∀ {n : Nat} (i : Fin n), symVecGet (SymVec.replicate a n) i = a
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => rfl
  | _ + 1, ⟨k + 1, hk⟩ => symVecGetReplicate a ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Standard basis vector in `SymVec Bool n` with `true` at coordinate `k` and `false` elsewhere. -/
def basisVec : {n : Nat} → Fin n → SymVec Bool n
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => .cons true (SymVec.replicate false n)
  | _ + 1, ⟨k + 1, hk⟩ => .cons false (basisVec ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- `basisVec k` evaluates to `true` at coordinate `k`. -/
theorem symVecGetBasisVecSelf :
    ∀ {n : Nat} (k : Fin n), symVecGet (basisVec k) k = true
  | 0, k => Fin.elim0 k
  | _ + 1, ⟨0, _⟩ => rfl
  | _ + 1, ⟨k + 1, hk⟩ => symVecGetBasisVecSelf ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- `basisVec k` evaluates to `false` at every coordinate `j ≠ k`. -/
theorem symVecGetBasisVecNe :
    ∀ {n : Nat} (k j : Fin n), j ≠ k → symVecGet (basisVec k) j = false
  | 0, k, _, _ => Fin.elim0 k
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, hNe => False.elim (hNe rfl)
  | _ + 1, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => symVecGetReplicate false ⟨j, Nat.lt_of_succ_lt_succ hj⟩
  | _ + 1, ⟨_ + 1, _⟩, ⟨0, _⟩, _ => rfl
  | _ + 1, ⟨k + 1, hk⟩, ⟨j + 1, hj⟩, hNe =>
    symVecGetBasisVecNe ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      (fun hEq => hNe (finEqOfValEq (congrArg Nat.succ (congrArg Fin.val hEq))))

/-- Boolean-port micro-world with hidden active port `active : Fin (n + 1)`. -/
structure PortWorld (n : Nat) where
  active : Fin (n + 1)

/-- Outcome of input vector `x : SymVec Bool (n + 1)` in port world `w`. -/
def portOutcome {n : Nat} (w : PortWorld n) (x : SymVec Bool (n + 1)) : Bool :=
  symVecGet x w.active

/-- Blind initial policy ignoring all ports and returning constant `false`. -/
def blindInitPolicy {n : Nat} (_ : SymVec Bool (n + 1)) : Bool := false

/-- Contrastive coordinate filter over given candidate indices `ks` (reads only `xOk`, `xFail`). -/
def contrastiveDiffPortsAux {n : Nat} (xOk xFail : SymVec Bool (n + 1)) :
    List (Fin (n + 1)) → List (Fin (n + 1))
  | [] => []
  | j :: rest =>
    if symVecGet xOk j != symVecGet xFail j then
      j :: contrastiveDiffPortsAux xOk xFail rest
    else
      contrastiveDiffPortsAux xOk xFail rest

/-- Contrastive difference extractor over the given ports: receives ONLY the contradiction pair
`(xOk, xFail)` (NO oracle index `active`, NO rule label) and returns all differing ports. -/
def contrastiveDiffPorts {n : Nat} (xOk xFail : SymVec Bool (n + 1)) : List (Fin (n + 1)) :=
  contrastiveDiffPortsAux xOk xFail (List.finRange (n + 1))

private theorem memContrastiveDiffPortsAux {n : Nat} (xOk xFail : SymVec Bool (n + 1))
    (k : Fin (n + 1)) :
    ∀ ks : List (Fin (n + 1)),
      k ∈ contrastiveDiffPortsAux xOk xFail ks ↔
        k ∈ ks ∧ symVecGet xOk k ≠ symVecGet xFail k
  | [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h.1)
  | j :: rest => by
    have ih := memContrastiveDiffPortsAux xOk xFail k rest
    dsimp only [contrastiveDiffPortsAux]
    cases hNe : (symVecGet xOk j != symVecGet xFail j) with
    | true =>
      have hDiffJ : symVecGet xOk j ≠ symVecGet xFail j := by
        intro hEq
        rw [hEq] at hNe
        cases hF : symVecGet xFail j <;> rw [hF] at hNe <;> exact Bool.noConfusion hNe
      constructor
      · intro hM
        cases hM with
        | head => exact ⟨.head _, hDiffJ⟩
        | tail _ hT => exact ⟨.tail _ (ih.mp hT).1, (ih.mp hT).2⟩
      · rintro ⟨hM, hDiffK⟩
        cases hM with
        | head => exact .head _
        | tail _ hT => exact .tail _ (ih.mpr ⟨hT, hDiffK⟩)
    | false =>
      have hEqJ : symVecGet xOk j = symVecGet xFail j := by
        cases h1 : symVecGet xOk j <;> cases h2 : symVecGet xFail j <;>
          rw [h1, h2] at hNe <;> first | rfl | exact Bool.noConfusion hNe
      constructor
      · intro hM
        exact ⟨.tail _ (ih.mp hM).1, (ih.mp hM).2⟩
      · rintro ⟨hM, hDiffK⟩
        cases hM with
        | head => exact False.elim (hDiffK hEqJ)
        | tail _ hT => exact ih.mpr ⟨hT, hDiffK⟩

/-- Exact membership characterization of `contrastiveDiffPorts`. -/
theorem memContrastiveDiffPorts {n : Nat} (xOk xFail : SymVec Bool (n + 1)) (k : Fin (n + 1)) :
    k ∈ contrastiveDiffPorts xOk xFail ↔ symVecGet xOk k ≠ symVecGet xFail k :=
  (memContrastiveDiffPortsAux xOk xFail k (List.finRange (n + 1))).trans
    ⟨And.right, fun hDiff => ⟨listMemFinRangeAll k, hDiff⟩⟩

private theorem nodupContrastiveDiffPortsAux {n : Nat} (xOk xFail : SymVec Bool (n + 1)) :
    ∀ {ks : List (Fin (n + 1))}, ks.Nodup → (contrastiveDiffPortsAux xOk xFail ks).Nodup
  | [], .nil => .nil
  | j :: rest, .cons hNot hRest => by
    have ih := nodupContrastiveDiffPortsAux xOk xFail hRest
    dsimp only [contrastiveDiffPortsAux]
    cases (symVecGet xOk j != symVecGet xFail j) with
    | true =>
      exact .cons
        (fun b hb hEq => hNot b ((memContrastiveDiffPortsAux xOk xFail b rest).mp hb).1 hEq)
        ih
    | false => exact ih

private theorem lengthContrastiveDiffPortsAuxLe {n : Nat} (xOk xFail : SymVec Bool (n + 1)) :
    ∀ ks : List (Fin (n + 1)), (contrastiveDiffPortsAux xOk xFail ks).length ≤ ks.length
  | [] => Nat.le_refl 0
  | j :: rest => by
    have ih := lengthContrastiveDiffPortsAuxLe xOk xFail rest
    dsimp only [contrastiveDiffPortsAux]
    cases (symVecGet xOk j != symVecGet xFail j) with
    | true => exact Nat.succ_le_succ ih
    | false => exact Nat.le_trans ih (Nat.le_succ rest.length)

/-- `AcquiredReading.Table` over candidate active ports `Fin (n + 1)` and probe vectors
`SymVec Bool (n + 1)`. -/
def portReadingTable (n : Nat) :
    Table (Fin (n + 1)) (SymVec Bool (n + 1)) Bool (Fin (n + 1)) where
  menu := (List.finRange (n + 1)).map basisVec
  read h x := symVecGet x h
  target h := h

/-- One hypothesis elimination step from an exact reply bit, reusing `AcquiredReading.receive`: given the
current surviving candidate ports `xs`, queried probe input `x`, and observed environment reply
bit `obsBit`, retain only ports agreeing with `obsBit`. -/
def contrastiveReceiveStep {n : Nat} (xs : List (Fin (n + 1)))
    (x : SymVec Bool (n + 1)) (obsBit : Bool) : List (Fin (n + 1)) :=
  receive (portReadingTable n) x obsBit xs

private theorem liveSingletonOfNodupMem {n : Nat} (cands : List (Fin (n + 1)))
    (k : Fin (n + 1)) (hMem : k ∈ cands) (hNodup : cands.Nodup) :
    let log := cands.map (fun j => (basisVec j, portOutcome ⟨k⟩ (basisVec j)))
    live (portReadingTable n) cands log = [k] := by
  intro log
  have hSub : ∀ h : Fin (n + 1), h ∈ live (portReadingTable n) cands log ↔ h = k := by
    intro h
    refine (liveIff (portReadingTable n) cands log h).trans ?_
    constructor
    · rintro ⟨hhCands, hAgree⟩
      cases decEq h.val k.val with
      | isTrue hEq => exact finEqOfValEq hEq
      | isFalse hNe =>
        have hLogMem : (basisVec h, portOutcome ⟨k⟩ (basisVec h)) ∈ log :=
          memMapOfMem (fun j => (basisVec j, portOutcome ⟨k⟩ (basisVec j))) hhCands
        have hBitEq : symVecGet (basisVec h) h = symVecGet (basisVec h) k :=
          hAgree (basisVec h, portOutcome ⟨k⟩ (basisVec h)) hLogMem
        rw [symVecGetBasisVecSelf h, symVecGetBasisVecNe h k (fun hEq => hNe (congrArg Fin.val hEq.symm))] at hBitEq
        exact False.elim (Bool.noConfusion hBitEq)
    · intro hEq
      subst hEq
      refine ⟨hMem, ?_⟩
      intro p hp
      obtain ⟨j, _, rfl⟩ := memMapInv (fun j => (basisVec j, portOutcome ⟨h⟩ (basisVec j))) hp
      rfl
  have hLiveNodup : ∀ (l : List (SymVec Bool (n + 1) × Bool)) (xs : List (Fin (n + 1))),
      xs.Nodup → (live (portReadingTable n) xs l).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons p ps ih =>
      intro xs hNd
      have hRecNd : ∀ (q : SymVec Bool (n + 1)) (r : Bool) (ys : List (Fin (n + 1))),
          ys.Nodup → (receive (portReadingTable n) q r ys).Nodup := by
        intro q r ys
        induction ys with
        | nil => intro _; exact .nil
        | cons y ys' ihY =>
          intro hNdY
          cases hNdY with
          | cons hNotIn hRest =>
            change (if (portReadingTable n).read y q = r
              then y :: receive (portReadingTable n) q r ys'
              else receive (portReadingTable n) q r ys').Nodup
            by_cases e : (portReadingTable n).read y q = r
            · rw [itePos' e]
              exact .cons (fun b hb => hNotIn b ((memReceive (portReadingTable n) q r ys' b).mp hb).1) (ihY hRest)
            · rw [iteNeg' e]
              exact ihY hRest
      exact hRecNd p.1 p.2 _ (ih xs hNd)
  have hNdOut := hLiveNodup log cands hNodup
  cases hOut : live (portReadingTable n) cands log with
  | nil =>
    have hIn : k ∈ live (portReadingTable n) cands log := (hSub k).mpr rfl
    rw [hOut] at hIn
    nomatch hIn
  | cons a rest =>
    have ha : a = k := (hSub a).mp (hOut ▸ List.Mem.head _)
    subst ha
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hNdCons : (a :: b :: bs).Nodup := hOut ▸ hNdOut
      have hb : b = a := (hSub b).mp (hOut ▸ List.Mem.tail _ (List.Mem.head _))
      cases hNdCons with
      | cons hNotIn _ => exact False.elim (hNotIn b (List.Mem.head _) hb.symm)

/-- Count of symmetric active-port worlds `k ∈ List.finRange (n + 1)` on which the learned
singleton hypothesis `[k]` (obtained after `n + 1` basis probes across `List.finRange (n + 1)`)
reproduces `portOutcome ⟨k⟩` across ALL inputs `x`. Contrasted against a `1`-query fixed
non-adaptive slot (`countSlotHits`). -/
def countEpisodeTwoHits {n : Nat} : List (Fin (n + 1)) → Nat
  | [] => 0
  | k :: rest =>
    (match live (portReadingTable n) (List.finRange (n + 1))
        ((List.finRange (n + 1)).map (fun j => (basisVec j, portOutcome ⟨k⟩ (basisVec j)))) with
     | [kHat] => match decEq kHat.val k.val with | .isTrue _ => 1 | .isFalse _ => 0
     | _ => 0) + countEpisodeTwoHits rest

/-- **Contrastive Port Identification over Given Ports, with Exact Replies (`contrastiveEliminationFindsActivePort`):**
whenever `(xOk, xFail)` produce opposite outcomes under hidden active port `k`
(`symVecGet xOk k ≠ symVecGet xFail k`):
1. `k ∈ contrastiveDiffPorts xOk xFail` (computed strictly without `k` or any rule label);
2. `contrastiveDiffPorts xOk xFail` has length `≤ n + 1` and no duplicates;
3. iterative elimination via `AcquiredReading.receive` (`AcquiredReading.live`) over the `≤ n + 1`
   basis probes derived from `contrastiveDiffPorts xOk xFail` (using only environment reply bits)
   narrows the candidate list to the exact singleton `[k]`;
4. on episode 2+, the recovered rule matches `portOutcome ⟨k⟩` on **every** input `x`, scoring
   **`n + 1` hits out of `n + 1` symmetric worlds** — strictly beating the `1`-query fixed
   non-adaptive slot `symPermutedFixedSlotHitsAtMostOne` (`1` out of `n + 1`) for all `n ≥ 1`.
   Note that the probe list is fixed before any reply (it is not adaptive), and that these hits are
   scored with all `n + 1` basis probes, against a single fixed slot query on the other side. -/
theorem contrastiveEliminationFindsActivePort {n : Nat}
    (k : Fin (n + 1)) (xOk xFail : SymVec Bool (n + 1))
    (hSplit : symVecGet xOk k ≠ symVecGet xFail k) :
    let cands := contrastiveDiffPorts xOk xFail
    let probeLog := cands.map (fun j => (basisVec j, portOutcome ⟨k⟩ (basisVec j)))
    k ∈ cands ∧
    cands.Nodup ∧
    cands.length ≤ n + 1 ∧
    live (portReadingTable n) cands probeLog = [k] ∧
    (∀ x : SymVec Bool (n + 1), (portReadingTable n).read k x = portOutcome ⟨k⟩ x) ∧
    countEpisodeTwoHits (n := n) (List.finRange (n + 1)) = n + 1 ∧
    (1 ≤ n → ∀ slot : Fin (n + 1),
      countSlotHits slot (List.finRange (n + 1)) <
        countEpisodeTwoHits (n := n) (List.finRange (n + 1))) := by
  intro cands probeLog
  have hMem : k ∈ cands := (memContrastiveDiffPorts xOk xFail k).mpr hSplit
  have hNd : cands.Nodup := nodupContrastiveDiffPortsAux xOk xFail (listNodupFinRange (n + 1))
  have hLen : cands.length ≤ n + 1 :=
    Nat.le_trans (lengthContrastiveDiffPortsAuxLe xOk xFail (List.finRange (n + 1)))
      (Nat.le_of_eq (listLengthFinRange (n + 1)))
  have hLive : live (portReadingTable n) cands probeLog = [k] :=
    liveSingletonOfNodupMem cands k hMem hNd
  have hEpTwoAll : ∀ xs : List (Fin (n + 1)), countEpisodeTwoHits (n := n) xs = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons m rest ih =>
      have hLiveM : live (portReadingTable n) (List.finRange (n + 1))
          ((List.finRange (n + 1)).map (fun j => (basisVec j, portOutcome ⟨m⟩ (basisVec j)))) = [m] :=
        liveSingletonOfNodupMem (List.finRange (n + 1)) m (listMemFinRangeAll m) (listNodupFinRange (n + 1))
      dsimp only [countEpisodeTwoHits]
      rw [hLiveM]
      dsimp only
      match decEq m.val m.val with
      | .isTrue _ =>
        rw [ih, Nat.add_comm]
        rfl
      | .isFalse hNe => exact False.elim (hNe rfl)
  have hHits : countEpisodeTwoHits (n := n) (List.finRange (n + 1)) = n + 1 :=
    (hEpTwoAll (List.finRange (n + 1))).trans (listLengthFinRange (n + 1))
  refine ⟨hMem, hNd, hLen, hLive, fun _ => rfl, hHits, ?_⟩
  intro hn slot
  rw [(symPermutedFixedSlotHitsAtMostOne n slot).1, hHits]
  exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)

/-- Open-world extension carrying an unrepresented hidden regime bit `hidden : Bool` outside
`SymVec Bool (n + 1)`. -/
structure OpenPortWorld (n : Nat) where
  active : Fin (n + 1)
  hidden : Bool

/-- Query language separating in-model port probes from an external consensus audit probe. -/
inductive OpenQuery (n : Nat) : Type where
  | inModel (x : SymVec Bool (n + 1)) : OpenQuery n
  | externalConsensus : OpenQuery n

/-- In-model queries read only `active` (ignoring `hidden`); `externalConsensus` exposes `hidden`. -/
def openPortRead {n : Nat} (w : OpenPortWorld n) : OpenQuery n → Bool
  | .inModel x => symVecGet x w.active
  | .externalConsensus => w.hidden

/-- **Open-World Shift Refutes Contrastive Synthesis (`openWorldShiftRefutesContrastiveSynthesis`,
`DE-30` boundary):**
explicitly instantiates BOTH `MisspecifiedInquiry.disagreementFiberSplit` and
`MisspecifiedInquiry.consensusNecessary`: when the true world `wOut` depends on an unrepresented
variable `hidden = true` outside `SymVec Bool (n + 1)` while matching `h₀ ∈ H` (`hidden = false`)
on all in-model probes:
1. every finite list `qs` of `H`-disagreement probes exhibits `Observation.FiberSplit` on the
   true target `w ↦ w.hidden`;
2. every exit-detecting probe family `probes : J → OpenQuery n` necessarily includes an
   `H`-consensus probe (a probe with zero distinguishing power inside `H`) separating `wOut`
   from `h₀`. -/
theorem openWorldShiftRefutesContrastiveSynthesis (n : Nat) :
    let H : OpenPortWorld n → Prop := fun w => w.hidden = false
    let A : OpenPortWorld n → Prop := fun w => w.hidden = true
    let h₀ : OpenPortWorld n := ⟨⟨0, Nat.zero_lt_succ n⟩, false⟩
    let wOut : OpenPortWorld n := ⟨⟨0, Nat.zero_lt_succ n⟩, true⟩
    let target : OpenPortWorld n → Bool := OpenPortWorld.hidden
    H h₀ ∧
    ¬ H wOut ∧
    MatchesOnDisagreements (openPortRead (n := n)) H wOut h₀ ∧
    (∀ qs : List (OpenQuery n),
      (∀ q, q ∈ qs → DisagreesOn (openPortRead (n := n)) H q) →
      FiberSplit (fun u => qs.map (openPortRead u)) (fun u => target u = target h₀)) ∧
    (∀ {J : Type} (probes : J → OpenQuery n),
      DetectsExit (openPortRead (n := n)) H A probes →
      ∃ j, ConsensusOn (openPortRead (n := n)) H (probes j) ∧
        openPortRead wOut (probes j) ≠ openPortRead h₀ (probes j)) := by
  intro H A h₀ wOut target
  have hMatchD : MatchesOnDisagreements (openPortRead (n := n)) H wOut h₀ := by
    intro q hDis
    cases q with
    | inModel x => rfl
    | externalConsensus =>
      rcases hDis with ⟨h₁, h₂, mh₁, mh₂, hNe⟩
      exact False.elim (hNe (mh₁.trans mh₂.symm))
  have hDiffT : target wOut ≠ target h₀ := fun hEq => Bool.noConfusion hEq
  refine ⟨rfl, fun h => Bool.noConfusion h, hMatchD, ?_, ?_⟩
  · intro qs hOnlyD
    exact disagreementFiberSplit (openPortRead (n := n)) H target hMatchD hDiffT qs hOnlyD
  · intro J probes hDetects
    exact consensusNecessary (openPortRead (n := n)) H (A := A) (w := wOut) (h₀ := h₀)
      rfl rfl hMatchD hDetects

end ContrastiveAcquisition

/-! ## §5 Uninformative feedback and exact missing-observation bounds -/

section Q14ProtocolAndBounds

/-- **Decoy-Feedback Blindness (`decoyFeedbackPreservesTwinBlindness`):**
if a feedback reply agrees on twin worlds `(w₀, w₁)` (`reply w₀ = reply w₁`), then the pair
`(prompt, reply)` STILL collapses `(w₀, w₁)`: every post-decoy predictor hits exact `1` out of `2`
on opposite-label unseen tests, and no `(prompt, reply)`-closed certificate separates
`label · = true`. -/
theorem decoyFeedbackPreservesTwinBlindness
    {W : Type u} {Prompt : Type v} {Reply : Type w}
    (prompt : W → Prompt) (reply : W → Reply) (label : W → Bool)
    {w₀ w₁ : W}
    (hSamePrompt : prompt w₀ = prompt w₁)
    (hSameReply : reply w₀ = reply w₁)
    (hLabel₀ : label w₀ = false) (hLabel₁ : label w₁ = true) :
    (∀ pred : Prompt × Reply → Bool,
      (if pred (prompt w₀, reply w₀) == label w₀ then 1 else 0) +
      (if pred (prompt w₁, reply w₁) == label w₁ then 1 else 0) = 1) ∧
    (∀ cert : W → Prop,
      Closed (fun a b => (prompt a, reply a) = (prompt b, reply b)) cert →
      ((∀ w, cert w → label w = true) → ¬ cert w₁) ∧
      ((∀ w, label w = true → cert w) → cert w₀) ∧
      ¬ ((∀ w, label w = true → cert w) ∧ (∀ w, cert w → label w = true))) := by
  have hPairEq : (prompt w₀, reply w₀) = (prompt w₁, reply w₁) := by
    rw [hSamePrompt, hSameReply]
  exact twinWorldPreProbeExactHalf (fun w => (prompt w, reply w)) label hPairEq hLabel₀ hLabel₁

/-- **Exact Missing-Observation Completion Bounds (`missingCompletionBoundsExact`):**
for any observed successes `s`, observed failures `f`, and missing outcomes `m`, every binary
completion `k ≤ m` keeps total successes in `[s, s + m]` and conserves trial count `s + f + m`,
with both endpoints (`k = 0` attaining `s`, `k = m` attaining `s + m`) constructively witnessed. -/
theorem missingCompletionBoundsExact (s f m : Nat) :
    (∀ k, k ≤ m → s ≤ s + k ∧ s + k ≤ s + m) ∧
    (0 ≤ m ∧ s + 0 = s) ∧
    (m ≤ m ∧ s + m = s + m) ∧
    (∀ k, k ≤ m → s + f + m = (s + k) + (f + (m - k))) := by
  refine ⟨fun k hk => ⟨Nat.le_add_right s k, Nat.add_le_add_left hk s⟩,
    ⟨Nat.zero_le m, Nat.add_zero s⟩,
    ⟨Nat.le_refl m, rfl⟩,
    ?_⟩
  intro k hk
  have hMk : k + (m - k) = m := addSubOfLe hk
  calc s + f + m
      = s + f + (k + (m - k)) := by rw [hMk]
    _ = s + (f + (k + (m - k))) := Nat.add_assoc s f (k + (m - k))
    _ = s + ((f + k) + (m - k)) := by rw [← Nat.add_assoc f k (m - k)]
    _ = s + ((k + f) + (m - k)) := by rw [Nat.add_comm f k]
    _ = s + (k + (f + (m - k))) := by rw [Nat.add_assoc k f (m - k)]
    _ = (s + k) + (f + (m - k)) := (Nat.add_assoc s k (f + (m - k))).symm

private theorem intSubOfNatEq (a b : Nat) : Int.ofNat a - Int.ofNat b = Int.subNatNat a b := by
  cases b with
  | zero =>
    have h := subNatNatOfGe (Nat.zero_le a)
    rw [Nat.sub_zero] at h
    exact h.symm
  | succ k => rfl

private theorem intSubLeSubOfNat {a b c d : Nat} (hac : a ≤ c) (hdb : d ≤ b) :
    Int.ofNat a - Int.ofNat b ≤ Int.ofNat c - Int.ofNat d := by
  change ((Int.ofNat c - Int.ofNat d) - (Int.ofNat a - Int.ofNat b)).NonNeg
  have hEq : (Int.ofNat c - Int.ofNat d) - (Int.ofNat a - Int.ofNat b) =
      Int.subNatNat (c + b) (a + d) := by
    rw [intSubOfNatEq c d, intSubOfNatEq a b, Int.sub_eq_add_neg, subNatNatNeg, subNatNatAdd,
      Nat.add_comm d a]
  rw [hEq, subNatNatOfGe (Nat.add_le_add hac hdb)]
  exact Int.NonNeg.mk _

/-- **Exact Rational Cross-Multiplied Gap Bounds (`missingGapLowerUpperExact`):**
justifies `aLow - bHigh ≤ gap ≤ aHigh - bLow` with zero floating point and zero division. For two
conditions `(sA, fA, mA)` and `(sB, fB, mB)` with totals `nA = sA + fA + mA`, `nB = sB + fB + mB`,
the cross-multiplied gap numerator over common denominator `nA * nB` lies between
`sA * nB - (sB + mB) * nA` (attained at `kA = 0, kB = mB`) and `(sA + mA) * nB - sB * nA`
(attained at `kA = mA, kB = 0`). -/
theorem missingGapLowerUpperExact (sA fA mA sB fB mB : Nat) :
    let nA := sA + fA + mA
    let nB := sB + fB + mB
    let gapNum := fun kA kB : Nat =>
      Int.ofNat ((sA + kA) * nB) - Int.ofNat ((sB + kB) * nA)
    let low := Int.ofNat (sA * nB) - Int.ofNat ((sB + mB) * nA)
    let high := Int.ofNat ((sA + mA) * nB) - Int.ofNat (sB * nA)
    (∀ kA kB, kA ≤ mA → kB ≤ mB → low ≤ gapNum kA kB ∧ gapNum kA kB ≤ high) ∧
    gapNum 0 mB = low ∧
    gapNum mA 0 = high := by
  intro nA nB gapNum low high
  refine ⟨?_, ?_, ?_⟩
  · intro kA kB hkA hkB
    have hALow : sA * nB ≤ (sA + kA) * nB :=
      Nat.mul_le_mul_right nB (Nat.le_add_right sA kA)
    have hAHigh : (sA + kA) * nB ≤ (sA + mA) * nB :=
      Nat.mul_le_mul_right nB (Nat.add_le_add_left hkA sA)
    have hBLow : sB * nA ≤ (sB + kB) * nA :=
      Nat.mul_le_mul_right nA (Nat.le_add_right sB kB)
    have hBHigh : (sB + kB) * nA ≤ (sB + mB) * nA :=
      Nat.mul_le_mul_right nA (Nat.add_le_add_left hkB sB)
    exact ⟨intSubLeSubOfNat hALow hBHigh, intSubLeSubOfNat hAHigh hBLow⟩
  · dsimp only [gapNum, low]
    rw [Nat.add_zero]
  · dsimp only [gapNum, high]
    rw [Nat.add_zero]

/-- **Separate bounds stated together (`onlineProbeBoundsTogether`):**
joins results of §§1–5 and `DistinctionGenesis.revisionThresholdNotEntailed` (`独 ⊭`). The ports
and probes are given, and no new distinction is formed:
1. Twin-world pre-probe exact `1/2` ceiling (`1` out of `2`);
2. Symmetry-permuted fixed-slot exact `1` out of `n + 1` ceiling;
3. Irreversible zero-reserve absorbing cliff (`genesisZeroReserveAbsorbing`);
4. Contrastive elimination over given ports with `n + 1` given basis probes, scoring above the
   one-query fixed slot (`1 < n + 1` for `n ≥ 1`), AND
   its open-world `DE-30` boundary (`openWorldShiftRefutesContrastiveSynthesis`);
5. Decoy-feedback blindness, exact missing-observation completion bounds, and `独 ⊭` value boundary
   (`revisionThresholdNotEntailed`). -/
theorem onlineProbeBoundsTogether
    {W : Type u} {Prompt : Type v} {Reply : Type w}
    (n : Nat) (hn : 1 ≤ n) (c s f m : Nat)
    (prompt : W → Prompt) (reply : W → Reply) (label : W → Bool)
    {w₀ w₁ : W}
    (hSamePrompt : prompt w₀ = prompt w₁)
    (hSameReply : reply w₀ = reply w₁)
    (hLabel₀ : label w₀ = false) (hLabel₁ : label w₁ = true)
    (k : Fin (n + 1)) (xOk xFail : SymVec Bool (n + 1))
    (hSplit : symVecGet xOk k ≠ symVecGet xFail k) :
    let H : OpenPortWorld n → Prop := fun w => w.hidden = false
    let A : OpenPortWorld n → Prop := fun w => w.hidden = true
    let h₀ : OpenPortWorld n := ⟨⟨0, Nat.zero_lt_succ n⟩, false⟩
    let wOut : OpenPortWorld n := ⟨⟨0, Nat.zero_lt_succ n⟩, true⟩
    (∀ pred : Prompt → Bool,
      (if pred (prompt w₀) == label w₀ then 1 else 0) +
      (if pred (prompt w₁) == label w₁ then 1 else 0) = 1) ∧
    (∀ slot : Fin (n + 1), countSlotHits slot (List.finRange (n + 1)) = 1) ∧
    ((genesisStep sMarked .keep).reserve = 0 ∧
      ∀ (as : List GenesisAct) (t : GenesisState),
        Trace reserveGatedProcess (reserveGatedStep sMarked .keep) as t → t.reserve = 0) ∧
    (live (portReadingTable n) (contrastiveDiffPorts xOk xFail)
        ((contrastiveDiffPorts xOk xFail).map (fun j => (basisVec j, portOutcome ⟨k⟩ (basisVec j)))) = [k] ∧
      ∀ slot : Fin (n + 1),
        countSlotHits slot (List.finRange (n + 1)) <
          countEpisodeTwoHits (n := n) (List.finRange (n + 1))) ∧
    (MatchesOnDisagreements (openPortRead (n := n)) H wOut h₀ ∧
      (∀ qs : List (OpenQuery n),
        (∀ q, q ∈ qs → DisagreesOn (openPortRead (n := n)) H q) →
        FiberSplit (fun u => qs.map (openPortRead u)) (fun u => OpenPortWorld.hidden u = OpenPortWorld.hidden h₀)) ∧
      (∀ {J : Type} (probes : J → OpenQuery n),
        DetectsExit (openPortRead (n := n)) H A probes →
        ∃ j, ConsensusOn (openPortRead (n := n)) H (probes j) ∧
          openPortRead wOut (probes j) ≠ openPortRead h₀ (probes j))) ∧
    (∀ pred : Prompt × Reply → Bool,
      (if pred (prompt w₀, reply w₀) == label w₀ then 1 else 0) +
      (if pred (prompt w₁, reply w₁) == label w₁ then 1 else 0) = 1) ∧
    (∀ kMiss, kMiss ≤ m → s ≤ s + kMiss ∧ s + kMiss ≤ s + m) ∧
    ¬ (∀ d' v', discoveryCostLaw d' v' → ChoseToPayRevision v') := by
  intro H A h₀ wOut
  have h1 := (twinWorldPreProbeExactHalf prompt label hSamePrompt hLabel₀ hLabel₁).1
  have h2 := fun slot : Fin (n + 1) => (symPermutedFixedSlotHitsAtMostOne n slot).1
  have h3 := genesisZeroReserveAbsorbing
  have h4 := contrastiveEliminationFindsActivePort k xOk xFail hSplit
  have h5 := openWorldShiftRefutesContrastiveSynthesis n
  have h6 := (decoyFeedbackPreservesTwinBlindness prompt reply label
    hSamePrompt hSameReply hLabel₀ hLabel₁).1
  have h7 := (missingCompletionBoundsExact s f m).1
  have h8 := (revisionThresholdNotEntailed c).2.2.2.2
  exact ⟨h1, h2, ⟨h3.1, fun as t hTr => (h3.2.2.2 as t hTr).1⟩,
    ⟨h4.2.2.2.1, h4.2.2.2.2.2.2 hn⟩, h5.2.2, h6, h7, h8⟩

end Q14ProtocolAndBounds

end Dao.Alignment.Theory.OnlineDistinctionGenesis
