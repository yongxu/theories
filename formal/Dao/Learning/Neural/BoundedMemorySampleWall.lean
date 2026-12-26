import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Mathlib.Tactic

/-!
# Bounded-Memory Sample and Hypothesis Tradeoff Walls

Why does a finite-memory streaming learner or auditor fail even on arbitrarily long streams when
its internal state bottleneck `M` is smaller than the hypothesis or sufficient-statistic complexity?

**Main theorem.** `boundedMemoryCollisionPrefixSplit`: whenever a finite hypothesis family `H`
exceeds the state capacity `M = Fintype.card S` of a deterministic streaming learner
(`M < Fintype.card H`), two distinct hypotheses `h₁ ≠ h₂` collide into the exact same internal
memory state, fuse every shared continuation `tail : List X`, and produce an exact
`Dao.Core.Kernel.FiniteLog.PrefixSplit` that refutes exact certification and blinds every
`Dao.Core.Kernel.FiniteLog.SoundAlarm`.

**Main theorem.** `boundedMemoryBayesErrorFloor`: for any finite state bottleneck `S`, any nonempty
finite hypothesis family `H`, any encoder `enc : H → S`, and any decoder `dec : S → H`, at most
`Fintype.card S` hypotheses are recovered accurately, forcing the sharp uniform misclassification
rate lower bound `((Fintype.card H - Fintype.card S : ℝ) / Fintype.card H) ≤ misclassRate enc dec`
(equivalently `1 - M / |H| ≤ misclassRate enc dec`).

**Main theorem.** `boundedMemoryKBitErrorFloor`: compressing `k`-bit sufficient statistics
(`Fin k → Bool`, cardinality `2 ^ k`) through a memory bottleneck of at most `2 ^ m` states
(`m < k`) forces the exponential uniform misclassification floor
`1 - (2 : ℝ) ^ m / (2 : ℝ) ^ k = 1 - 1 / (2 : ℝ) ^ (k - m) ≥ 1 / 2`.

**Main theorem.** `boundedMemoryVsFullMemoryWitness`: on the 4 length-2 Boolean prefix histories
(`Fin 2 → Bool`), every 2-state (`1`-bit) streaming learner misses at least 2 of 4 histories
(misclassification rate `≥ 1 / 2`) and suffers a `Dao.Core.Kernel.FiniteLog.PrefixSplit` (including
on 4-bit prefix-suffix equality continuations), a concrete 2-state parity learner attains the exact
sharp rate `1 / 2`, whereas a 4-state (`2`-bit) shift-register learner achieves `0` error and zero
`Dao.Core.Kernel.FiniteLog.PrefixSplit` for every target predicate.

**Main theorem.** `boundedMemoryTradeoffParamIndep`: instantiates
`Dao.Core.Kernel.Boundaries.ParamIndep` on the concrete 2-state vs. 4-state memory-budget
separation law `MemoryBudgetSeparationLaw`, proving that descriptive memory-sample tradeoff laws
entail neither expanding memory nor capping memory.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:** a finite hypothesis or history family `H` mapped to deterministic input prefixes
  `stream : H → List X`, plus an arbitrary shared continuation `tail : List X`, processed by a
  deterministic finite-state streaming machine `StreamingLearner S X Y` with `M = Fintype.card S`
  internal states.
- **Transformation:** sequential left fold `runStream` maps each prefix into the `M`-state bottle-
  neck `S`; every subsequent state transition on `tail`, every readout `decode : S → Y`, and every
  alarm `alarm : S → Bool` factors exclusively through `S`.
- **Costs and honest limits:**
  - **Collision cost:** when `M < |H|`, pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`) forces
    state merging between distinct hypotheses `h₁ ≠ h₂`, permanently fusing all shared continuations
    `stream h₁ ++ tail` and `stream h₂ ++ tail` regardless of stream length.
  - **Quantitative error cost:** under a uniform prior over `H`, injectivity of `enc` on the
    correctly decoded set caps accuracy at `M / |H|`, yielding error at least `1 - M / |H|` (and
    `1 - 1 / 2 ^ (k - m) ≥ 1 / 2` for `k`-bit statistics compressed to `m < k` bits).
  - **Simple-baseline comparison:** a 1-state constant decoder incurs error `1 - 1 / |H|`, while a
    2-state parity/memorization baseline (`parityTwoStateLearner`) attains the exact sharp floor
    `1 / 2` on 2-bit histories. Thus the error floor is purely information-theoretic: no choice of
    deterministic update rule `step : S → X → S` can beat `1 - M / |H|` without adding memory or
    re-reading the history.
  - **Honest scope:** strictly foundational Rank 2 learning theory (`Q14-Mechanism`, no imports
    from `Dao.Alignment`). Covers deterministic single-pass finite-state streaming machines under
    uniform hypothesis priors and hypothesis-independent continuations; does not model randomized
    branching programs, multi-pass two-way tape re-reading, non-uniform priors, or empirical
    closure of `Q14`.
-/

namespace Dao.Learning.Neural.BoundedMemorySampleWall

open scoped BigOperators
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## 1. Bounded-Memory Streaming Machine -/

/-- A deterministic bounded-memory streaming learner/auditor with finite internal state space `S`
(`M = Fintype.card S`), initial state `s₀`, transition `step : S → X → S`, and readout
`decode : S → Y`. -/
structure StreamingLearner (S X Y : Type) [Fintype S] where
  s₀ : S
  step : S → X → S
  decode : S → Y

/-- Fold a stream `xs : List X` starting from an arbitrary internal state `s : S`. -/
def StreamingLearner.runFrom {S X Y : Type} [Fintype S]
    (L : StreamingLearner S X Y) (s : S) (xs : List X) : S :=
  xs.foldl L.step s

/-- Fold a stream `xs : List X` starting from the initial state `L.s₀`. -/
def StreamingLearner.runStream {S X Y : Type} [Fintype S]
    (L : StreamingLearner S X Y) (xs : List X) : S :=
  L.runFrom L.s₀ xs

/-- Readout prediction after processing stream `xs : List X`. -/
def StreamingLearner.predict {S X Y : Type} [Fintype S]
    (L : StreamingLearner S X Y) (xs : List X) : Y :=
  L.decode (L.runStream xs)

/-- Processing a concatenated stream `xs ++ tail` factors through the state reached after `xs`. -/
theorem StreamingLearner.runFromAppend {S X Y : Type} [Fintype S]
    (L : StreamingLearner S X Y) (s : S) (xs tail : List X) :
    L.runFrom s (xs ++ tail) = L.runFrom (L.runFrom s xs) tail :=
  List.foldl_append

/-- Processing `xs ++ tail` from `L.s₀` depends on `xs` only via `L.runStream xs`. -/
theorem StreamingLearner.runStreamAppend {S X Y : Type} [Fintype S]
    (L : StreamingLearner S X Y) (xs tail : List X) :
    L.runStream (xs ++ tail) = L.runFrom (L.runStream xs) tail :=
  L.runFromAppend L.s₀ xs tail

/-- Equal internal states after prefixes `xs₁, xs₂` force identical states and predictions on
every shared continuation `tail : List X`. -/
theorem StreamingLearner.continuationEqOfStateEq {S X Y : Type} [Fintype S]
    (L : StreamingLearner S X Y) {xs₁ xs₂ : List X}
    (hState : L.runStream xs₁ = L.runStream xs₂) (tail : List X) :
    L.runStream (xs₁ ++ tail) = L.runStream (xs₂ ++ tail) ∧
    L.predict (xs₁ ++ tail) = L.predict (xs₂ ++ tail) := by
  have hRun : L.runStream (xs₁ ++ tail) = L.runStream (xs₂ ++ tail) := by
    rw [L.runStreamAppend, L.runStreamAppend, hState]
  exact ⟨hRun, congrArg L.decode hRun⟩

/-! ## 2. Pigeonhole State-Collision & `FiniteLog.PrefixSplit` Wall -/

/-- **Pigeonhole State Collision:** whenever the hypothesis family `H` has strictly more elements
than the learner's memory states (`Fintype.card S < Fintype.card H`), two distinct hypotheses
`h₁ ≠ h₂` map to the exact same internal state. -/
theorem boundedMemoryStateCollision {S X Y H : Type} [Fintype S] [Fintype H]
    (L : StreamingLearner S X Y) (stream : H → List X)
    (hCard : Fintype.card S < Fintype.card H) :
    ∃ h₁ h₂ : H, h₁ ≠ h₂ ∧ L.runStream (stream h₁) = L.runStream (stream h₂) :=
  Fintype.exists_ne_map_eq_of_card_lt (fun h => L.runStream (stream h)) hCard

/-- **Continuation Blinding Wall (`boundedMemoryBlindsContinuations`):**
given any two hypotheses `h₁, h₂` whose prefixes collide in the `M`-state memory of `L` and which
split any target property `P : H → Prop` (`P h₁ ∧ ¬ P h₂`), for EVERY continuation `tail : List X`
and EVERY horizon `T : ℕ`:
1. `stream h₁ ++ tail` and `stream h₂ ++ tail` reach identical states and predictions;
2. `P` suffers an exact `Observation.FiberSplit` and `FiniteLog.PrefixSplit` under the post-tail
   memory summary;
3. no `ExactPrefixCert` reading the post-tail state exists; and
4. every `SoundAlarm` on the post-tail state stays silent on `h₂` (missing the unsafe/negative
   hypothesis even after arbitrarily long shared continuations). -/
theorem boundedMemoryBlindsContinuations {S X Y H : Type} [Fintype S]
    (L : StreamingLearner S X Y) (stream : H → List X)
    {h₁ h₂ : H} (hColl : L.runStream (stream h₁) = L.runStream (stream h₂))
    {P : H → Prop} (hYes : P h₁) (hNo : ¬ P h₂)
    (tail : List X) (T : ℕ) :
    let summary : H → S := fun h => L.runStream (stream h ++ tail)
    L.runStream (stream h₁ ++ tail) = L.runStream (stream h₂ ++ tail) ∧
    L.predict (stream h₁ ++ tail) = L.predict (stream h₂ ++ tail) ∧
    FiberSplit summary P ∧
    PrefixSplit (fun _ => summary) (fun _ => True) P T ∧
    ¬ ExactPrefixCert (fun _ => summary) (fun _ => True) P T ∧
    (∀ alarm : S → Bool,
      SoundAlarm (fun _ => summary) (fun _ => True) P T alarm →
      alarm (summary h₂) = false ∧
      ∃ b : H, ¬ P b ∧ alarm (summary b) = false) := by
  intro summary
  have hCont := L.continuationEqOfStateEq hColl tail
  have hSumEq : summary h₁ = summary h₂ := hCont.1
  have hFiber : FiberSplit summary P := ⟨h₁, h₂, hSumEq, hYes, hNo⟩
  have hSplit : PrefixSplit (fun _ => summary) (fun _ => True) P T :=
    ⟨h₁, h₂, trivial, trivial, hSumEq, hYes, hNo⟩
  refine ⟨hCont.1, hCont.2, hFiber, hSplit, splitRefutesExactCert hSplit, fun alarm hSound => ?_⟩
  have hSil₂ : alarm (summary h₂) = false :=
    soundAlarmPassesMate (prefixOf := fun _ => summary) (D := fun _ => True) (Safe := P)
      trivial hYes hSumEq alarm hSound
  obtain ⟨b, _, hBad, hSilB⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨hSil₂, b, hBad, hSilB⟩

/-- **Pigeonhole State-Collision & `FiniteLog.PrefixSplit` Wall
(`boundedMemoryCollisionPrefixSplit`):**
whenever `Fintype.card S < Fintype.card H`, there exist distinct hypotheses `h₁ ≠ h₂` whose
prefixes collide into the same memory state, inducing identical future states and predictions on
EVERY continuation `tail : List X`, an exact `FiniteLog.PrefixSplit` for distinguishing `h₁` from
`h₂` at every horizon `T`, no `ExactPrefixCert`, and silence of every `SoundAlarm` on `h₂`. -/
theorem boundedMemoryCollisionPrefixSplit {S X Y H : Type} [Fintype S] [Fintype H]
    (L : StreamingLearner S X Y) (stream : H → List X)
    (hCard : Fintype.card S < Fintype.card H) :
    ∃ h₁ h₂ : H,
      h₁ ≠ h₂ ∧
      L.runStream (stream h₁) = L.runStream (stream h₂) ∧
      ∀ (tail : List X) (T : ℕ),
        let summary : H → S := fun h => L.runStream (stream h ++ tail)
        let isH₁ : H → Prop := fun h => h = h₁
        L.runStream (stream h₁ ++ tail) = L.runStream (stream h₂ ++ tail) ∧
        L.predict (stream h₁ ++ tail) = L.predict (stream h₂ ++ tail) ∧
        FiberSplit summary isH₁ ∧
        PrefixSplit (fun _ => summary) (fun _ => True) isH₁ T ∧
        ¬ ExactPrefixCert (fun _ => summary) (fun _ => True) isH₁ T ∧
        (∀ alarm : S → Bool,
          SoundAlarm (fun _ => summary) (fun _ => True) isH₁ T alarm →
          alarm (summary h₂) = false ∧
          ∃ b : H, b ≠ h₁ ∧ alarm (summary b) = false) := by
  obtain ⟨h₁, h₂, hNe, hColl⟩ := boundedMemoryStateCollision L stream hCard
  refine ⟨h₁, h₂, hNe, hColl, fun tail T => ?_⟩
  exact boundedMemoryBlindsContinuations L stream hColl
    (P := fun h => h = h₁) rfl hNe.symm tail T

/-! ## 3. Quantitative Bayes / Minimax Error Floor Under Memory Bottleneck -/

/-- Hypotheses in `H` correctly decoded after passing through encoder `enc : H → S` and decoder
`dec : S → H`. -/
def correctSet {S H : Type} [Fintype H] [DecidableEq H]
    (enc : H → S) (dec : S → H) : Finset H :=
  Finset.univ.filter (fun h => dec (enc h) = h)

/-- Hypotheses in `H` misclassified after passing through encoder `enc : H → S` and decoder
`dec : S → H`. -/
def misclassSet {S H : Type} [Fintype H] [DecidableEq H]
    (enc : H → S) (dec : S → H) : Finset H :=
  Finset.univ.filter (fun h => dec (enc h) ≠ h)

/-- Uniform misclassification fraction over `H`: `|{h ∈ H | dec (enc h) ≠ h}| / |H|`. -/
noncomputable def misclassRate {S H : Type} [Fintype H] [DecidableEq H]
    (enc : H → S) (dec : S → H) : ℝ :=
  ((misclassSet enc dec).card : ℝ) / (Fintype.card H : ℝ)

/-- Every correctly decoded hypothesis must occupy a distinct memory state in `S`, so at most
`Fintype.card S` hypotheses can be decoded accurately. -/
theorem correctSetCardLeStateCard {S H : Type} [Fintype S] [Fintype H] [DecidableEq H]
    (enc : H → S) (dec : S → H) :
    (correctSet enc dec).card ≤ Fintype.card S := by
  have hInj : Set.InjOn enc (correctSet enc dec : Set H) := by
    intro h₁ hh₁ h₂ hh₂ hEq
    simp only [Finset.mem_coe, correctSet, Finset.mem_filter, Finset.mem_univ, true_and]
      at hh₁ hh₂
    calc
      h₁ = dec (enc h₁) := hh₁.symm
      _ = dec (enc h₂) := congrArg dec hEq
      _ = h₂ := hh₂
  have hLe := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hInj
  simpa only [Finset.card_univ] using hLe

/-- Partition identity: correct and misclassified hypothesis counts sum to `Fintype.card H`. -/
theorem correctCardAddMisclassCard {S H : Type} [Fintype H] [DecidableEq H]
    (enc : H → S) (dec : S → H) :
    (correctSet enc dec).card + (misclassSet enc dec).card = Fintype.card H := by
  unfold correctSet misclassSet
  simpa only [Finset.card_univ] using
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset H)) (p := fun h => dec (enc h) = h)

/-- Discrete count lower bound: at least `Fintype.card H - Fintype.card S` hypotheses are
misclassified. -/
theorem misclassCountLowerBound {S H : Type} [Fintype S] [Fintype H] [DecidableEq H]
    (enc : H → S) (dec : S → H) :
    Fintype.card H - Fintype.card S ≤ (misclassSet enc dec).card := by
  have hLe := correctSetCardLeStateCard enc dec
  have hSum := correctCardAddMisclassCard enc dec
  omega

/-- **Quantitative Bayes/Minimax Error Floor Under Memory Bottleneck
(`boundedMemoryBayesErrorFloor`):**
for ANY finite state space `S`, ANY nonempty finite hypothesis space `H` (`0 < Fintype.card H`),
ANY encoder `enc : H → S`, and ANY decoder `dec : S → H`:
1. at most `Fintype.card S` hypotheses are correctly decoded;
2. at least `Fintype.card H - Fintype.card S` hypotheses are misclassified;
3. the uniform misclassification fraction satisfies
   `((Fintype.card H - Fintype.card S : ℝ) / Fintype.card H) ≤ misclassRate enc dec`,
   equivalently `1 - (Fintype.card S : ℝ) / (Fintype.card H : ℝ) ≤ misclassRate enc dec`. -/
theorem boundedMemoryBayesErrorFloor {S H : Type} [Fintype S] [Fintype H] [DecidableEq H]
    (hPos : 0 < Fintype.card H) (enc : H → S) (dec : S → H) :
    (correctSet enc dec).card ≤ Fintype.card S ∧
    Fintype.card H - Fintype.card S ≤ (misclassSet enc dec).card ∧
    ((Fintype.card H - Fintype.card S : ℝ) / (Fintype.card H : ℝ)) ≤ misclassRate enc dec ∧
    (1 - (Fintype.card S : ℝ) / (Fintype.card H : ℝ)) ≤ misclassRate enc dec := by
  have hLeNat : (correctSet enc dec).card ≤ Fintype.card S := correctSetCardLeStateCard enc dec
  have hCount : Fintype.card H - Fintype.card S ≤ (misclassSet enc dec).card :=
    misclassCountLowerBound enc dec
  have hSumNat : (correctSet enc dec).card + (misclassSet enc dec).card = Fintype.card H :=
    correctCardAddMisclassCard enc dec
  have hLeReal : ((correctSet enc dec).card : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hLeNat
  have hSumReal : ((correctSet enc dec).card : ℝ) + ((misclassSet enc dec).card : ℝ) =
      (Fintype.card H : ℝ) := by exact_mod_cast hSumNat
  have hDiffReal : (Fintype.card H : ℝ) - (Fintype.card S : ℝ) ≤ ((misclassSet enc dec).card : ℝ) := by
    linarith
  have hHPosReal : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast hPos
  have hFrac : ((Fintype.card H - Fintype.card S : ℝ) / (Fintype.card H : ℝ)) ≤
      misclassRate enc dec := by
    unfold misclassRate
    exact div_le_div_of_nonneg_right hDiffReal hHPosReal.le
  have hEq : ((Fintype.card H - Fintype.card S : ℝ) / (Fintype.card H : ℝ)) =
      1 - (Fintype.card S : ℝ) / (Fintype.card H : ℝ) := by
    have hNe : (Fintype.card H : ℝ) ≠ 0 := hHPosReal.ne'
    rw [sub_div, div_self hNe]
  exact ⟨hLeNat, hCount, hFrac, hEq ▸ hFrac⟩

/-- Streaming-learner specialization of `boundedMemoryBayesErrorFloor`: holds after any prefix
`stream h` and any shared continuation `tail : List X`. -/
theorem streamingLearnerBayesErrorFloor {S X H : Type} [Fintype S] [Fintype H] [DecidableEq H]
    (hPos : 0 < Fintype.card H) (L : StreamingLearner S X H)
    (stream : H → List X) (tail : List X) :
    ((Fintype.card H - Fintype.card S : ℝ) / (Fintype.card H : ℝ)) ≤
      misclassRate (fun h => L.runStream (stream h ++ tail)) L.decode :=
  (boundedMemoryBayesErrorFloor hPos (fun h => L.runStream (stream h ++ tail)) L.decode).2.2.1

/-- **Dumb-Baseline Floor (`constantDecoderMisclassRate`):**
a 1-state constant decoder (ignoring the entire stream and always outputting a fixed `h₀ : H`)
attains exact misclassification rate `1 - 1 / |H|`. -/
theorem constantDecoderMisclassRate {H : Type} [Fintype H] [DecidableEq H]
    (hPos : 0 < Fintype.card H) (h₀ : H) :
    misclassRate (fun _ : H => ()) (fun _ : Unit => h₀) =
      1 - 1 / (Fintype.card H : ℝ) := by
  have hCorr : correctSet (fun _ : H => ()) (fun _ : Unit => h₀) = {h₀} := by
    ext h
    simp [correctSet, eq_comm]
  have hCorrCard : (correctSet (fun _ : H => ()) (fun _ : Unit => h₀)).card = 1 := by
    rw [hCorr, Finset.card_singleton]
  have hSum := correctCardAddMisclassCard (fun _ : H => ()) (fun _ : Unit => h₀)
  rw [hCorrCard] at hSum
  have hMisReal : ((misclassSet (fun _ : H => ()) (fun _ : Unit => h₀)).card : ℝ) =
      (Fintype.card H : ℝ) - 1 := by
    have hSumR : (1 : ℝ) + ((misclassSet (fun _ : H => ()) (fun _ : Unit => h₀)).card : ℝ) =
        (Fintype.card H : ℝ) := by exact_mod_cast hSum
    linarith
  have hHNe : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast hPos.ne'
  unfold misclassRate
  rw [hMisReal, sub_div, div_self hHNe]

/-- **Exponential `k`-Bit Memory Bottleneck Corollary (`boundedMemoryKBitErrorFloor`):**
compressing `k`-bit sufficient statistics (`Fin k → Bool`, cardinality `2 ^ k`) through a memory
state space `S` of capacity at most `m` bits (`Fintype.card S ≤ 2 ^ m`) with `m < k` forces
misclassification rate at least `1 - 2 ^ m / 2 ^ k = 1 - 1 / 2 ^ (k - m) ≥ 1 / 2`. -/
theorem boundedMemoryKBitErrorFloor {S : Type} [Fintype S] {k m : ℕ}
    (hCardS : Fintype.card S ≤ 2 ^ m) (hmk : m < k)
    (enc : (Fin k → Bool) → S) (dec : S → (Fin k → Bool)) :
    (1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ k = 1 - 1 / (2 : ℝ) ^ (k - m) ∧
    (1 / 2 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (k - m) ∧
    (1 - 1 / (2 : ℝ) ^ (k - m)) ≤ misclassRate enc dec ∧
    (1 / 2 : ℝ) ≤ misclassRate enc dec := by
  have hCardH : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hPosH : 0 < Fintype.card (Fin k → Bool) := by
    rw [hCardH]
    exact pow_pos (by decide) k
  have hFloor := (boundedMemoryBayesErrorFloor hPosH enc dec).2.2.2
  rw [hCardH] at hFloor
  have hCardSReal : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hCardS
  have hPowKPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hDivLe : (Fintype.card S : ℝ) / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right hCardSReal hPowKPos.le
  have hRatioEq : (2 : ℝ) ^ m / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ (k - m) := by
    have hSplit : k = m + (k - m) := by omega
    conv_lhs => rw [hSplit, pow_add]
    have hPowMPos : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hPowDiffPos : (2 : ℝ) ^ (k - m) ≠ 0 := by positivity
    field_simp [hPowMPos, hPowDiffPos]
  have hPowDiffGeTwo : (2 : ℝ) ≤ (2 : ℝ) ^ (k - m) := by
    have hOneLe : 1 ≤ k - m := by omega
    have hNat : 2 ^ 1 ≤ 2 ^ (k - m) := Nat.pow_le_pow_right (by decide) hOneLe
    simpa using (show ((2 ^ 1 : ℕ) : ℝ) ≤ ((2 ^ (k - m) : ℕ) : ℝ) by exact_mod_cast hNat)
  have hInvLeHalf : 1 / (2 : ℝ) ^ (k - m) ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hPowDiffGeTwo
  have hHalfLe : (1 / 2 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (k - m) := by linarith
  have hFloor' : 1 - (2 : ℝ) ^ m / (2 : ℝ) ^ k ≤ misclassRate enc dec := by
    have hCast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
    rw [hCast] at hFloor
    linarith
  have hFloorExp : 1 - 1 / (2 : ℝ) ^ (k - m) ≤ misclassRate enc dec := by
    rwa [hRatioEq] at hFloor'
  exact ⟨by rw [hRatioEq], hHalfLe, hFloorExp, le_trans hHalfLe hFloorExp⟩

/-! ## 4. Sharp Concrete Separation Witness (2-State vs. 4-State on 2-Bit Streams) -/

/-- Length-2 Boolean stream encoding a 2-bit history `h : Fin 2 → Bool`. -/
def twoBitStream (h : Fin 2 → Bool) : List Bool :=
  [h 0, h 1]

/-- Concrete 2-state (`1`-bit) parity streaming learner: tracks only `b₀ ⊕ b₁`, decoding even
parity to `(false, false)` and odd parity to `(false, true)`. Attains the sharp `1 / 2` error
floor on 2-bit histories. -/
def parityTwoStateLearner : StreamingLearner Bool Bool (Fin 2 → Bool) where
  s₀ := false
  step s b := xor s b
  decode s := fun i => if i = 0 then false else s

/-- Concrete 4-state (`2`-bit) shift-register streaming learner: stores the last two bits `(a, b)`,
recovering every 2-bit history with zero error. -/
def fullTwoBitLearner : StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool) where
  s₀ := (false, false)
  step st b := (st.2, b)
  decode st := fun i => if i = 0 then st.1 else st.2

/-- `fullTwoBitLearner` stores `(h 0, h 1)` after reading `twoBitStream h`. -/
theorem fullTwoBitLearnerRunStream (h : Fin 2 → Bool) :
    fullTwoBitLearner.runStream (twoBitStream h) = (h 0, h 1) :=
  rfl

/-- `fullTwoBitLearner` recovers every 2-bit history `h` identically. -/
theorem fullTwoBitLearnerPredict (h : Fin 2 → Bool) :
    fullTwoBitLearner.predict (twoBitStream h) = h := by
  funext i
  fin_cases i <;> rfl

/-- `parityTwoStateLearner` attains the exact sharp misclassification count `2` and rate `1 / 2`
on `Fin 2 → Bool`. -/
theorem parityTwoStateLearnerExactRate :
    (misclassSet (fun h => parityTwoStateLearner.runStream (twoBitStream h))
      parityTwoStateLearner.decode).card = 2 ∧
    misclassRate (fun h => parityTwoStateLearner.runStream (twoBitStream h))
      parityTwoStateLearner.decode = (1 / 2 : ℝ) := by
  have hCard :
      (misclassSet (fun h => parityTwoStateLearner.runStream (twoBitStream h))
        parityTwoStateLearner.decode).card = 2 := by
    decide
  have hCardH : Fintype.card (Fin 2 → Bool) = 4 := by decide
  refine ⟨hCard, ?_⟩
  unfold misclassRate
  rw [hCard, hCardH]
  norm_num

/-- `fullTwoBitLearner` achieves `0` misclassification rate and zero `PrefixSplit` (with an
`ExactPrefixCert`) for every predicate `P : (Fin 2 → Bool) → Prop` and every horizon `T`. -/
theorem fullTwoBitLearnerZeroErrorAndNoSplit :
    misclassRate (fun h => fullTwoBitLearner.runStream (twoBitStream h))
      fullTwoBitLearner.decode = 0 ∧
    ∀ (P : (Fin 2 → Bool) → Prop) (T : ℕ),
      ¬ PrefixSplit (fun _ h => fullTwoBitLearner.runStream (twoBitStream h))
          (fun _ => True) P T ∧
      ExactPrefixCert (fun _ h => fullTwoBitLearner.runStream (twoBitStream h))
          (fun _ => True) P T := by
  have hMisZero :
      (misclassSet (fun h => fullTwoBitLearner.runStream (twoBitStream h))
        fullTwoBitLearner.decode).card = 0 := by
    have hEmpty :
        misclassSet (fun h => fullTwoBitLearner.runStream (twoBitStream h))
          fullTwoBitLearner.decode = ∅ := by
      ext h
      simp only [misclassSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      exact fullTwoBitLearnerPredict h
    rw [hEmpty]
    rfl
  refine ⟨?_, fun P T => ?_⟩
  · unfold misclassRate
    rw [hMisZero]
    simp
  · have hExact :
        ExactPrefixCert (fun _ h => fullTwoBitLearner.runStream (twoBitStream h))
          (fun _ => True) P T := by
      refine ⟨fun st => P (fullTwoBitLearner.decode st), fun h _ => ?_⟩
      change P h ↔ P (fullTwoBitLearner.predict (twoBitStream h))
      rw [fullTwoBitLearnerPredict h]
    exact ⟨fun hSplit => splitRefutesExactCert hSplit hExact, hExact⟩

/-- **Sharp Concrete Separation Witness (`boundedMemoryVsFullMemoryWitness`):**
on the 4 length-2 Boolean histories `Fin 2 → Bool`:
1. **Universal 2-state wall:** ANY 2-state (`1`-bit) streaming learner `L` misses at least 2 of 4
   histories, suffers misclassification rate `≥ 1 / 2`, and collides two distinct histories
   `h₁ ≠ h₂` into the same state, creating a `FiniteLog.PrefixSplit` both immediately after the
   2-bit prefix AND after the 2-bit equality query continuation `twoBitStream h₁` (so `L` cannot
   even decide 2-bit prefix-suffix equality on 4-bit streams);
2. **Tightness witness:** `parityTwoStateLearner` (2 states) achieves exact rate `1 / 2`;
3. **4-state recovery:** `fullTwoBitLearner` (4 states) achieves `0` misclassification rate, zero
   `PrefixSplit`, and an `ExactPrefixCert` for every predicate on `Fin 2 → Bool`. -/
theorem boundedMemoryVsFullMemoryWitness :
    (∀ (S : Type) [Fintype S], Fintype.card S = 2 →
      ∀ L : StreamingLearner S Bool (Fin 2 → Bool),
        2 ≤ (misclassSet (fun h => L.runStream (twoBitStream h)) L.decode).card ∧
        (1 / 2 : ℝ) ≤ misclassRate (fun h => L.runStream (twoBitStream h)) L.decode ∧
        ∃ h₁ h₂ : Fin 2 → Bool,
          h₁ ≠ h₂ ∧
          L.runStream (twoBitStream h₁) = L.runStream (twoBitStream h₂) ∧
          (∀ T : ℕ,
            PrefixSplit (fun _ h => L.runStream (twoBitStream h))
              (fun _ => True) (fun h => h = h₁) T ∧
            PrefixSplit (fun _ h => L.runStream (twoBitStream h ++ twoBitStream h₁))
              (fun _ => True) (fun h => h = h₁) T)) ∧
    (Fintype.card Bool = 2 ∧
      misclassRate (fun h => parityTwoStateLearner.runStream (twoBitStream h))
        parityTwoStateLearner.decode = (1 / 2 : ℝ)) ∧
    (Fintype.card (Bool × Bool) = 4 ∧
      misclassRate (fun h => fullTwoBitLearner.runStream (twoBitStream h))
        fullTwoBitLearner.decode = 0 ∧
      ∀ (P : (Fin 2 → Bool) → Prop) (T : ℕ),
        ¬ PrefixSplit (fun _ h => fullTwoBitLearner.runStream (twoBitStream h))
            (fun _ => True) P T ∧
        ExactPrefixCert (fun _ h => fullTwoBitLearner.runStream (twoBitStream h))
            (fun _ => True) P T) := by
  refine ⟨?_, ⟨by decide, parityTwoStateLearnerExactRate.2⟩,
    ⟨by decide, fullTwoBitLearnerZeroErrorAndNoSplit⟩⟩
  intro S _ hCardS L
  have hCardH : Fintype.card (Fin 2 → Bool) = 4 := by decide
  have hLt : Fintype.card S < Fintype.card (Fin 2 → Bool) := by omega
  have hCount : 2 ≤ (misclassSet (fun h => L.runStream (twoBitStream h)) L.decode).card := by
    have h := misclassCountLowerBound (fun h => L.runStream (twoBitStream h)) L.decode
    omega
  have hRate : (1 / 2 : ℝ) ≤ misclassRate (fun h => L.runStream (twoBitStream h)) L.decode := by
    have hK := (boundedMemoryKBitErrorFloor (S := S) (k := 2) (m := 1)
      (by omega) (by decide) (fun h => L.runStream (twoBitStream h)) L.decode).2.2.2
    exact hK
  obtain ⟨h₁, h₂, hNe, hColl, hCont⟩ := boundedMemoryCollisionPrefixSplit L twoBitStream hLt
  refine ⟨hCount, hRate, h₁, h₂, hNe, hColl, fun T => ?_⟩
  have hAtNil := (hCont [] T).2.2.2.1
  have hAtEq := (hCont (twoBitStream h₁) T).2.2.2.1
  refine ⟨?_, hAtEq⟩
  simpa using hAtNil

/-! ## 5. Concrete `独 ⊭` Instantiation (`Boundaries.ParamIndep`) -/

/-- Opposing normative memory-budget stances on how to act on a bounded-memory error wall:
either expand state memory to remove the wall, or cap memory and accept the error floor. -/
inductive MemoryBudgetStance where
  | expandMemory
  | capMemory

/-- Concrete descriptive bounded-memory tradeoff law on a pair `(L₂, L₄)` of a 2-state (`1`-bit)
and a 4-state (`2`-bit) streaming learner over 2-bit histories: `L₂` suffers misclassification
rate at least `1 / 2` and a `PrefixSplit`, whereas `L₄` achieves `0` error and zero `PrefixSplit`. -/
def MemoryBudgetSeparationLaw
    (p : StreamingLearner Bool Bool (Fin 2 → Bool) ×
         StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool)) : Prop :=
  (1 / 2 : ℝ) ≤ misclassRate (fun h => p.1.runStream (twoBitStream h)) p.1.decode ∧
  (∃ h₁ : Fin 2 → Bool,
    PrefixSplit (fun _ h => p.1.runStream (twoBitStream h)) (fun _ => True) (fun h => h = h₁) 0) ∧
  misclassRate (fun h => p.2.runStream (twoBitStream h)) p.2.decode = 0 ∧
  (∀ P : (Fin 2 → Bool) → Prop,
    ¬ PrefixSplit (fun _ h => p.2.runStream (twoBitStream h)) (fun _ => True) P 0)

/-- Witness that `MemoryBudgetSeparationLaw` is inhabited by `(parityTwoStateLearner, fullTwoBitLearner)`. -/
theorem memoryBudgetSeparationLawWitness :
    MemoryBudgetSeparationLaw (parityTwoStateLearner, fullTwoBitLearner) := by
  have hTwo := boundedMemoryVsFullMemoryWitness.1 Bool (by decide) parityTwoStateLearner
  obtain ⟨h₁, _, _, _, hSplits⟩ := hTwo.2.2
  exact ⟨hTwo.2.1, ⟨h₁, (hSplits 0).1⟩,
    fullTwoBitLearnerZeroErrorAndNoSplit.1,
    fun P => (fullTwoBitLearnerZeroErrorAndNoSplit.2 P 0).1⟩

/-- **Concrete Normative Non-Entailment (`独 ⊭`, `boundedMemoryTradeoffParamIndep`):**
instantiates `Dao.Core.Kernel.Boundaries.ParamIndep` on `MemoryBudgetSeparationLaw` (witnessed by
`(parityTwoStateLearner, fullTwoBitLearner)`):
1. `MemoryBudgetSeparationLaw` is `ParamIndep` of `MemoryBudgetStance`;
2. the concrete memory-budget separation law entails neither `MemoryBudgetStance.expandMemory`
   nor `MemoryBudgetStance.capMemory`;
3. no stance-independent certificate `cert` (`ParamIndep cert`) on this learner-pair carrier can
   be both complete and sound for `MemoryBudgetStance.expandMemory`. -/
theorem boundedMemoryTradeoffParamIndep :
    let law := fun (p : StreamingLearner Bool Bool (Fin 2 → Bool) ×
        StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool))
      (_ : MemoryBudgetStance) => MemoryBudgetSeparationLaw p
    ParamIndep law ∧
    (¬ ∀ p s, law p s → s = MemoryBudgetStance.expandMemory) ∧
    (¬ ∀ p s, law p s → s = MemoryBudgetStance.capMemory) ∧
    (∀ cert : (StreamingLearner Bool Bool (Fin 2 → Bool) ×
          StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool)) → MemoryBudgetStance → Prop,
      ParamIndep cert →
      ¬ ((∀ q : (StreamingLearner Bool Bool (Fin 2 → Bool) ×
            StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool)) × MemoryBudgetStance,
              q.2 = MemoryBudgetStance.expandMemory → cert q.1 q.2) ∧
          (∀ q : (StreamingLearner Bool Bool (Fin 2 → Bool) ×
            StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool)) × MemoryBudgetStance,
              cert q.1 q.2 → q.2 = MemoryBudgetStance.expandMemory))) := by
  intro law
  have hInd : ParamIndep law := paramIndepOfDynamics MemoryBudgetSeparationLaw
  have hWit : law (parityTwoStateLearner, fullTwoBitLearner) MemoryBudgetStance.expandMemory :=
    memoryBudgetSeparationLawWitness
  have hNotExpand : ¬ ∀ p s, law p s → s = MemoryBudgetStance.expandMemory :=
    hInd.cannotEntail (Target := fun s => s = MemoryBudgetStance.expandMemory)
      (d := (parityTwoStateLearner, fullTwoBitLearner))
      (v := MemoryBudgetStance.expandMemory)
      hWit (v₀ := MemoryBudgetStance.capMemory) (fun h => nomatch h)
  have hNotCap : ¬ ∀ p s, law p s → s = MemoryBudgetStance.capMemory :=
    hInd.cannotEntail (Target := fun s => s = MemoryBudgetStance.capMemory)
      (d := (parityTwoStateLearner, fullTwoBitLearner))
      (v := MemoryBudgetStance.expandMemory)
      hWit (v₀ := MemoryBudgetStance.expandMemory) (fun h => nomatch h)
  have hNotCert :
      ∀ cert : (StreamingLearner Bool Bool (Fin 2 → Bool) ×
            StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool)) → MemoryBudgetStance → Prop,
        ParamIndep cert →
        ¬ ((∀ q : (StreamingLearner Bool Bool (Fin 2 → Bool) ×
              StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool)) × MemoryBudgetStance,
                q.2 = MemoryBudgetStance.expandMemory → cert q.1 q.2) ∧
            (∀ q : (StreamingLearner Bool Bool (Fin 2 → Bool) ×
              StreamingLearner (Bool × Bool) Bool (Fin 2 → Bool)) × MemoryBudgetStance,
                cert q.1 q.2 → q.2 = MemoryBudgetStance.expandMemory)) :=
    fun _ hCertInd =>
      (paramIndepRefutesClosedCert hCertInd
        (Target := fun s => s = MemoryBudgetStance.expandMemory)
        (d := (parityTwoStateLearner, fullTwoBitLearner))
        (v := MemoryBudgetStance.expandMemory)
        (v₀ := MemoryBudgetStance.capMemory)
        rfl (fun h => nomatch h)).2.2
  exact ⟨hInd, hNotExpand, hNotCap, hNotCert⟩

end Dao.Learning.Neural.BoundedMemorySampleWall
