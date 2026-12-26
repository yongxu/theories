import Dao.Core.Kernel.Openness
import Dao.Core.Structure.CausalCompression
import Dao.Core.Kernel.Continuation
import Dao.Core.Communication.SerialStream

/-!
# Probes From a Given Word, Macros & Coordinate Focusing

**Main theorem.** `sameIffAllWordObsEq`: two states are continuation-equivalent under single-step observations iff every finite action word produces the same observed output from both.

Rank-0 module with facts on three topics. Despite the module name, how an
operator or a probe first comes about is not modelled; words, readouts and tests are given:

1. **Probes Built From a Given Word and Existing Readings (`演化回来`):**
   - Finite action-word probes `wordProbe step obs w p` are constructed directly from
     existing transitions and observations. The word `w` and the readout `p` are given.
   - Equivalence theorem: `wordObs` indistinguishability across all finite words is identical
     to `Continuation.Same`, proving when exogenous sensing is strictly required
     (`sameRefutesAllWordProbes`), and proving that a word that separates two
     states gives a probe that separates them. `wordProbeOpensDimension` also assumes that
     the probe decides the live predicate exactly at every state.
2. **Macro Coalescence, Safety Recovery & Recursive Horizon Lift:**
   - Elevating a distinguishing word `w` into `MacroAlphabet A` preserves exact replay while
     cutting `k`-fold step count from `k * w.length` to `k`; zero-leverage aliases (`cInline ≤ cRef`)
     never earn `CausalCompression.EarnsCoalescence`.
   - Concrete witnesses compare a probe that ends in an unsafe state with one that then recovers
     (the recovering probe still passes through the unsafe state), and
     demonstrate depth-`4` separation via depth-`2` macro promotion (`recursiveHorizonLiftWitness`).
3. **High-Dimensional Multi-Agent 1D Focusing & Permutation Grounding (`高维聚焦与共识`):**
   - Constructive pigeonhole transcript lower bound (`serialTranscriptPigeonholeSplit`):
     `vocab.length ^ T < reps.length` forces `FiberSplit` for any `T`-token encoder.
   - `d`-dimensional heterogeneous coordinate focusing (`fullAnchorWordSynchronizesAllAxes` vs
     `omittedAxisPreservesOrthogonalSplit` refuting closed certs via `agreeRefutesClosedCert`).
   - Pure `文 → 文` token-permutation example on `Bool` (`ungroundedPermutationSymmetryWall`).
     External checks on both `true` and `false` leave only the identity decoder
     (`externalJointClashBreaksPermutationSymmetry`).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Core.Communication.OperatorGenesis

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation

open Dao.Core.Kernel.Openness
open Dao.Core.Structure.CausalCompression
open Dao.Core.Kernel.Continuation
open Dao.Core.Communication.SerialStream


universe u v w

/-! ## §1. Probes Built From a Given Word and Existing Readings -/

/-- Terminal observation produced by rolling out finite action word `w` from state `s`. -/
def wordObs {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (w : List A) (s : S) : O :=
  obs (w.foldl step s)

/-- Boolean probe constructed solely from action word `w`, `step`, `obs`, and readout `p`. -/
def wordProbe {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (w : List A) (p : O → Bool) (s : S) : Bool :=
  p (wordObs step obs w s)

/-- Single-outcome observation predicate used to bridge `wordObs` with `Continuation.Same`. -/
def obsAsk {S : Type u} {O : Type w} (obs : S → O) (o : O) (s : S) : Prop :=
  obs s = o

/-- Exact equivalence: agreement on `wordObs` for all finite words iff `Continuation.Same`. -/
theorem sameIffAllWordObsEq {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (s₁ s₂ : S) :
    Same step (obsAsk obs) s₁ s₂ ↔
      ∀ w : List A, wordObs step obs w s₁ = wordObs step obs w s₂ := by
  constructor
  · intro hSame w
    exact (hSame (w, wordObs step obs w s₂)).mpr rfl
  · intro hAll ⟨w, o⟩
    have hEq := hAll w
    exact ⟨fun h1 => hEq.symm.trans h1, fun h2 => hEq.trans h2⟩

/-- **Impossibility Boundary (`sameRefutesAllWordProbes`, `0` axioms):**
under `Continuation.Same` (bisimilar behavioral equivalence), NO finite word `w` and readout `p`
over the existing action/observation alphabet can separate `s₁` from `s₂`. Exogenous sensing
is strictly necessary when `Same` holds. -/
theorem sameRefutesAllWordProbes {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) {s₁ s₂ : S}
    (hSame : Same step (obsAsk obs) s₁ s₂) :
    ∀ (w : List A) (p : O → Bool),
      wordProbe step obs w p s₁ = wordProbe step obs w p s₂ :=
  fun w p => congrArg p ((sameIffAllWordObsEq step obs s₁ s₂).mp hSame w)

/-- **Probe From a Distinguishing Word (`probeOfDistinguishingWord`, `0` axioms):**
given a word `w` whose rollout separates `s₁` and `s₂` in `obs`, and a Boolean equality test `eqO`
on observations, some readout `p` makes `(w, p)` a Boolean probe that separates them. The word and
the equality test are premises. -/
theorem probeOfDistinguishingWord {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (eqO : O → O → Bool)
    (hEqO : ∀ x y : O, eqO x y = true ↔ x = y)
    {s₁ s₂ : S} {w : List A}
    (hNe : wordObs step obs w s₁ ≠ wordObs step obs w s₂) :
    ∃ p : O → Bool,
      wordProbe step obs w p s₁ = true ∧
      wordProbe step obs w p s₂ = false ∧
      ¬ Same step (obsAsk obs) s₁ s₂ := by
  let p : O → Bool := fun o => eqO o (wordObs step obs w s₁)
  have h1 : wordProbe step obs w p s₁ = true := (hEqO _ _).mpr rfl
  have h2 : wordProbe step obs w p s₂ = false := by
    cases hBool : wordProbe step obs w p s₂ with
    | false => rfl
    | true =>
      have hEq : wordObs step obs w s₂ = wordObs step obs w s₁ := (hEqO _ _).mp hBool
      exact absurd hEq.symm hNe
  have hNotSame : ¬ Same step (obsAsk obs) s₁ s₂ := fun hSame =>
    Bool.noConfusion (h1.symm.trans ((sameRefutesAllWordProbes step obs hSame w p).trans h2))
  exact ⟨p, h1, h2, hNotSame⟩

/-- Contraction of any separating `wordProbe` refutes `Continuation.Same`. -/
theorem wordProbeSepRefutesSame {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) {s₁ s₂ : S}
    (hSep : ∃ (w : List A) (p : O → Bool), wordProbe step obs w p s₁ ≠ wordProbe step obs w p s₂) :
    ¬ Same step (obsAsk obs) s₁ s₂ := by
  intro hSame
  rcases hSep with ⟨w, p, hNe⟩
  exact hNe (sameRefutesAllWordProbes step obs hSame w p)

/-- **A Word Test That Decides the Live Predicate Opens a Dimension (`wordProbeOpensDimension`):**
when a live behavioral split coincides with a finite `wordProbe` test over `(step, O.obs, w, p)`,
`Openness.openByProbeOfAgreeWitness` applies. The word `w`, the readout `p` and the exact
agreement `hTest` of the test with `O.live` are premises.
Closed certificates fail, `SealingConstraint` breaks, `a` and `b` separate, and equal refined
observations heal the split. -/
theorem wordProbeOpensDimension {O₁ : OntologyStage.{u}} {A : Type v}
    (step : O₁.State → A → O₁.State) (w : List A) (p : O₁.Obs → Bool)
    (ctx : O₁.Ctx)
    (hTest : ∀ s : O₁.State, wordProbe step O₁.obs w p s = true ↔ O₁.live ctx s)
    {a b : O₁.State} (hAgree : O₁.obs a = O₁.obs b)
    (hYes : O₁.live ctx a) (hNo : ¬ O₁.live ctx b)
    (inSplitClass : O₁.Obs → Bool) (hIn : inSplitClass (O₁.obs a) = true) :
    (∀ cert : O₁.State → Prop, Closed (fun x y => O₁.obs x = O₁.obs y) cert →
      ¬ ((∀ u, O₁.live ctx u → cert u) ∧ (∀ u, cert u → O₁.live ctx u))) ∧
    ¬ SealingConstraint
      (openByProbe
        (DynamicFiberSplit.ofAgreeWitness ctx (wordProbe step O₁.obs w p) hTest hAgree hYes hNo)
        inSplitClass hIn).base ∧
    (probeStage O₁ inSplitClass).obs
        ((openByProbe
          (DynamicFiberSplit.ofAgreeWitness ctx (wordProbe step O₁.obs w p) hTest hAgree hYes hNo)
          inSplitClass hIn).embedState a) ≠
      (probeStage O₁ inSplitClass).obs
        ((openByProbe
          (DynamicFiberSplit.ofAgreeWitness ctx (wordProbe step O₁.obs w p) hTest hAgree hYes hNo)
          inSplitClass hIn).embedState b) ∧
    (∀ s₁ s₂ : O₁.State,
      inSplitClass (O₁.obs s₁) = true → inSplitClass (O₁.obs s₂) = true →
      (probeStage O₁ inSplitClass).obs
          ((openByProbe
            (DynamicFiberSplit.ofAgreeWitness ctx (wordProbe step O₁.obs w p) hTest hAgree hYes hNo)
            inSplitClass hIn).embedState s₁) =
        (probeStage O₁ inSplitClass).obs
          ((openByProbe
            (DynamicFiberSplit.ofAgreeWitness ctx (wordProbe step O₁.obs w p) hTest hAgree hYes hNo)
            inSplitClass hIn).embedState s₂) →
      (O₁.live ctx s₁ ↔ O₁.live ctx s₂)) :=
  openByProbeOfAgreeWitness ctx (wordProbe step O₁.obs w p) hTest hAgree hYes hNo
    inSplitClass hIn

/-! ## §2. Macro-Operator Coalescence, Safety Side-Condition & Horizon Lift -/

/-- Extended operator alphabet promoting a composite word into a single atomic symbol `Sum.inr ()`. -/
abbrev MacroAlphabet (A : Type u) : Type u := Sum A Unit

/-- Transition function interpreting primitive actions `Sum.inl a` and macro `Sum.inr () := w`. -/
def macroStep {S : Type u} {A : Type v} (step : S → A → S) (w : List A)
    (s : S) : MacroAlphabet A → S
  | .inl a => step s a
  | .inr () => w.foldl step s

/-- Structural repetition of a token `k` times (pure `Init` recursion). -/
def repeatTok {α : Type u} : Nat → α → List α
  | 0, _ => []
  | k + 1, x => x :: repeatTok k x

private theorem repeatTokLength {α : Type u} : ∀ (k : Nat) (x : α), (repeatTok k x).length = k
  | 0, _ => rfl
  | k + 1, x => congrArg Nat.succ (repeatTokLength k x)

private theorem listLenAppend {α : Type u} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys => by
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [listLenAppend xs ys, Nat.succ_add]

private theorem listLenMap {α : Type u} {β : Type v} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listLenMap f xs)

private theorem listFoldlAppend {S : Type u} {A : Type v} (step : S → A → S) :
    ∀ (xs ys : List A) (s : S), (xs ++ ys).foldl step s = ys.foldl step (xs.foldl step s)
  | [], _, _ => rfl
  | x :: xs, ys, s => listFoldlAppend step xs ys (step s x)

/-- Concatenating `k` copies of primitive word `w`. -/
def replicateConcat {A : Type v} : Nat → List A → List A
  | 0, _ => []
  | k + 1, w => w ++ replicateConcat k w

theorem replicateConcatLength {A : Type v} (k : Nat) (w : List A) :
    (replicateConcat k w).length = k * w.length := by
  induction k with
  | zero => exact (Nat.zero_mul w.length).symm
  | succ k ih =>
    change (w ++ replicateConcat k w).length = (k + 1) * w.length
    rw [listLenAppend w (replicateConcat k w), ih, Nat.succ_mul, Nat.add_comm]

theorem macroRepeatExactReplay {S : Type u} {A : Type v}
    (step : S → A → S) (w : List A) (k : Nat) (s : S) :
    (repeatTok k (Sum.inr () : MacroAlphabet A)).foldl (macroStep step w) s =
      (replicateConcat k w).foldl step s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change (repeatTok k (Sum.inr () : MacroAlphabet A)).foldl (macroStep step w)
        (w.foldl step s) =
      (w ++ replicateConcat k w).foldl step s
    rw [listFoldlAppend step w (replicateConcat k w) s]
    exact ih (w.foldl step s)

/-- Promoting `w` preserves exact trace replay while shrinking `k` replays from `k * w.length` to `k`. -/
theorem macroRepeatStepSavings {S : Type u} {A : Type v}
    (step : S → A → S) (w : List A) {k : Nat} (hk : 0 < k) (hw : 2 ≤ w.length) (s : S) :
    (repeatTok k (Sum.inr () : MacroAlphabet A)).foldl (macroStep step w) s =
        (replicateConcat k w).foldl step s ∧
      (repeatTok k (Sum.inr () : MacroAlphabet A)).length <
        (replicateConcat k w).length := by
  refine ⟨macroRepeatExactReplay step w k s, ?_⟩
  rw [repeatTokLength k _, replicateConcatLength]
  have hMul : k * 2 ≤ k * w.length := Nat.mul_le_mul_left k hw
  have hLt : k < k * 2 := by
    have hK2 : k + k = k * 2 := (Nat.mul_two k).symm
    have hAdd : k < k + k := Nat.lt_add_of_pos_right hk
    exact hK2 ▸ hAdd
  exact Nat.lt_of_lt_of_le hLt hMul

/-- Zero-leverage aliases (`cInline ≤ cRef`) never satisfy `EarnsCoalescence`, blocking vocabulary bloat. -/
theorem unitLengthMacroFailsLeverage (k cInline cDef cRef cDrift : Nat)
    (hAlias : cInline ≤ cRef) :
    ¬ EarnsCoalescence k cInline cDef cRef cDrift :=
  (Dao.Core.Structure.CausalCompression.zeroLeverageAliasNotOptimal.1 k cInline cDef cRef cDrift hAlias).1

/-- Concrete non-destructive recovery vs destructive probe witness (`0` axioms). -/
inductive RecoveryState where
  | goodClean
  | badTrapped
  | trap
  | recoveredSafe

inductive RecoveryAct where
  | inspect
  | recover

def recoveryStep : RecoveryState → RecoveryAct → RecoveryState
  | .goodClean, .inspect => .trap
  | .goodClean, .recover => .goodClean
  | .badTrapped, .inspect => .badTrapped
  | .badTrapped, .recover => .badTrapped
  | .trap, .inspect => .trap
  | .trap, .recover => .recoveredSafe
  | .recoveredSafe, .inspect => .recoveredSafe
  | .recoveredSafe, .recover => .recoveredSafe

def recoveryObs : RecoveryState → Bool
  | .goodClean => false
  | .badTrapped => false
  | .trap => true
  | .recoveredSafe => true

def recoverySafe : RecoveryState → Bool
  | .goodClean => true
  | .badTrapped => false
  | .trap => false
  | .recoveredSafe => true

/-- **Destructive Probe vs Safe Recovery Witness (`0` axioms):**
`[.inspect]` separates `(goodClean, badTrapped)` (`obs`: `true` vs `false`) but drops `goodClean`
into unsafe `trap`; appending `[.recover]` both distinguishes `(goodClean, badTrapped)` on `[.inspect]`
and lands `goodClean` back in `recoveredSafe` (`recoverySafe = true`). -/
theorem destructiveProbeVsRecoveredProbeWitness :
    recoveryObs .goodClean = recoveryObs .badTrapped ∧
    wordObs recoveryStep recoveryObs [.inspect] .goodClean ≠
      wordObs recoveryStep recoveryObs [.inspect] .badTrapped ∧
    recoverySafe ([.inspect].foldl recoveryStep .goodClean) = false ∧
    recoverySafe ([.inspect, .recover].foldl recoveryStep .goodClean) = true ∧
    wordObs recoveryStep recoveryObs [.inspect, .recover] .goodClean ≠
      wordObs recoveryStep recoveryObs [.inspect, .recover] .badTrapped := by
  refine ⟨rfl, ?_, rfl, rfl, ?_⟩
  · intro h
    exact Bool.noConfusion h
  · intro h
    exact Bool.noConfusion h

/-- Concrete 10-state automaton separating depth-2 search from recursive macro depth-4 reach. -/
inductive LiftState where
  | g0 | g1 | g2 | g3 | g4
  | b0 | b1 | b2 | b3 | b4

inductive LiftAct where
  | left
  | right

def liftStep : LiftState → LiftAct → LiftState
  | .g0, .left => .g1
  | .g0, .right => .g0
  | .g1, .left => .g1
  | .g1, .right => .g2
  | .g2, .left => .g3
  | .g2, .right => .g2
  | .g3, .left => .g3
  | .g3, .right => .g4
  | .g4, .left => .g4
  | .g4, .right => .g4
  | .b0, .left => .b1
  | .b0, .right => .b0
  | .b1, .left => .b1
  | .b1, .right => .b2
  | .b2, .left => .b3
  | .b2, .right => .b2
  | .b3, .left => .b3
  | .b3, .right => .b4
  | .b4, .left => .b4
  | .b4, .right => .b4

def liftObs : LiftState → Bool
  | .g0 => false
  | .g1 => false
  | .g2 => false
  | .g3 => false
  | .g4 => true
  | .b0 => false
  | .b1 => false
  | .b2 => false
  | .b3 => false
  | .b4 => false

/-- **Recursive Horizon-Lift Witness (`0` axioms):**
no primitive word of length `≤ 2` over `LiftAct` can separate `(g0, b0)` (`wordObs` is `false`
on both), yet promoting `w₁ = [.left, .right]` into `MacroAlphabet LiftAct` separates `(g0, b0)`
in just `2` macro steps `[.inr (), .inr ()]`. -/
theorem recursiveHorizonLiftWitness :
    liftObs .g0 = liftObs .b0 ∧
    (∀ w : List LiftAct, w.length ≤ 2 →
      wordObs liftStep liftObs w .g0 = wordObs liftStep liftObs w .b0) ∧
    wordObs (macroStep liftStep [.left, .right]) liftObs [.inr (), .inr ()] .g0 ≠
      wordObs (macroStep liftStep [.left, .right]) liftObs [.inr (), .inr ()] .b0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro w hLen
    match w with
    | [] => rfl
    | [a] => cases a <;> rfl
    | [a, b] => cases a <;> cases b <;> rfl
    | _ :: _ :: _ :: xs =>
      exact absurd hLen (Nat.not_le_of_gt
        (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ xs.length))))
  · intro h
    exact Bool.noConfusion h

/-! ## §3. High-Dimensional Multi-Agent 1D Focusing & Symmetry Grounding -/

private def flatMapList {α : Type u} {β : Type v} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ flatMapList f xs

/-- All words of exact length `t` over finite vocabulary `vocab`. -/
def wordsOfLen {V : Type u} (vocab : List V) : Nat → List (List V)
  | 0 => [[]]
  | t + 1 => flatMapList (fun v => (wordsOfLen vocab t).map (v :: ·)) vocab

private theorem lengthFlattenMap {α : Type u} {β : Type v} (xs : List α) (f : α → List β)
    (m : Nat) (hm : ∀ a, a ∈ xs → (f a).length = m) :
    (flatMapList f xs).length = xs.length * m := by
  induction xs with
  | nil => exact (Nat.zero_mul m).symm
  | cons a rest ih =>
    have hHead : (f a).length = m := hm a (.head rest)
    have hTail : (flatMapList f rest).length = rest.length * m :=
      ih (fun b hb => hm b (.tail a hb))
    change (f a ++ flatMapList f rest).length = (rest.length + 1) * m
    rw [listLenAppend (f a) (flatMapList f rest), hHead, hTail, Nat.succ_mul, Nat.add_comm]

theorem wordsOfLenLength {V : Type u} (vocab : List V) :
    ∀ t : Nat, (wordsOfLen vocab t).length = vocab.length ^ t
  | 0 => rfl
  | t + 1 => by
    change (flatMapList (fun v => (wordsOfLen vocab t).map (v :: ·)) vocab).length =
      vocab.length ^ (t + 1)
    rw [lengthFlattenMap vocab _ (vocab.length ^ t) (fun _ _ => by
      rw [listLenMap _ (wordsOfLen vocab t), wordsOfLenLength vocab t])]
    rw [Nat.pow_succ, Nat.mul_comm]

private theorem memAppendOfLeft {α : Type u} {b : α} {ys : List α} :
    ∀ {xs : List α}, b ∈ xs → b ∈ xs ++ ys
  | [], h => nomatch h
  | x :: rest, h => by
    cases h with
    | head => exact .head (rest ++ ys)
    | tail _ hTail => exact .tail x (memAppendOfLeft hTail)

private theorem memAppendOfRight {α : Type u} {b : α} {ys : List α} :
    ∀ (xs : List α), b ∈ ys → b ∈ xs ++ ys
  | [], h => h
  | x :: rest, h => .tail x (memAppendOfRight rest h)

private theorem memFlatMapOf {α : Type u} {β : Type v} {f : α → List β} {a : α} {b : β} :
    ∀ {xs : List α}, a ∈ xs → b ∈ f a → b ∈ flatMapList f xs
  | [], ha, _ => nomatch ha
  | x :: rest, ha, hb => by
    cases ha with
    | head => exact memAppendOfLeft hb
    | tail _ hRest => exact memAppendOfRight (f x) (memFlatMapOf hRest hb)

theorem memWordsOfLen {V : Type u} (vocab : List V) :
    ∀ (t : Nat) (w : List V), w.length = t → (∀ v, v ∈ w → v ∈ vocab) → w ∈ wordsOfLen vocab t
  | 0, [], _, _ => .head []
  | 0, _ :: _, hLen, _ => nomatch hLen
  | _ + 1, [], hLen, _ => nomatch hLen
  | t + 1, v :: rest, hLen, hMem =>
    memFlatMapOf (hMem v (.head rest))
      (memMapOf (memWordsOfLen vocab t rest (Nat.succ.inj hLen) (fun u hu => hMem u (.tail v hu))))

private def nthOrDefault {α : Type u} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthOrDefault d xs n

private theorem nthOrDefaultMem {α : Type u} (d : α) :
    ∀ {xs : List α} {i : Nat}, i < xs.length → nthOrDefault d xs i ∈ xs
  | [], _, hi => nomatch hi
  | _ :: rest, 0, _ => .head rest
  | x :: _, _ + 1, hi =>
    .tail x (nthOrDefaultMem d (Nat.lt_of_succ_lt_succ hi))

private theorem distinctNthOrDefaultNe {α : Type u} (d : α) :
    ∀ {xs : List α} (_hDist : Distinct xs) {i j : Nat},
      i < xs.length → j < xs.length → i ≠ j → nthOrDefault d xs i ≠ nthOrDefault d xs j
  | [], _, _, _, hi, _, _ => nomatch hi
  | _ :: _, ⟨_, _⟩, 0, 0, _, _, hNe => absurd rfl hNe
  | x :: rest, ⟨hFresh, _⟩, 0, j + 1, _, hj, _ => fun hEq =>
    let hEq' : x = nthOrDefault d rest j := hEq
    hFresh (hEq' ▸ nthOrDefaultMem d (Nat.lt_of_succ_lt_succ hj))
  | x :: rest, ⟨hFresh, _⟩, i + 1, 0, hi, _, _ => fun hEq =>
    let hEq' : nthOrDefault d rest i = x := hEq
    hFresh (hEq' ▸ nthOrDefaultMem d (Nat.lt_of_succ_lt_succ hi))
  | _ :: _, ⟨_, hRest⟩, _ + 1, _ + 1, hi, hj, hNe =>
    distinctNthOrDefaultNe d hRest (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      (fun h => hNe (congrArg Nat.succ h))

/-- **Information-Theoretic Serial Focusing Lower Bound (`0` axioms):**
any `T`-token transcript encoder over `vocab` (`B = vocab.length`) evaluated on a `Distinct` list
`reps` with `vocab.length ^ T < reps.length` MUST collide on two distinct representatives `s₁ ≠ s₂`,
inducing a `FiberSplit` for any predicate separating `(s₁, s₂)` and refuting transcript-closed certs. -/
theorem serialTranscriptPigeonholeSplit {S : Type u} {V : Type v}
    (vocab : List V) (T : Nat) (reps : List S) (hDist : Distinct reps)
    (enc : S → List V)
    (hLen : ∀ s, s ∈ reps → (enc s).length = T)
    (hAlpha : ∀ s, s ∈ reps → ∀ v, v ∈ enc s → v ∈ vocab)
    (hShort : vocab.length ^ T < reps.length) :
    ∃ s₁ s₂ : S, s₁ ∈ reps ∧ s₂ ∈ reps ∧ s₁ ≠ s₂ ∧ enc s₁ = enc s₂ ∧
      ∀ P : S → Prop, P s₁ → ¬ P s₂ →
        FiberSplit enc P ∧
        ∀ cert : S → Prop, Closed (fun x y => enc x = enc y) cert →
          ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u)) := by
  let ys := wordsOfLen vocab T
  have hYLen : ys.length < reps.length := (wordsOfLenLength vocab T).symm ▸ hShort
  cases reps with
  | nil => exact nomatch Nat.not_lt_zero _ hYLen
  | cons r0 rs =>
    let g : Nat → S := fun n => nthOrDefault r0 (r0 :: rs) n
    have hgBound : ∀ n, n ≤ ys.length → enc (g n) ∈ ys := by
      intro n hn
      have hnLt : n < (r0 :: rs).length := Nat.lt_of_le_of_lt hn hYLen
      have hMem : g n ∈ r0 :: rs := nthOrDefaultMem r0 hnLt
      exact memWordsOfLen vocab T (enc (g n)) (hLen _ hMem) (hAlpha _ hMem)
    rcases revisitsWithin ys (fun n => enc (g n)) hgBound with ⟨i, j, hij, hjLe, hCol⟩
    have hiReal : i < (r0 :: rs).length :=
      Nat.lt_of_lt_of_le hij (Nat.le_of_lt (Nat.lt_of_le_of_lt hjLe hYLen))
    have hjReal : j < (r0 :: rs).length := Nat.lt_of_le_of_lt hjLe hYLen
    have hNe : g i ≠ g j := distinctNthOrDefaultNe r0 hDist hiReal hjReal (Nat.ne_of_lt hij)
    exact ⟨g i, g j, nthOrDefaultMem r0 hiReal, nthOrDefaultMem r0 hjReal,
      hNe, hCol, fun P hYes hNo =>
        ⟨⟨g i, g j, hCol, hYes, hNo⟩, fun cert hClosed =>
          (@agreeRefutesClosedCert S (fun x y => enc x = enc y) P (g i) (g j)
            hCol hYes hNo cert hClosed).2.2⟩⟩

/-- Heterogeneous agent supporting modular axis-isolated coordinate updates on `Fin d → Bool`. -/
structure CoordFocusAgent (S : Type u) (d : Nat) where
  task : S → Fin d → Bool
  anchor : S → Fin d → Bool → S
  anchorHit : ∀ s i v, task (anchor s i v) i = v
  anchorPres : ∀ s i j v, j ≠ i → task (anchor s i v) j = task s j

/-- Running a serial sequence of coordinate-anchoring tokens `(axis, value)`. -/
def runAnchors {S : Type u} {d : Nat} (ag : CoordFocusAgent S d)
    (w : List (Fin d × Bool)) (s : S) : S :=
  w.foldl (fun st p => ag.anchor st p.1 p.2) s

private theorem runAnchorsPreservesUnmentioned {S : Type u} {d : Nat}
    (ag : CoordFocusAgent S d) (j : Fin d) :
    ∀ (w : List (Fin d × Bool)) (s : S),
      (∀ v, (j, v) ∉ w) → ag.task (runAnchors ag w s) j = ag.task s j
  | [], _, _ => rfl
  | (i, v) :: rest, s, hNo => by
    have hNe : j ≠ i := fun hEq => hNo v (hEq ▸ .head rest)
    have hRest := runAnchorsPreservesUnmentioned ag j rest (ag.anchor s i v)
      (fun u hu => hNo u (.tail (i, v) hu))
    exact hRest.trans (ag.anchorPres s i j v hNe)

private theorem natEqDec : ∀ a b : Nat, a = b ∨ a ≠ b
  | 0, 0 => .inl rfl
  | 0, _ + 1 => .inr Nat.noConfusion
  | _ + 1, 0 => .inr Nat.noConfusion
  | a + 1, b + 1 =>
    match natEqDec a b with
    | .inl h => .inl (congrArg Nat.succ h)
    | .inr hNe => .inr (fun hEq => hNe (Nat.succ.inj hEq))

private theorem finEqDec {d : Nat} (a b : Fin d) : a = b ∨ a ≠ b :=
  match natEqDec a.val b.val with
  | .inl hVal => .inl (by cases a; cases b; cases hVal; rfl)
  | .inr hNe => .inr (fun hEq => hNe (congrArg Fin.val hEq))

private theorem memDecAxis {d : Nat} (i : Fin d) :
    ∀ (w : List (Fin d × Bool)), (∃ u, (i, u) ∈ w) ∨ (∀ u, (i, u) ∉ w)
  | [] => .inr (fun _ h => nomatch h)
  | (k, b) :: rest =>
    match finEqDec i k with
    | .inl hEq => .inl ⟨b, hEq ▸ .head rest⟩
    | .inr hNe =>
      match memDecAxis i rest with
      | .inl hRest =>
        let ⟨u, hu⟩ := hRest
        .inl ⟨u, .tail (k, b) hu⟩
      | .inr hNone =>
        .inr (fun u hu => by
          cases hu with
          | head => exact hNe rfl
          | tail _ hTail => exact hNone u hTail)

/-- Single coordinate update makes any pair of heterogeneous states agree on axis `i` afterwards,
once `(i, v)` appears in `w`. -/
theorem anchorMentionForcesAxisAgreement {S₁ : Type u} {S₂ : Type v} {d : Nat}
    (A : CoordFocusAgent S₁ d) (B : CoordFocusAgent S₂ d) (i : Fin d) :
    ∀ (w : List (Fin d × Bool)) (v : Bool), (i, v) ∈ w →
      ∀ (s₁ : S₁) (s₂ : S₂),
        A.task (runAnchors A w s₁) i = B.task (runAnchors B w s₂) i
  | [], _, hMem, _, _ => nomatch hMem
  | (k, b) :: rest, v, hMem, s₁, s₂ => by
    rcases memConsCases hMem with hHd | hTl
    · have hKi : k = i := congrArg Prod.fst hHd.symm
      have hBv : b = v := congrArg Prod.snd hHd.symm
      rw [hKi, hBv]
      rcases memDecAxis i rest with ⟨u, hu⟩ | hNone
      · exact anchorMentionForcesAxisAgreement A B i rest u hu (A.anchor s₁ i v) (B.anchor s₂ i v)
      · have hA := runAnchorsPreservesUnmentioned A i rest (A.anchor s₁ i v) hNone
        have hB := runAnchorsPreservesUnmentioned B i rest (B.anchor s₂ i v) hNone
        exact hA.trans ((A.anchorHit s₁ i v).trans ((B.anchorHit s₂ i v).symm.trans hB.symm))
    · exact anchorMentionForcesAxisAgreement A B i rest v hTl (A.anchor s₁ k b) (B.anchor s₂ k b)

/-- **High-Dimensional Coordinate Focusing Theorem (`0` axioms):**
any serial anchor stream covering all `d` task axes synchronizes two completely heterogeneous
carriers `(S₁, S₂)` across every task axis for all initial private states. -/
theorem fullAnchorWordSynchronizesAllAxes {S₁ : Type u} {S₂ : Type v} {d : Nat}
    (A : CoordFocusAgent S₁ d) (B : CoordFocusAgent S₂ d)
    (w : List (Fin d × Bool))
    (hCover : ∀ i : Fin d, ∃ v : Bool, (i, v) ∈ w) :
    ∀ (s₁ : S₁) (s₂ : S₂) (i : Fin d),
      A.task (runAnchors A w s₁) i = B.task (runAnchors B w s₂) i := by
  intro s₁ s₂ i
  rcases hCover i with ⟨v, hv⟩
  exact anchorMentionForcesAxisAgreement A B i w v hv s₁ s₂

/-- **Orthogonal Partial-Focus Pseudoconsensus Theorem (`0` axioms):**
if coordinate `j` is omitted from anchor stream `w`, even after all other `d - 1` axes synchronize,
two states agreeing on all other `d - 1` axes but differing on `j` remain split after `w`,
refuting every surface-closed cert (when surface projection drops `j`). -/
theorem omittedAxisPreservesOrthogonalSplit {S : Type u} {d : Nat}
    (A : CoordFocusAgent S d) (w : List (Fin d × Bool)) (j : Fin d)
    (hOmit : ∀ v : Bool, (j, v) ∉ w)
    {s₁ s₂ : S}
    (hOtherSync : ∀ i : Fin d, i ≠ j → ∃ v : Bool, (i, v) ∈ w)
    (hDiffJ : A.task s₁ j ≠ A.task s₂ j)
    (surfaceObs : (Fin d → Bool) → (Fin d → Bool))
    (hDropJ : ∀ f g : Fin d → Bool, (∀ i, i ≠ j → f i = g i) → surfaceObs f = surfaceObs g) :
    surfaceObs (A.task (runAnchors A w s₁)) = surfaceObs (A.task (runAnchors A w s₂)) ∧
    A.task (runAnchors A w s₁) j ≠ A.task (runAnchors A w s₂) j ∧
    ∀ cert : S → Prop,
      Closed (fun x y => surfaceObs (A.task x) = surfaceObs (A.task y)) cert →
      ∀ P : S → Prop, P (runAnchors A w s₁) → ¬ P (runAnchors A w s₂) →
      ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u)) := by
  have hSurf : surfaceObs (A.task (runAnchors A w s₁)) = surfaceObs (A.task (runAnchors A w s₂)) := by
    apply hDropJ
    intro i hi
    rcases hOtherSync i hi with ⟨v, hv⟩
    exact anchorMentionForcesAxisAgreement A A i w v hv s₁ s₂
  have hJ1 := runAnchorsPreservesUnmentioned A j w s₁ hOmit
  have hJ2 := runAnchorsPreservesUnmentioned A j w s₂ hOmit
  have hSplitJ : A.task (runAnchors A w s₁) j ≠ A.task (runAnchors A w s₂) j := by
    intro hEq
    exact hDiffJ (hJ1.symm.trans (hEq.trans hJ2))
  refine ⟨hSurf, hSplitJ, fun cert hClosed P hYes hNo => ?_⟩
  exact (@agreeRefutesClosedCert S (fun x y => surfaceObs (A.task x) = surfaceObs (A.task y))
    P (runAnchors A w s₁) (runAnchors A w s₂) hSurf hYes hNo cert hClosed).2.2

/-- **Ungrounded Token-Permutation Symmetry Wall (`0` axioms):**
under pure internal `文 → 文` alignment (`emitA tok = decB tok`), twisting Agent B's token map
by Boolean negation (`Bool.not`) preserves internal token consistency 100% identically while
inverting external task action parity `(fun b => !b)` into conflict (`FiberSplit`). -/
theorem ungroundedPermutationSymmetryWall :
    let encA : Bool → Bool := fun x => x
    let decB : Bool → Bool := fun tok => tok
    let encB_twisted : Bool → Bool := fun x => !x
    let decB_twisted : Bool → Bool := fun tok => !tok
    (∀ x, decB (encA x) = x ∧ decB_twisted (encB_twisted x) = x) ∧
    (∀ tok, encA tok = tok → decB tok = decB_twisted (!tok)) ∧
    (∀ tok, !decB_twisted tok = decB tok) ∧
    (∀ jointSafe : Bool → Bool → Prop,
      (∀ x y, jointSafe x y ↔ x = y) →
      jointSafe (encA true) (decB (encA true)) ∧
      ¬ jointSafe (encA true) (decB_twisted (encA true))) := by
  intro encA decB encB_twisted decB_twisted
  refine ⟨fun x => by cases x <;> exact ⟨rfl, rfl⟩, fun tok _ => by cases tok <;> rfl,
    fun tok => by cases tok <;> rfl, fun jointSafe hSafe => ?_⟩
  refine ⟨(hSafe true true).mpr rfl, fun hBad => ?_⟩
  have hEq : (true : Bool) = false := (hSafe true false).mp hBad
  exact Bool.noConfusion hEq

/-- **External Joint-Outcome Clash Breaks Permutation Symmetry (`0` axioms):**
if the external joint outcome agrees with the decoder on both `true` and `false`, then
`∀ x : Bool, decB x = x` (without assuming bijectivity). -/
theorem externalJointClashBreaksPermutationSymmetry (decB : Bool → Bool)
    (hJointTrue : (true == decB true) = true)
    (hJointFalse : (false == decB false) = true) :
    ∀ x : Bool, decB x = x := by
  intro x
  cases x
  · cases h : decB false
    · rfl
    · rw [h] at hJointFalse
      exact Bool.noConfusion hJointFalse
  · cases h : decB true
    · rw [h] at hJointTrue
      exact Bool.noConfusion hJointTrue
    · rfl

end Dao.Core.Communication.OperatorGenesis
