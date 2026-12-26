import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Continuation
import Dao.Core.Structure.EncounterSediment

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Open Compositional Distinction Genesis Accounting

Connects non-associative open encounter composition (`Dao.Core.Structure.EncounterSediment`)
with support-preserving multiplicative population selection in a single constructive accounting
framework without fixed-dimensional concept menus or hardcoded splitting rules.

**Main theorem.** `openCompositionOriginDichotomy`: on any staged encounter algebra
`(U, meet, obs, G₀)`,
1. if `BehavioralAssoc meet obs G₀` holds, then NO stage `n` ever separates any `StageSame 0`
   pair and NO finite sequence of support-preserving selection steps over any stage support can
   originate a separating partner;
2. conversely, if a non-associative encounter generates a new partner `u* ∈ Gen meet G₀ (n + 1)`
   breaking a `StageSame n`-equivalent pair `(s₁, s₂)`, then every support-preserving selection
   sequence on stage `n` stays blind (`FiberSplit` + no decoder), whereas once blind pairwise
   composition deposits `u*` into stage `n + 1` with strictly higher exogenous survival
   `surv base < surv u*`, rule-free multiplicative selection amplifies `u*` over `base` from
   every positive initial count.

**Main theorem.** `dumbBlindCollisionMatchesAnyProposer`: under identical non-associative algebra,
exogenous survival rates `surv`, and **infinite-capacity exhaustive pairwise collision**
(`BlindCollisionDeposit`, zero population cap and zero sampling budget), a completely blind
pairwise collision operator followed by passive multiplicative selection achieves the exact same
support entry and eventual single-pair amplification over `base` as any active proposer—showing
that in the unnormalized infinite-capacity support-entry regime, active-proposer attributions carry
no extra advantage over blind collision (whereas finite-budget / finite-capacity dilution across
`O(|Gen n|²)` combinations is the genuine separator and lies outside this unnormalized `Nat`
model).

**Main theorem.** `openCompositionalGenesisConcreteWitness`: instantiates **both** halves of
`openCompositionOriginDichotomy` on concrete constructible witnesses—associative closure
(`mag4ConstMeet` on `Mag4`, where no stage `n` ever separates `.lhs` from `.rhs`) and
non-associative escape plus blind-collision amplification (`mag4Meet` on `Mag4`).

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources (exogenous inputs, never derived from nothing):** non-associative encounter algebra
  `meet`, initial seed set `G₀`, readout `obs`, exogenous differential survival `surv` (not
  dynamically derived from separating `(s₁, s₂)`), and infinite-capacity exhaustive pairwise
  deposition (`BlindCollisionDeposit`).
- **Transformation:** open pairwise syntactic composition `Gen n → Gen (n + 1)` expands the
  variation support beyond fixed-dimensional parameter spaces, and passive multiplicative
  selection amplifies separating variants that have higher `surv`.
- **Costs, walls, and provenance:**
  - Selection/amplification definitions (`SupportPreserving`, `selRun`, `mulSelectStep`,
    `powAddMulLeSuccPow`) mirror `Dao.Alignment.Theory.EndogenousSplittingBoundary` (duplicated
    here in Rank 2 because `formal/layers.toml` forbids Rank 2 from importing Rank 3).
  - Companion foundational walls already proved in `Dao.Core.Structure.EncounterSediment` apply
    directly without re-splicing: unbounded stage refinement (`nonAssocInfiniteTowerWitness`),
    total-reset external anchoring (`totalResetEliminatesAllInternalDistinctions`,
    `totalResetRecoveryIffExternalAnchor`), and symmetric-exterior parasite indistinguishability
    (`externalParasiteIsomorphismWall`, `scaleClosureRegressWall`).
  - Does NOT model finite-budget / carrying-capacity search dilution across `O(|Gen n|²)`
    combinations, and does NOT close the empirical external-world open question of unprompted
    concept genesis.
-/

namespace Dao.Learning.Discrete.OpenCompositionalGenesis

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Continuation
open Dao.Core.Structure.EncounterSediment

universe u v

/-! ## 1. Pure Support-Preserving Selection and Multiplicative Amplification -/

/-- A population selection step is support-preserving iff it never turns count `0` into a
positive count. -/
def SupportPreserving {U : Type u} (sel : (U → Nat) → (U → Nat)) : Prop :=
  ∀ (pop : U → Nat) (u : U), pop u = 0 → sel pop u = 0

/-- Running a finite list of selection steps on a population count function. -/
def selRun {U : Type u} : List ((U → Nat) → (U → Nat)) → (U → Nat) → (U → Nat)
  | [], pop => pop
  | sel :: rest, pop => selRun rest (sel pop)

/-- Rule-free multiplicative survival step: every variant's count scales by `surv u`. -/
def mulSelectStep {U : Type u} (surv : U → Nat) (pop : U → Nat) (u : U) : Nat :=
  pop u * surv u

/-- Iterated multiplicative selection for `t` generations. -/
def mulRun {U : Type u} (surv : U → Nat) (pop : U → Nat) : Nat → U → Nat
  | 0, u => pop u
  | t + 1, u => mulRun surv pop t u * surv u

theorem mulSelectStepSupportPreserving {U : Type u} (surv : U → Nat) :
    SupportPreserving (mulSelectStep surv) := by
  intro pop u h0
  unfold mulSelectStep
  rw [h0, Nat.zero_mul]

theorem selRunPreservesZeroOutsideSupport {U : Type u} (Supp : U → Prop)
    (sels : List ((U → Nat) → (U → Nat)))
    (hPres : ∀ sel, sel ∈ sels → SupportPreserving sel)
    (pop₀ : U → Nat) (hInit : ∀ u, ¬ Supp u → pop₀ u = 0) :
    ∀ u, ¬ Supp u → selRun sels pop₀ u = 0 := by
  induction sels generalizing pop₀ with
  | nil => exact hInit
  | cons sel rest ih =>
    have hHead := hPres sel (List.Mem.head rest)
    exact ih (fun s hs => hPres s (List.Mem.tail sel hs)) (sel pop₀)
      (fun u hu => hHead pop₀ u (hInit u hu))

private theorem natPowPos {a : Nat} (ha : 0 < a) : ∀ t : Nat, 0 < a ^ t
  | 0 => Nat.succ_pos 0
  | t + 1 => Nat.mul_pos (natPowPos ha t) ha

private theorem natPowMono {a b : Nat} (h : a ≤ b) : ∀ t : Nat, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (natPowMono h t) h

private theorem natZeroPowSucc (t : Nat) : (0 : Nat) ^ (t + 1) = 0 :=
  Nat.mul_zero (0 ^ t)

/-- Constructive Bernoulli-style bound: `u ^ t * (u + t) ≤ (u + 1) ^ t * u` (zero axioms). -/
private theorem powAddMulLeSuccPow (u : Nat) :
    ∀ t : Nat, u ^ t * (u + t) ≤ (u + 1) ^ t * u
  | 0 => by
    change 1 * (u + 0) ≤ 1 * u
    rw [Nat.add_zero]
    exact Nat.le_refl (1 * u)
  | t + 1 => by
    have ih : u ^ t * (u + t) ≤ (u + 1) ^ t * u := powAddMulLeSuccPow u t
    have hStep : u ^ t * (u + t) * (u + 1) ≤ (u + 1) ^ t * u * (u + 1) :=
      Nat.mul_le_mul_right (u + 1) ih
    have hRhs : (u + 1) ^ t * u * (u + 1) = (u + 1) ^ (t + 1) * u := by
      change (u + 1) ^ t * u * (u + 1) = (u + 1) ^ t * (u + 1) * u
      exact mulRightComm ((u + 1) ^ t) u (u + 1)
    have hInner : u * (u + (t + 1)) ≤ (u + t) * (u + 1) := by
      calc u * (u + (t + 1))
          = u * (u + t) + u := by
              rw [show u + (t + 1) = (u + t) + 1 from (Nat.add_assoc u t 1).symm,
                  Nat.mul_add, Nat.mul_one]
        _ ≤ u * (u + t) + (u + t) := Nat.add_le_add_left (Nat.le_add_right u t) (u * (u + t))
        _ = (u + t) * u + (u + t) * 1 := by rw [Nat.mul_comm u (u + t), Nat.mul_one]
        _ = (u + t) * (u + 1) := (Nat.mul_add (u + t) u 1).symm
    have hLhs : u ^ (t + 1) * (u + (t + 1)) ≤ u ^ t * (u + t) * (u + 1) := by
      calc u ^ (t + 1) * (u + (t + 1))
          = u ^ t * u * (u + (t + 1)) := rfl
        _ = u ^ t * (u * (u + (t + 1))) := mulAssocNat (u ^ t) u (u + (t + 1))
        _ ≤ u ^ t * ((u + t) * (u + 1)) := Nat.mul_le_mul_left (u ^ t) hInner
        _ = u ^ t * (u + t) * (u + 1) := (mulAssocNat (u ^ t) (u + t) (u + 1)).symm
    exact Nat.le_trans hLhs (hRhs ▸ hStep)

private theorem mulRunClosedForm {U : Type u} (surv : U → Nat) (pop : U → Nat) (u : U) :
    ∀ t, mulRun surv pop t u = pop u * surv u ^ t
  | 0 => (Nat.mul_one (pop u)).symm
  | t + 1 => by
    unfold mulRun
    rw [mulRunClosedForm surv pop u t]
    exact mulAssocNat (pop u) (surv u ^ t) (surv u)

/-- Pure constructive `Nat` exponential-ratio domination (zero axioms). -/
private theorem natExpRatioDominates {a b p q : Nat} (hLt : a < b) (hp : 0 < p) :
    ∃ T : Nat, ∀ t, T ≤ t → q * a ^ t < p * b ^ t := by
  cases ha : a with
  | zero =>
    have hbPos : 0 < b := ha ▸ hLt
    refine ⟨1, fun t ht => ?_⟩
    cases t with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
    | succ t' =>
      rw [natZeroPowSucc t', Nat.mul_zero]
      exact Nat.mul_pos hp (natPowPos hbPos (t' + 1))
  | succ a' =>
    let u := a' + 1
    have huPos : 0 < u := Nat.succ_pos a'
    have hSuccLe : u + 1 ≤ b := by
      show a' + 1 + 1 ≤ b
      rw [← ha]
      exact hLt
    refine ⟨q * u + 1, fun t ht => ?_⟩
    have hStrict : q * u < u + t :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (q * u)) ht) (Nat.le_add_left t u)
    have hStep1 : q * u ^ t * u < u ^ t * (u + t) := by
      have hL : q * u ^ t * u = u ^ t * (q * u) := by
        rw [mulRightComm q (u ^ t) u, Nat.mul_comm (q * u) (u ^ t)]
      rw [hL]
      exact Nat.mul_lt_mul_of_pos_left hStrict (natPowPos huPos t)
    have hStep2 : u ^ t * (u + t) ≤ (u + 1) ^ t * u := powAddMulLeSuccPow u t
    have hStep3 : (u + 1) ^ t * u ≤ b ^ t * u :=
      Nat.mul_le_mul_right u (natPowMono hSuccLe t)
    have hStep4 : b ^ t * u ≤ p * b ^ t * u := by
      have h1 : 1 * b ^ t ≤ p * b ^ t := Nat.mul_le_mul_right (b ^ t) hp
      rw [Nat.one_mul] at h1
      exact Nat.mul_le_mul_right u h1
    have hMulLt : q * u ^ t * u < p * b ^ t * u :=
      Nat.lt_of_lt_of_le hStep1 (Nat.le_trans hStep2 (Nat.le_trans hStep3 hStep4))
    exact ltOfMulLtMulRight hMulLt

/-- Variant `u` eventually amplifies past `base` under rule-free multiplicative selection. -/
def AmplifiesOver {U : Type u} (pop surv : U → Nat) (u base : U) : Prop :=
  ∃ T : Nat, ∀ t, T ≤ t → mulRun surv pop t base < mulRun surv pop t u

/-- Sufficient condition for rule-free multiplicative amplification: whenever `0 < pop u` and
`surv base < surv u`, variant `u` eventually strictly outnumbers `base` from every initial
population count `pop base`. -/
theorem multiplicativeAmplifiesOfPositiveSupport {U : Type u} (pop surv : U → Nat)
    {u base : U} (hPos : 0 < pop u) (hSurv : surv base < surv u) :
    AmplifiesOver pop surv u base := by
  obtain ⟨T, hT⟩ := natExpRatioDominates (p := pop u) (q := pop base) hSurv hPos
  exact ⟨T, fun t ht => by
    rw [mulRunClosedForm, mulRunClosedForm]
    exact hT t ht⟩

/-- Converse when `0 < pop base`: if `surv u ≤ surv base` and `pop u ≤ pop base`, then `u` never
amplifies past `base`. -/
theorem noAmplificationWithoutSurvivalEdge {U : Type u} (pop surv : U → Nat)
    {u base : U} (hPopLe : pop u ≤ pop base) (hSurvLe : surv u ≤ surv base) :
    ¬ AmplifiesOver pop surv u base := by
  rintro ⟨T, hT⟩
  have hLt := hT T (Nat.le_refl T)
  rw [mulRunClosedForm, mulRunClosedForm] at hLt
  have hLe : pop u * surv u ^ T ≤ pop base * surv base ^ T :=
    Nat.mul_le_mul hPopLe (natPowMono hSurvLe T)
  exact Nat.not_lt_of_ge hLe hLt

/-! ## 2. Blind Pairwise Collision Operator and Open Compositional Dichotomy -/

/-- Partner readout `readoutBy meet obs u s := obs (meet s u)`: evaluates how state `s` responds
to encountering partner `u`. -/
def partnerReadout {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O)
    (u s : U) : O :=
  obs (meet s u)

/-- **Dumb Baseline — Blind Pairwise Collision Deposit:**
models a completely unintelligent one-step compositional collision that adds `1` unit of count to
every newly formed pair `meet a b` whose components `a, b` are active in `pop` (here represented
abstractly by any operator `composeOp` that keeps support inside `Gen meet G₀ (n + 1)` and puts
positive count on `meet a b` whenever `0 < pop a ∧ 0 < pop b`). -/
def BlindCollisionDeposit {U : Type u} (meet : U → U → U) (G₀ : U → Prop) (n : Nat)
    (composeOp : (U → Nat) → (U → Nat)) : Prop :=
  (∀ pop : U → Nat, (∀ u, ¬ Gen meet G₀ n u → pop u = 0) →
    (∀ u, ¬ Gen meet G₀ (n + 1) u → composeOp pop u = 0)) ∧
  (∀ (pop : U → Nat) (a b : U), Gen meet G₀ n a → Gen meet G₀ n b →
    0 < pop a → 0 < pop b → 0 < composeOp pop (meet a b))

/-- **No Origin Outside Stage Support (`noOriginOutsideStageSupport`):**
if every partner in `Gen meet G₀ n` agrees on `(s₁, s₂)` under `partnerReadout meet obs`, then
after ANY finite sequence of support-preserving selection steps starting from a population
supported in `Gen meet G₀ n`, every surviving partner still collapses `(s₁, s₂)`, exhibits
`FiberSplit` on any predicate `Novel` separating `s₁` from `s₂`, and admits no decoder `O → Prop`. -/
theorem noOriginOutsideStageSupport {U : Type u} {O : Type v} [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) (n : Nat)
    (Novel : U → Prop) {s₁ s₂ : U} (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hStageSame : StageSame meet obs G₀ n s₁ s₂)
    (sels : List ((U → Nat) → (U → Nat)))
    (hPres : ∀ sel, sel ∈ sels → SupportPreserving sel)
    (pop₀ : U → Nat) (hInit : ∀ u, ¬ Gen meet G₀ n u → pop₀ u = 0) :
    (∀ u, ¬ Gen meet G₀ n u → selRun sels pop₀ u = 0) ∧
    (∀ u, 0 < selRun sels pop₀ u →
      partnerReadout meet obs u s₁ = partnerReadout meet obs u s₂ ∧
      FiberSplit (partnerReadout meet obs u) Novel ∧
      ¬ ∃ d : O → Prop, ∀ s, Novel s ↔ d (partnerReadout meet obs u s)) := by
  have hZero := selRunPreservesZeroOutsideSupport (Gen meet G₀ n) sels hPres pop₀ hInit
  refine ⟨hZero, fun u hPos => ?_⟩
  have hEq : partnerReadout meet obs u s₁ = partnerReadout meet obs u s₂ :=
    match decEq (partnerReadout meet obs u s₁) (partnerReadout meet obs u s₂) with
    | .isTrue h => h
    | .isFalse hNe =>
      have hNotIn : ¬ Gen meet G₀ n u := fun hIn => by
        have hStep := sameStep hStageSame (.inl ⟨u, hIn⟩)
        have hNow := (sameNow hStep (obs (meet s₁ u))).mp rfl
        exact hNe hNow.symm
      False.elim (Nat.lt_irrefl 0 (hZero u hNotIn ▸ hPos))
  have hSplit : FiberSplit (partnerReadout meet obs u) Novel := ⟨s₁, s₂, hEq, hN₁, hN₂⟩
  exact ⟨hEq, hSplit, fiberSplitRefutesReadsOff hSplit⟩

/-- **Open Compositional Distinction Genesis Dichotomy (`openCompositionOriginDichotomy`):**
1. **Associative Closure Wall:** under `BehavioralAssoc meet obs G₀`, if `(s₁, s₂)` are
   indistinguishable at stage `0`, then for EVERY stage `n` and EVERY support-preserving
   selection run on `Gen meet G₀ n`, every surviving partner remains blind (`FiberSplit` +
   no decoder)—open syntax cannot escape stage `0`.
2. **Non-Associative Escape → Blind Collision Entry → Rule-Free Amplification:** if `a, b` are
   active at stage `n` (`0 < pop₀ a`, `0 < pop₀ b`) while `StageSame n s₁ s₂` holds, and their
   non-associative composition `u* = meet a b` separates `(s₁, s₂)` (`obs (meet s₁ u*) ≠ obs (meet s₂ u*)`),
   then:
   - on stage `n` alone, no support-preserving selection sequence can produce `u*` or separate `(s₁, s₂)`;
   - after one blind pairwise collision step `composeOp` enters `u*` into stage `n + 1`, whenever
     exogenous survival favors `u*` over `base` (`surv base < surv u*`), rule-free multiplicative
     selection amplifies `u*` past `base` from any positive count. -/
theorem openCompositionOriginDichotomy {U : Type u} {O : Type v} [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) :
    (BehavioralAssoc meet obs G₀ →
      ∀ (n : Nat) (Novel : U → Prop) (s₁ s₂ : U),
        Novel s₁ → ¬ Novel s₂ → StageSame meet obs G₀ 0 s₁ s₂ →
        ∀ (sels : List ((U → Nat) → (U → Nat))),
          (∀ sel, sel ∈ sels → SupportPreserving sel) →
          ∀ (pop₀ : U → Nat), (∀ u, ¬ Gen meet G₀ n u → pop₀ u = 0) →
            ∀ u, 0 < selRun sels pop₀ u →
              FiberSplit (partnerReadout meet obs u) Novel ∧
              ¬ ∃ d : O → Prop, ∀ s, Novel s ↔ d (partnerReadout meet obs u s)) ∧
    (∀ (n : Nat) (Novel : U → Prop) (s₁ s₂ a b base : U),
      Novel s₁ → ¬ Novel s₂ → StageSame meet obs G₀ n s₁ s₂ →
      Gen meet G₀ n a → Gen meet G₀ n b →
      partnerReadout meet obs (meet a b) s₁ ≠ partnerReadout meet obs (meet a b) s₂ →
      ∀ (pop₀ : U → Nat), (∀ u, ¬ Gen meet G₀ n u → pop₀ u = 0) →
        0 < pop₀ a → 0 < pop₀ b →
        ∀ (composeOp : (U → Nat) → (U → Nat)),
          BlindCollisionDeposit meet G₀ n composeOp →
          ∀ (surv : U → Nat), surv base < surv (meet a b) →
            (∀ (sels : List ((U → Nat) → (U → Nat))),
              (∀ sel, sel ∈ sels → SupportPreserving sel) →
              selRun sels pop₀ (meet a b) = 0 ∧
              ∀ u, 0 < selRun sels pop₀ u → FiberSplit (partnerReadout meet obs u) Novel) ∧
            (Gen meet G₀ (n + 1) (meet a b) ∧
              0 < composeOp pop₀ (meet a b) ∧
              AmplifiesOver (composeOp pop₀) surv (meet a b) base)) := by
  refine ⟨?_, ?_⟩
  · intro hBA n Novel s₁ s₂ hN₁ hN₂ hS0 sels hPres pop₀ hInit u hPos
    have hSn : StageSame meet obs G₀ n s₁ s₂ :=
      (behavioralAssocCollapsesStages meet obs G₀ hBA n s₁ s₂).mpr hS0
    have hRes := (noOriginOutsideStageSupport meet obs G₀ n Novel hN₁ hN₂ hSn sels hPres pop₀ hInit).2 u hPos
    exact ⟨hRes.2.1, hRes.2.2⟩
  · intro n Novel s₁ s₂ a b base hN₁ hN₂ hSn ha hb hSep pop₀ hInit hPa hPb composeOp hBlind surv hSurv
    have hNotIn : ¬ Gen meet G₀ n (meet a b) := fun hIn => by
      have hStep := sameStep hSn (.inl ⟨meet a b, hIn⟩)
      have hNow := (sameNow hStep (obs (meet s₁ (meet a b)))).mp rfl
      exact hSep hNow.symm
    refine ⟨fun sels hPres => ?_, ?_⟩
    · have hNo := noOriginOutsideStageSupport meet obs G₀ n Novel hN₁ hN₂ hSn sels hPres pop₀ hInit
      exact ⟨hNo.1 (meet a b) hNotIn, fun u hPos => (hNo.2 u hPos).2.1⟩
    · have hInNext : Gen meet G₀ (n + 1) (meet a b) := Or.inr ⟨a, b, ha, hb, rfl⟩
      have hPosNext : 0 < composeOp pop₀ (meet a b) := hBlind.2 pop₀ a b ha hb hPa hPb
      exact ⟨hInNext, hPosNext, multiplicativeAmplifiesOfPositiveSupport (composeOp pop₀) surv hPosNext hSurv⟩

/-- **Dumb Baseline Equivalence in Infinite-Capacity Exhaustive Support Regime
(`dumbBlindCollisionMatchesAnyProposer`):**
under infinite-capacity exhaustive pairwise deposition (`BlindCollisionDeposit`, where every
active pair receives positive count with no population cap or sampling budget) and identical
exogenous survival advantage `surv base < surv (meet a b)`, a blind collision operator with zero
splitting heuristic matches any arbitrary proposer `proposerOp` in achieving single-pair
eventual amplification over `base`. Finite-budget search dilution across `O(|Gen n|²)` pairs is
explicitly outside this unnormalized `Nat` model. -/
theorem dumbBlindCollisionMatchesAnyProposer {U : Type u}
    (meet : U → U → U) (G₀ : U → Prop) (n : Nat)
    (pop₀ : U → Nat) {a b base : U} (ha : Gen meet G₀ n a) (hb : Gen meet G₀ n b)
    (hPa : 0 < pop₀ a) (hPb : 0 < pop₀ b)
    (blindOp proposerOp : (U → Nat) → (U → Nat))
    (hBlind : BlindCollisionDeposit meet G₀ n blindOp)
    (hProp : 0 < proposerOp pop₀ (meet a b))
    (surv : U → Nat) (hSurv : surv base < surv (meet a b)) :
    AmplifiesOver (blindOp pop₀) surv (meet a b) base ∧
    AmplifiesOver (proposerOp pop₀) surv (meet a b) base :=
  ⟨multiplicativeAmplifiesOfPositiveSupport (blindOp pop₀) surv (hBlind.2 pop₀ a b ha hb hPa hPb) hSurv,
   multiplicativeAmplifiesOfPositiveSupport (proposerOp pop₀) surv hProp hSurv⟩

/-! ## 3. Concrete Non-Vacuous Witness for Both Halves of the Dichotomy -/

/-- Four-element carrier `Mag4` instantiating both associative closure (`mag4ConstMeet`) and
non-associative escape (`mag4Meet`). -/
inductive Mag4 where
  | seed
  | lhs
  | rhs
  | hit
  deriving DecidableEq

/-- Constant associative encounter on `Mag4` (`mag4ConstMeet _ _ = .seed`): satisfies
`BehavioralAssoc`, trapping every stage `n` at stage `0`. -/
def mag4ConstMeet : Mag4 → Mag4 → Mag4
  | _, _ => .seed

/-- Non-associative encounter on `Mag4`:
- `mag4Meet .lhs .seed = .seed = mag4Meet .rhs .seed` and
  `mag4Meet .seed .lhs = .seed = mag4Meet .seed .rhs` (stage-0 partner `.seed` collapses
  `.lhs` and `.rhs` on both sides);
- `mag4Meet .seed .seed = .lhs` (stage-1 partner `.lhs` enters `Gen 1`);
- `mag4Meet .lhs .lhs = .hit` (`obs = true`) while `mag4Meet .rhs .lhs = .seed` (`obs = false`). -/
def mag4Meet : Mag4 → Mag4 → Mag4
  | .seed, .seed => .lhs
  | .lhs,  .lhs  => .hit
  | _,     _     => .seed

def mag4Obs : Mag4 → Bool
  | .hit => true
  | _    => false

def mag4Seed (x : Mag4) : Prop := x = .seed

private theorem mag4ConstBehavioralAssoc :
    BehavioralAssoc mag4ConstMeet mag4Obs mag4Seed :=
  fun _ _ _ =>
    sameOfClosed Eq (fun _ _ h _ => h ▸ Iff.rfl) (fun _ _ h _ => h ▸ rfl) _ _ rfl

private theorem mag4ConstStage0Same :
    StageSame mag4ConstMeet mag4Obs mag4Seed 0 .lhs .rhs := by
  refine sameOfClosed (fun (x y : Mag4) => x = y ∨ (x = .lhs ∧ y = .rhs) ∨ (x = .rhs ∧ y = .lhs)) ?_ ?_
    Mag4.lhs Mag4.rhs (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
  · intro x y h act
    rcases act with ⟨u, _⟩ | ⟨u, _⟩
    · exact Or.inl rfl
    · exact Or.inl rfl

private theorem mag4Stage0Same :
    StageSame mag4Meet mag4Obs mag4Seed 0 .lhs .rhs := by
  refine sameOfClosed (fun (x y : Mag4) => x = y ∨ (x = .lhs ∧ y = .rhs) ∨ (x = .rhs ∧ y = .lhs)) ?_ ?_
    Mag4.lhs Mag4.rhs (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
  · intro x y h act
    rcases act with ⟨u, hu⟩ | ⟨u, hu⟩
    · cases hu
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    · cases hu
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl

/-- Concrete blind collision step on `Mag4`: if `.seed` has positive count, deposits `1` unit on
`mag4Meet .seed .seed = .lhs`. -/
def mag4BlindCollision (pop : Mag4 → Nat) : Mag4 → Nat
  | .seed => pop .seed
  | .lhs  => match pop .seed with | 0 => pop .lhs | _ + 1 => pop .lhs + 1
  | .rhs  => pop .rhs
  | .hit  => pop .hit

/-- Concrete non-vacuous witness instantiating BOTH halves of `openCompositionOriginDichotomy`:
1. **Associative closure half (`mag4ConstMeet`):** `BehavioralAssoc` holds, so for EVERY stage `n`
   and EVERY support-preserving selection run on `Gen n`, every surviving partner stays blind to
   `Novel` (exhibits `FiberSplit` and admits no decoder `Bool → Prop`).
2. **Non-associative escape + blind-collision amplification half (`mag4Meet`):** stage `0` is
   blind under all support-preserving selection runs, while stage-`1` blind collision deposits
   `.lhs`, breaks `(.lhs, .rhs)`, and amplifies `.lhs` over `.seed` under `surv .seed < surv .lhs`. -/
theorem openCompositionalGenesisConcreteWitness :
    let pop₀ : Mag4 → Nat := fun x => match x with | .seed => 10 | _ => 0
    let surv : Mag4 → Nat := fun x => match x with | .lhs => 2 | _ => 1
    let Novel : Mag4 → Prop := fun x => x = .lhs
    (BehavioralAssoc mag4ConstMeet mag4Obs mag4Seed ∧
      ∀ (n : Nat) (sels : List ((Mag4 → Nat) → (Mag4 → Nat))),
        (∀ sel, sel ∈ sels → SupportPreserving sel) →
        ∀ (popN : Mag4 → Nat), (∀ u, ¬ Gen mag4ConstMeet mag4Seed n u → popN u = 0) →
          ∀ u, 0 < selRun sels popN u →
            FiberSplit (partnerReadout mag4ConstMeet mag4Obs u) Novel ∧
            ¬ ∃ d : Bool → Prop, ∀ s, Novel s ↔ d (partnerReadout mag4ConstMeet mag4Obs u s)) ∧
    (StageSame mag4Meet mag4Obs mag4Seed 0 .lhs .rhs ∧
      (∀ (sels : List ((Mag4 → Nat) → (Mag4 → Nat))),
        (∀ sel, sel ∈ sels → SupportPreserving sel) →
        selRun sels pop₀ .lhs = 0 ∧
        ∀ u, 0 < selRun sels pop₀ u → FiberSplit (partnerReadout mag4Meet mag4Obs u) Novel) ∧
      (partnerReadout mag4Meet mag4Obs .lhs .lhs ≠ partnerReadout mag4Meet mag4Obs .lhs .rhs ∧
        Gen mag4Meet mag4Seed 1 .lhs ∧
        AmplifiesOver (mag4BlindCollision pop₀) surv .lhs .seed)) := by
  intro pop₀ surv Novel
  have hAssocHalf := (openCompositionOriginDichotomy mag4ConstMeet mag4Obs mag4Seed).1
    mag4ConstBehavioralAssoc
  have hInit : ∀ u, ¬ Gen mag4Meet mag4Seed 0 u → pop₀ u = 0 := by
    intro u hu
    cases u with
    | seed => exact False.elim (hu rfl)
    | lhs => rfl
    | rhs => rfl
    | hit => rfl
  have hBlind : BlindCollisionDeposit mag4Meet mag4Seed 0 mag4BlindCollision := by
    refine ⟨?_, ?_⟩
    · intro pop hP u hNot1
      cases u with
      | seed => exact False.elim (hNot1 (Or.inl rfl))
      | lhs => exact False.elim (hNot1 (Or.inr ⟨.seed, .seed, rfl, rfl, rfl⟩))
      | rhs => exact hP .rhs (fun h => Mag4.noConfusion h)
      | hit => exact hP .hit (fun h => Mag4.noConfusion h)
    · intro pop a b ha hb hPa _
      cases ha; cases hb
      show 0 < mag4BlindCollision pop .lhs
      unfold mag4BlindCollision
      cases hS : pop .seed with
      | zero => exact False.elim (Nat.lt_irrefl 0 (hS ▸ hPa))
      | succ k => exact Nat.succ_pos (pop .lhs)
  have hSep : partnerReadout mag4Meet mag4Obs (mag4Meet .seed .seed) .lhs ≠
      partnerReadout mag4Meet mag4Obs (mag4Meet .seed .seed) .rhs :=
    Bool.noConfusion
  have hDich := (openCompositionOriginDichotomy mag4Meet mag4Obs mag4Seed).2
    0 Novel .lhs .rhs .seed .seed .seed rfl (fun h => Mag4.noConfusion h) mag4Stage0Same rfl rfl hSep
    pop₀ hInit (Nat.succ_pos 9) (Nat.succ_pos 9) mag4BlindCollision hBlind surv (Nat.lt_succ_self 1)
  exact ⟨⟨mag4ConstBehavioralAssoc, fun n sels hPres popN hInitN u hPos =>
      hAssocHalf n Novel .lhs .rhs rfl (fun h => Mag4.noConfusion h) mag4ConstStage0Same
        sels hPres popN hInitN u hPos⟩,
    ⟨mag4Stage0Same, hDich.1, ⟨hSep, hDich.2.1, hDich.2.2.2⟩⟩⟩

end Dao.Learning.Discrete.OpenCompositionalGenesis
