import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Boundaries
import Dao.Learning.Discrete.OpenCompositionalGenesis
import Dao.Learning.Discrete.FiniteBudgetGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Finite-Capacity Dilution and Multi-Bit Conflict-Buffer Scaling

Contrasts the infinite-capacity pairwise collision regime of
`Dao.Learning.Discrete.OpenCompositionalGenesis` with finite evaluation capacity across the
quadratic candidate pair pool `g * g`, generalizes the single-pair conflict-buffer ceiling of
`Dao.Learning.Discrete.FiniteBudgetGenesis` to an `L`-bit independent conflict buffer, checks a
dumb uniform baseline against a constant-factor biased proposer, and connects budget dynamics to
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`.

**Main theorem.** `finiteCapacitySurvivalThresholdIff`: exact pure `Nat` cross-multiplied
threshold equivalences relating finite budget `B`, per-pair cost `c`, active generator count `g`
(candidate pool `g * g`), target hit count `h`, and required survival ratio `(num, den)` without
floating-point arithmetic or truncating subtraction on the surplus inequality, plus the exact
uniform integer-quota equivalence using `Nat` division.

**Main theorem.** `finiteCapacityVsInfiniteBlindWitness`: on the concrete four-state encounter
algebra `Dao.Learning.Discrete.OpenCompositionalGenesis.Mag4`, unbounded
`Dao.Learning.Discrete.OpenCompositionalGenesis.BlindCollisionDeposit` deposits `.lhs` and
amplifies it unconditionally, whereas a finite capacity strictly smaller than the quadratic pair
pool zeroes out uniform per-pair allocation, blocks entry into support, and prevents amplification;
raising capacity to the pool size restores both.

**Main theorem.** `conflictBufferLogScalingIff`: pure `Nat` scaling equivalences relating the
number of distinct resolvable spurious conflict families `G` to binary buffer width `L` via `2 ^ L`,
alongside `multiBitBufferCeiling` (generalizing
`Dao.Learning.Discrete.FiniteBudgetGenesis.singleBitBufferCeiling` and recovering it at `L = 1`),
`multiBitBreaksTwoXCeiling` (showing every `L ≥ 2` admits parameters strictly breaking the `2×`
ceiling), and `correlatedBufferWorseThanSingleAndBlind` (showing correlated `L`-bit screening with
positive overhead is strictly worse than both single-bit and blind baselines).

**Main theorem.** `dumbUniformDilutionMatchesWeakBias`: under the same finite capacity pool, a
constant-factor biased proposer and dumb uniform allocation collapse together once `g` grows large
enough, and dumb uniform allocation clears the exact same threshold once capacity is large enough;
beating uniform allocation asymptotically requires either scaling capacity with `g * g` or adding
non-constant structural enrichment.

**Main theorem.** `finiteCapacityNormativeBoundary`: invokes
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` to show that policy-independent finite-capacity
dilution dynamics alone cannot entail normative priorities over buffer allocation, exploration
slack, or blind exploration.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources (exogenous inputs):** generator count `g`, finite capacity `K` (or budget `B` and unit
  cost `c`), target-pair count `h`, target survival ratio `(num, den)`, screening parameters
  `(M, r, c1, c2, tp, fp, D)`, buffer bit width `L`, conflict family count `G`, explicit
  independence assumption (`fp * 2 ^ L = baseFp` or `tp ≤ 2 ^ L * fp`), constant bias ratio
  `(bNum, bDen)`, and normative target `Ought`.
- **Transformation:** cross-multiplied `Nat` dilution accounting over the quadratic pool `g * g`,
  uniform integer quota division `K / (g * g)`, constructive binary pigeonhole capacity bound
  `G ≤ 2 ^ L`, generalized multi-bit triage ceiling, correlated-buffer penalty comparison, and
  parameter-independence non-entailment.
- **Costs and honest scope:**
  - `multiBitBufferCeiling` takes `tp ≤ 2 ^ L * fp` as an explicit exogenous assumption modeling
    independent binary conflict witnesses; it does not infer independence from data.
  - `conflictTagCapacityBound` proves `G ≤ 2 ^ L` for any injective assignment of distinct
    conflicts to `L`-bit Boolean tags; the asymptotic cost of collecting `L` independent bits is
    modeled explicitly via linear screening cost `L * c1` in
    `correlatedBufferWorseThanSingleAndBlind`.
  - `dumbUniformDilutionMatchesWeakBias` compares uniform allocation against any fixed constant
    bias factor `(bNum, bDen)`; it does not rule out super-constant structural enrichment such as
    multi-bit independent conflict filtering or verified external anchors.
  - `finiteCapacityNormativeBoundary` takes `ParamIndep` as a premise; it does not claim that
    every enriched capacity-constrained law must ignore policy parameters.
  - All results are constructive algebraic and finite-witness theorems over `Nat` and finite
    types, with no empirical frequency claims and no claim to close open-world concept genesis.
-/

namespace Dao.Learning.Discrete.FiniteCapacityDilution

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Boundaries
open Dao.Learning.Discrete.OpenCompositionalGenesis
open Dao.Learning.Discrete.FiniteBudgetGenesis

/-! ## 1. Finite-Capacity Dilution over Quadratic Space `M = g * g` -/

/-- Finite-capacity search parameters over `g` active stage-`n` generators.
The candidate pair pool has size `g * g`; `cap` is the available pair-evaluation capacity;
`hits` is the number of novel separating pairs inside that pool. -/
structure CapacityPool where
  g    : Nat
  cap  : Nat
  hits : Nat

/-- Size of the quadratic pairwise candidate pool `g * g`. -/
def CapacityPool.pairPool (p : CapacityPool) : Nat := p.g * p.g

/-- Cross-multiplied survival threshold: the uniform expected hit weight `cap * hits / (g * g)`
meets or exceeds `num / den`. -/
def MeetsSurvivalThreshold (p : CapacityPool) (num den : Nat) : Prop :=
  num * p.pairPool ≤ den * (p.cap * p.hits)

/-- Exact pure `Nat` cross-multiplied budget threshold: with total budget `B`, per-pair cost `c`,
generator count `g`, target-pair count `h`, and threshold ratio `num / den`, effective uniform
target allocation clears the threshold. -/
def MeetsBudgetThreshold (B c g h num den : Nat) : Prop :=
  num * c * (g * g) ≤ den * B * h

/-- Uniform integer per-pair quota `K / (g * g)` under finite capacity `K`. -/
def uniformPerPairQuota (K g : Nat) : Nat := K / (g * g)

private theorem natMulPos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Nat.mul_pos ha hb

private theorem natPowEqNatPow (k : Nat) : ∀ n : Nat, natPow k n = k ^ n
  | 0 => rfl
  | n + 1 => by
    change k * natPow k n = k ^ n * k
    rw [natPowEqNatPow k n, Nat.mul_comm k (k ^ n)]

private theorem pow2Pos (L : Nat) : 0 < 2 ^ L := by
  rw [← natPowEqNatPow 2 L]
  exact natPowPos (Nat.succ_pos 1) L

private theorem pow2GeFourOfGeTwo {L : Nat} (hL : 2 ≤ L) : 4 ≤ 2 ^ L := by
  obtain ⟨k, hk⟩ := leDest hL
  rw [hk, ← natPowEqNatPow 2 (2 + k)]
  have hMono : ∀ m : Nat, natPow 2 2 ≤ natPow 2 (2 + m) := by
    intro m
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have hStep : natPow 2 (2 + m) ≤ 2 * natPow 2 (2 + m) := by
        rw [Nat.two_mul]
        exact Nat.le_add_right _ _
      exact Nat.le_trans ih hStep
  exact hMono k

private theorem leMulOfLeDiv {q K d : Nat} (hd : 0 < d) (h : q ≤ K / d) : q * d ≤ K :=
  Nat.le_trans (Nat.mul_le_mul_right d h)
    (Nat.le_trans (Nat.le_add_right _ (K % d)) (Nat.le_of_eq (divModDecomp hd K).1.symm))

private theorem leDivOfMulLe {q K d : Nat} (hd : 0 < d) (h : q * d ≤ K) : q ≤ K / d := by
  have hdK := divModDecomp hd K
  cases Nat.lt_or_ge (K / d) q with
  | inr ge => exact ge
  | inl lt =>
    have hSucc : (K / d) + 1 ≤ q := lt
    have hMul : (K / d) * d + d ≤ q * d := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right d hSucc
    have hKlt : K < q * d := by
      calc K = (K / d) * d + K % d := hdK.1
        _ < (K / d) * d + d := Nat.add_lt_add_left hdK.2 _
        _ ≤ q * d := hMul
    exact False.elim (Nat.not_lt_of_ge h hKlt)

private theorem divLeIff {q K d : Nat} (hd : 0 < d) : q ≤ K / d ↔ q * d ≤ K :=
  ⟨leMulOfLeDiv hd, leDivOfMulLe hd⟩

private theorem leOfMulLeMulRight {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inr ge => ge
  | .inl lt => False.elim (Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right lt hc))

/-- Uniform integer per-pair quota vanishes whenever finite capacity `K` falls below the quadratic
candidate pool `g * g`. -/
theorem uniformAllocZeroOfCapLtPool {K g : Nat} (hLt : K < g * g) :
    uniformPerPairQuota K g = 0 ∧ (∀ w : Nat, w * (g * g) ≤ K → w = 0) := by
  have hgPos : 0 < g * g := Nat.lt_of_le_of_lt (Nat.zero_le K) hLt
  refine ⟨divEqZeroOfLt hgPos hLt, fun w hw => ?_⟩
  cases w with
  | zero => rfl
  | succ w' =>
    have hGe : g * g ≤ (w' + 1) * (g * g) := by
      rw [Nat.succ_mul]
      exact Nat.le_add_left (g * g) (w' * (g * g))
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hGe hw) hLt)

/-- **Exact Finite-Capacity Survival Threshold (`finiteCapacitySurvivalThresholdIff`):**
1. Cross-multiplied budget equivalence separating target allocation from the `g * g - h`
   non-target dilution pairs (zero floats, no truncating subtraction on the budget difference).
2. Exact uniform integer-quota equivalence for capacity `K` and generator count `g > 0`.
3. Special case `B = K * c` connects `MeetsBudgetThreshold` directly to `MeetsSurvivalThreshold`
   (for `0 < c`). -/
theorem finiteCapacitySurvivalThresholdIff {B K c g h q num den : Nat}
    (hg : 0 < g) (hc : 0 < c) (hhLeM : h ≤ g * g) :
    (MeetsBudgetThreshold B c g h num den ↔
      num * c * (g * g - h) + num * c * h ≤ den * B * h) ∧
    (q ≤ uniformPerPairQuota K g ↔ q * (g * g) ≤ K) ∧
    (MeetsBudgetThreshold (K * c) c g h num den ↔
      MeetsSurvivalThreshold ⟨g, K, h⟩ num den) := by
  have hPoolPos : 0 < g * g := natMulPos hg hg
  refine ⟨?_, divLeIff hPoolPos, ?_⟩
  · unfold MeetsBudgetThreshold
    have hSplit : g * g = (g * g - h) + h := (subAddCancel hhLeM).symm
    have hEq : num * c * (g * g) = num * c * (g * g - h) + num * c * h := by
      conv => lhs; rw [hSplit]
      exact Nat.mul_add (num * c) (g * g - h) h
    rw [hEq]
  · unfold MeetsBudgetThreshold MeetsSurvivalThreshold CapacityPool.pairPool
    have hL : num * c * (g * g) = (num * (g * g)) * c := by
      rw [mulRightComm num c (g * g)]
    have hR : den * (K * c) * h = (den * (K * h)) * c := by
      calc den * (K * c) * h
          = den * (K * c * h) := mulAssocNat den (K * c) h
        _ = den * (K * h * c) := by rw [mulRightComm K c h]
        _ = den * (K * h) * c := (mulAssocNat den (K * h) c).symm
    rw [hL, hR]
    exact ⟨leOfMulLeMulRight hc, Nat.mul_le_mul_right c⟩

/-- Quadratic dilution collapse is monotone in generator count `g`: once survival fails at `g₁`,
it fails for every `g₂ ≥ g₁` under the same finite capacity `K`, target count `h`, and threshold. -/
theorem quadraticDilutionMonotone {K h num den g₁ g₂ : Nat}
    (hFail : ¬ MeetsSurvivalThreshold ⟨g₁, K, h⟩ num den) (hLe : g₁ ≤ g₂) :
    ¬ MeetsSurvivalThreshold ⟨g₂, K, h⟩ num den := by
  intro hPass
  unfold MeetsSurvivalThreshold CapacityPool.pairPool at hPass hFail
  have hSq : g₁ * g₁ ≤ g₂ * g₂ := Nat.mul_le_mul hLe hLe
  exact hFail (Nat.le_trans (Nat.mul_le_mul_left num hSq) hPass)

/-- For every fixed finite capacity `K`, target count `h`, numerator `num > 0`, and denominator
`den`, there exists a generator count `g*` beyond which uniform survival strictly fails. -/
theorem finiteCapacityEventuallyDilutes (K h num den : Nat) (hNum : 0 < num) :
    ∃ gStar : Nat, ∀ g, gStar ≤ g →
      den * (K * h) < num * (g * g) ∧ ¬ MeetsSurvivalThreshold ⟨g, K, h⟩ num den := by
  let gStar := den * (K * h) + 1
  refine ⟨gStar, fun g hg => ?_⟩
  have hLt1 : den * (K * h) < g := Nat.lt_of_lt_of_le (Nat.lt_succ_self (den * (K * h))) hg
  have hGPos : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) hLt1
  have hGLeSq : g ≤ g * g := by
    have h1 : g * 1 ≤ g * g := Nat.mul_le_mul_left g hGPos
    rw [Nat.mul_one] at h1
    exact h1
  have hSqLeNum : g * g ≤ num * (g * g) := by
    have h1 : 1 * (g * g) ≤ num * (g * g) := Nat.mul_le_mul_right (g * g) hNum
    rw [Nat.one_mul] at h1
    exact h1
  have hStrict : den * (K * h) < num * (g * g) :=
    Nat.lt_of_lt_of_le hLt1 (Nat.le_trans hGLeSq hSqLeNum)
  exact ⟨hStrict, fun hLe => Nat.not_lt_of_ge hLe hStrict⟩

/-- Finite-capacity uniform pairwise collision step on `Mag4`: allocates integer quota
`uniformPerPairQuota K g` to the composed pair `.lhs = mag4Meet .seed .seed` across a pool of
size `g * g`. -/
def mag4FiniteCapCollision (K g : Nat) (pop : Mag4 → Nat) : Mag4 → Nat
  | .seed => pop .seed
  | .lhs  => match pop .seed with
             | 0 => pop .lhs
             | _ + 1 => pop .lhs + uniformPerPairQuota K g
  | .rhs  => pop .rhs
  | .hit  => pop .hit

/-- **Separation Witness vs. Infinite-Capacity `BlindCollisionDeposit`
(`finiteCapacityVsInfiniteBlindWitness`):**
on the exact same non-associative algebra `Mag4`, initial population `pop₀` (`pop₀ .seed = 10`,
others `0`), and exogenous survival rates `surv` (`surv .lhs = 2`, others `1`):
1. Unbounded `mag4BlindCollision` satisfies `BlindCollisionDeposit` and achieves
   `AmplifiesOver (mag4BlindCollision pop₀) surv .lhs .seed`.
2. Under finite capacity `K = 3 < 2 * 2 = 4` (with `g = 2`), `mag4FiniteCapCollision 3 2 pop₀`
   deposits `0` on `.lhs`, stays `0` under every list of support-preserving selection steps, and
   fails `AmplifiesOver`.
3. Raising capacity to `K = 4 ≥ 2 * 2` restores positive entry and `AmplifiesOver`.
4. Under a fractional `1/2` threshold (`num = 1, den = 2, h = 1`), `K = 3` clears `g = 2`
   (`1 * 4 ≤ 2 * 3`) yet strictly fails at `g = 3` (`2 * 3 < 1 * 9`). -/
theorem finiteCapacityVsInfiniteBlindWitness :
    let pop₀ : Mag4 → Nat := fun x => match x with | .seed => 10 | _ => 0
    let surv : Mag4 → Nat := fun x => match x with | .lhs => 2 | _ => 1
    (BlindCollisionDeposit mag4Meet mag4Seed 0 mag4BlindCollision ∧
      AmplifiesOver (mag4BlindCollision pop₀) surv .lhs .seed) ∧
    (mag4FiniteCapCollision 3 2 pop₀ .lhs = 0 ∧
      (∀ (sels : List ((Mag4 → Nat) → (Mag4 → Nat))),
        (∀ sel, sel ∈ sels → SupportPreserving sel) →
        selRun sels (mag4FiniteCapCollision 3 2 pop₀) .lhs = 0) ∧
      ¬ AmplifiesOver (mag4FiniteCapCollision 3 2 pop₀) surv .lhs .seed) ∧
    (0 < mag4FiniteCapCollision 4 2 pop₀ .lhs ∧
      AmplifiesOver (mag4FiniteCapCollision 4 2 pop₀) surv .lhs .seed) ∧
    (MeetsSurvivalThreshold ⟨2, 3, 1⟩ 1 2 ∧
      ¬ MeetsSurvivalThreshold ⟨3, 3, 1⟩ 1 2) := by
  intro pop₀ surv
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
      | succ _ => exact Nat.succ_pos (pop .lhs)
  have hInfAmp : AmplifiesOver (mag4BlindCollision pop₀) surv .lhs .seed :=
    multiplicativeAmplifiesOfPositiveSupport (mag4BlindCollision pop₀) surv
      (Nat.succ_pos 0) (Nat.lt_succ_self 1)
  have hQ3 : uniformPerPairQuota 3 2 = 0 :=
    (uniformAllocZeroOfCapLtPool (K := 3) (g := 2) (by decide)).1
  have hCap3Zero : mag4FiniteCapCollision 3 2 pop₀ .lhs = 0 := by
    change 0 + uniformPerPairQuota 3 2 = 0
    rw [hQ3]
  have hNoSel : ∀ (sels : List ((Mag4 → Nat) → (Mag4 → Nat))),
      (∀ sel, sel ∈ sels → SupportPreserving sel) →
      selRun sels (mag4FiniteCapCollision 3 2 pop₀) .lhs = 0 := by
    intro sels hPres
    exact selRunPreservesZeroOutsideSupport (fun u => u ≠ .lhs) sels hPres
      (mag4FiniteCapCollision 3 2 pop₀)
      (fun u hu => by
        cases u with
        | lhs => exact hCap3Zero
        | seed => exact False.elim (hu (fun h => Mag4.noConfusion h))
        | rhs => exact False.elim (hu (fun h => Mag4.noConfusion h))
        | hit => exact False.elim (hu (fun h => Mag4.noConfusion h)))
      .lhs (fun h => h rfl)
  have hNoAmpStrict : ¬ AmplifiesOver (mag4FiniteCapCollision 3 2 pop₀) surv .lhs .seed := by
    rintro ⟨T, hT⟩
    have hLt := hT T (Nat.le_refl T)
    have hZeroRun : ∀ t, mulRun surv (mag4FiniteCapCollision 3 2 pop₀) t .lhs = 0 := by
      intro t
      induction t with
      | zero => exact hCap3Zero
      | succ t ih => change mulRun surv (mag4FiniteCapCollision 3 2 pop₀) t .lhs * 2 = 0; rw [ih, Nat.zero_mul]
    rw [hZeroRun T] at hLt
    exact Nat.not_lt_zero _ hLt
  have hQ4 : uniformPerPairQuota 4 2 = 1 := by decide
  have hCap4Pos : 0 < mag4FiniteCapCollision 4 2 pop₀ .lhs := by
    change 0 < 0 + uniformPerPairQuota 4 2
    rw [hQ4]
    exact Nat.succ_pos 0
  have hCap4Amp : AmplifiesOver (mag4FiniteCapCollision 4 2 pop₀) surv .lhs .seed :=
    multiplicativeAmplifiesOfPositiveSupport (mag4FiniteCapCollision 4 2 pop₀) surv
      hCap4Pos (Nat.lt_succ_self 1)
  exact ⟨⟨hBlind, hInfAmp⟩,
         ⟨hCap3Zero, hNoSel, hNoAmpStrict⟩,
         ⟨hCap4Pos, hCap4Amp⟩,
         ⟨by show 1 * (2 * 2) ≤ 2 * (3 * 1); decide,
          by show ¬ (1 * (3 * 3) ≤ 2 * (3 * 1)); decide⟩⟩

/-! ## 2. Pure-`Nat` `L = Ω(log₂ G)` Conflict-Buffer Scaling -/

/-- Canonical list of all `2 ^ L` binary conflict-buffer tags of length `L`. -/
def allBitTags : Nat → List (List Bool)
  | 0 => [[]]
  | L + 1 => (allBitTags L).map (fun bs => false :: bs) ++
             (allBitTags L).map (fun bs => true :: bs)

private theorem allBitTagsLength : ∀ L : Nat, (allBitTags L).length = 2 ^ L
  | 0 => rfl
  | L + 1 => by
    unfold allBitTags
    rw [lengthAppend, lengthMap, lengthMap, allBitTagsLength L]
    change 2 ^ L + 2 ^ L = 2 ^ L * 2
    rw [Nat.mul_comm (2 ^ L) 2, Nat.two_mul]

private theorem memAllBitTagsOfLength : ∀ {L : Nat} {bs : List Bool},
    bs.length = L → bs ∈ allBitTags L
  | 0, [], _ => List.Mem.head []
  | 0, _ :: _, h => Nat.noConfusion h
  | L + 1, [], h => Nat.noConfusion h
  | L + 1, b :: bs, h => by
    have hBs : bs.length = L := Nat.succ.inj h
    have hMem := memAllBitTagsOfLength hBs
    cases b with
    | false => exact memAppendIff.mpr (Or.inl (memMapOf hMem))
    | true => exact memAppendIff.mpr (Or.inr (memMapOf hMem))

/-- Binary tag pigeonhole bound: any distinct list of `L`-bit conflict tags has length at most
`2 ^ L` (pure constructive proof with zero axioms). -/
theorem conflictTagCapacityBound {L : Nat} {tags : List (List Bool)}
    (hDistinct : Distinct tags) (hLen : ∀ bs, bs ∈ tags → bs.length = L) :
    tags.length ≤ 2 ^ L := by
  have hBound : tags.length ≤ (allBitTags L).length :=
    lengthLeOfMatched (S := Eq) hDistinct
      (fun bs hMem => ⟨bs, memAllBitTagsOfLength (hLen bs hMem), rfl⟩)
      (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
  rw [allBitTagsLength L] at hBound
  exact hBound

/-- **Pure-`Nat` Conflict-Buffer Log-Scaling Equivalence (`conflictBufferLogScalingIff`):**
models `L` independent binary conflict-witness bits that halve the spurious false-positive load from
`G * tp` down to residual `fpL` (explicitly assumed via `fpL * 2 ^ L = G * tp`, with `0 < tp`).
1. Non-strict scaling: residual false positives satisfy `fpL ≤ tp` iff `G ≤ 2 ^ L` (`L` bits
   suffice to resolve `G` independent spurious families).
2. Strict scaling: residual false positives satisfy `fpL < tp` iff `G < 2 ^ L`.
3. Sharp failure boundary: whenever `2 ^ L < G`, residual false positives strictly exceed `tp`
   (`tp < fpL`), so the `L`-bit buffer cannot suppress the spurious family load. -/
theorem conflictBufferLogScalingIff {L G tp fpL : Nat}
    (hTp : 0 < tp) (hIndepHalving : fpL * 2 ^ L = G * tp) :
    (fpL ≤ tp ↔ G ≤ 2 ^ L) ∧
    (fpL < tp ↔ G < 2 ^ L) ∧
    (2 ^ L < G → tp < fpL) := by
  have hPowPos : 0 < 2 ^ L := pow2Pos L
  have hLeIff : fpL ≤ tp ↔ G ≤ 2 ^ L := by
    constructor
    · intro hLe
      have hMul : G * tp ≤ 2 ^ L * tp := by
        rw [← hIndepHalving, Nat.mul_comm (2 ^ L) tp]
        exact Nat.mul_le_mul_right (2 ^ L) hLe
      exact leOfMulLeMulRight hTp hMul
    · intro hLe
      have hMul : fpL * 2 ^ L ≤ tp * 2 ^ L := by
        rw [hIndepHalving, Nat.mul_comm tp (2 ^ L)]
        exact Nat.mul_le_mul_right tp hLe
      exact leOfMulLeMulRight hPowPos hMul
  have hLtIff : fpL < tp ↔ G < 2 ^ L := by
    constructor
    · intro hLt
      have hMul : G * tp < 2 ^ L * tp := by
        rw [← hIndepHalving, Nat.mul_comm (2 ^ L) tp]
        exact Nat.mul_lt_mul_of_pos_right hLt hPowPos
      exact ltOfMulLtMulRight hMul
    · intro hLt
      have hMul : fpL * 2 ^ L < tp * 2 ^ L := by
        rw [hIndepHalving, Nat.mul_comm tp (2 ^ L)]
        exact Nat.mul_lt_mul_of_pos_right hLt hTp
      exact ltOfMulLtMulRight hMul
  exact ⟨hLeIff, hLtIff, fun hGt => by
    cases Nat.lt_or_ge tp fpL with
    | inl lt => exact lt
    | inr ge => exact False.elim (Nat.not_lt_of_ge (hLeIff.mp ge) hGt)⟩

private theorem triageCostExpandLocal (M r c1 c2 tp fp D : Nat) (hrLeM : r ≤ M) :
    (c1 * M * D + (r * tp + (M - r) * fp) * c2 =
      r * tp * c2 + (c1 * M * D + (M - r) * fp * c2)) ∧
    (M * tp * c2 = r * tp * c2 + (M - r) * tp * c2) := by
  have hM : M = r + (M - r) := (addSubOfLe hrLeM).symm
  constructor
  · rw [addMulSplit (r * tp) ((M - r) * fp) c2]
    rw [Nat.add_comm (r * tp * c2) ((M - r) * fp * c2)]
    rw [← Nat.add_assoc (c1 * M * D) ((M - r) * fp * c2) (r * tp * c2)]
    exact Nat.add_comm (c1 * M * D + (M - r) * fp * c2) (r * tp * c2)
  · conv => lhs; rw [hM]
    rw [addMulSplit r (M - r) tp, addMulSplit (r * tp) ((M - r) * tp) c2]

/-- **Generalized `L`-Bit Conflict-Buffer Ceiling (`multiBitBufferCeiling`):**
strictly generalizes `Dao.Learning.Discrete.FiniteBudgetGenesis.singleBitBufferCeiling` from
`tp ≤ 2 * fp` (`L = 1`) to `tp ≤ 2 ^ L * fp` (explicit exogenous independence bound for an
`L`-bit buffer): blind cost is at most `2 ^ L` times triage cost, and for `1 ≤ L` it is strictly
less whenever screening overhead or true-positive live cost is positive. -/
theorem multiBitBufferCeiling {L M r c1 c2 tp fp D : Nat}
    (hrLeM : r ≤ M) (hRatio : tp ≤ 2 ^ L * fp) :
    M * tp * c2 ≤ 2 ^ L * (c1 * M * D + (r * tp + (M - r) * fp) * c2) ∧
    (1 ≤ L → 0 < c1 * M * D + r * tp * c2 →
      M * tp * c2 < 2 ^ L * (c1 * M * D + (r * tp + (M - r) * fp) * c2)) := by
  have ⟨hL, hR⟩ := triageCostExpandLocal M r c1 c2 tp fp D hrLeM
  have hPowPos : 0 < 2 ^ L := pow2Pos L
  have hFpStep : (M - r) * tp * c2 ≤ (M - r) * (2 ^ L * fp) * c2 :=
    Nat.mul_le_mul_right c2 (Nat.mul_le_mul_left (M - r) hRatio)
  have hFpEq : 2 ^ L * ((M - r) * fp * c2) = (M - r) * (2 ^ L * fp) * c2 := by
    calc 2 ^ L * ((M - r) * fp * c2)
        = (2 ^ L * ((M - r) * fp)) * c2 := (mulAssocNat (2 ^ L) ((M - r) * fp) c2).symm
      _ = ((M - r) * (2 ^ L * fp)) * c2 := by
          congr 1
          exact mulTurn (2 ^ L) (M - r) fp
  have hTriageEq : 2 ^ L * (c1 * M * D + (r * tp + (M - r) * fp) * c2) =
      2 ^ L * (c1 * M * D + r * tp * c2) + (M - r) * (2 ^ L * fp) * c2 := by
    rw [hL]
    have hShuffle : r * tp * c2 + (c1 * M * D + (M - r) * fp * c2) =
        (c1 * M * D + r * tp * c2) + (M - r) * fp * c2 := by
      rw [← Nat.add_assoc (r * tp * c2) (c1 * M * D) ((M - r) * fp * c2)]
      rw [Nat.add_comm (r * tp * c2) (c1 * M * D)]
    rw [hShuffle, Nat.mul_add, hFpEq]
  have hBaseLe : r * tp * c2 ≤ c1 * M * D + r * tp * c2 := Nat.le_add_left _ _
  have hScaleLe : r * tp * c2 ≤ 2 ^ L * (c1 * M * D + r * tp * c2) := by
    have h1 : 1 * (c1 * M * D + r * tp * c2) ≤ 2 ^ L * (c1 * M * D + r * tp * c2) :=
      Nat.mul_le_mul_right _ hPowPos
    rw [Nat.one_mul] at h1
    exact Nat.le_trans hBaseLe h1
  rw [hR, hTriageEq]
  refine ⟨Nat.add_le_add hScaleLe hFpStep, fun hLPos hPos => ?_⟩
  have hGe2 : 2 ≤ 2 ^ L := by
    cases L with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hLPos)
    | succ L' =>
      rw [← natPowEqNatPow 2 (L' + 1)]
      have hp : 1 ≤ natPow 2 L' := natPowPos (Nat.succ_pos 1) L'
      have hTwo : 2 * 1 ≤ 2 * natPow 2 L' := Nat.mul_le_mul_left 2 hp
      rw [Nat.mul_one] at hTwo
      exact hTwo
  have hScaleLt : r * tp * c2 < 2 ^ L * (c1 * M * D + r * tp * c2) := by
    have h1 : 1 * (c1 * M * D + r * tp * c2) < 2 * (c1 * M * D + r * tp * c2) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self 1) hPos
    rw [Nat.one_mul] at h1
    have h2 : 2 * (c1 * M * D + r * tp * c2) ≤ 2 ^ L * (c1 * M * D + r * tp * c2) :=
      Nat.mul_le_mul_right _ hGe2
    exact Nat.lt_of_le_of_lt hBaseLe (Nat.lt_of_lt_of_le h1 h2)
  exact Nat.add_lt_add_of_lt_of_le hScaleLt hFpStep

/-- At `L = 1`, `multiBitBufferCeiling` directly recovers the `2×` ceiling of
`FiniteBudgetGenesis.singleBitBufferCeiling`. -/
theorem multiBitBufferCeilingOneMatchesSingleBit {M r c1 c2 tp fp D : Nat}
    (hrLeM : r ≤ M) (hRatio : tp ≤ 2 * fp) :
    M * tp * c2 ≤ 2 * (c1 * M * D + (r * tp + (M - r) * fp) * c2) ∧
    (0 < c1 * M * D + r * tp * c2 →
      M * tp * c2 < 2 * (c1 * M * D + (r * tp + (M - r) * fp) * c2)) :=
  let h := multiBitBufferCeiling (L := 1) (M := M) (r := r) (c1 := c1) (c2 := c2)
    (tp := tp) (fp := fp) (D := D) hrLeM hRatio
  ⟨h.1, fun hPos => h.2 (Nat.le_refl 1) hPos⟩

/-- **Breaking the `2×` Ceiling for Every `L ≥ 2` (`multiBitBreaksTwoXCeiling`):**
for every buffer width `L ≥ 2`, there exist valid triage parameters `(M = 10, r = 1, c1 = 1,
c2 = 10, D = 1, fp = 1, tp = 2 ^ L)` respecting `tp ≤ 2 ^ L * fp` where two-stage triage strictly
beats blind search AND strictly breaks the `2×` ceiling of `singleBitBufferCeiling`
(`2 * triageCost < blindCost`), while remaining within the `2 ^ L` ceiling. -/
theorem multiBitBreaksTwoXCeiling {L : Nat} (hL : 2 ≤ L) :
    let M := 10
    let r := 1
    let c1 := 1
    let c2 := 10
    let D := 1
    let fp := 1
    let tp := 2 ^ L
    let triageCost := c1 * M * D + (r * tp + (M - r) * fp) * c2
    let blindCost := M * tp * c2
    r ≤ M ∧
    tp ≤ 2 ^ L * fp ∧
    2 * triageCost < blindCost ∧
    blindCost ≤ 2 ^ L * triageCost := by
  intro M r c1 c2 D fp tp triageCost blindCost
  have hGe4 : 4 ≤ 2 ^ L := pow2GeFourOfGeTwo hL
  have hTwoTriage : 2 * triageCost = 200 + 20 * 2 ^ L := by
    change 2 * (1 * 10 * 1 + (1 * 2 ^ L + 9 * 1) * 10) = 200 + 20 * 2 ^ L
    rw [Nat.one_mul, Nat.mul_one, Nat.one_mul, Nat.mul_one]
    rw [addMulSplit (2 ^ L) 9 10]
    rw [Nat.mul_comm (2 ^ L) 10]
    rw [Nat.add_comm (10 * 2 ^ L) 90]
    rw [← Nat.add_assoc 10 90 (10 * 2 ^ L)]
    rw [Nat.mul_add 2 100 (10 * 2 ^ L)]
    rw [← mulAssocNat 2 10 (2 ^ L)]
  have hBlind : blindCost = 100 * 2 ^ L := by
    change 10 * 2 ^ L * 10 = 100 * 2 ^ L
    rw [mulRightComm 10 (2 ^ L) 10]
  have hBreak : 2 * triageCost < blindCost := by
    rw [hTwoTriage, hBlind]
    have h200 : 200 ≤ 50 * 2 ^ L := Nat.mul_le_mul_left 50 hGe4
    have hStep1 : 200 + 20 * 2 ^ L ≤ 50 * 2 ^ L + 20 * 2 ^ L := Nat.add_le_add_right h200 _
    have hStep2 : 50 * 2 ^ L + 20 * 2 ^ L = 70 * 2 ^ L := (addMulSplit 50 20 (2 ^ L)).symm
    have hStep3 : 70 * 2 ^ L < 100 * 2 ^ L :=
      Nat.mul_lt_mul_of_pos_right (by decide) (pow2Pos L)
    exact Nat.lt_of_le_of_lt (hStep2 ▸ hStep1) hStep3
  have hCeil : blindCost ≤ 2 ^ L * triageCost :=
    (multiBitBufferCeiling (L := L) (M := M) (r := r) (c1 := c1) (c2 := c2)
      (tp := tp) (fp := fp) (D := D) (by decide) (by change 2 ^ L ≤ 2 ^ L * 1; rw [Nat.mul_one]; exact Nat.le_refl _)).1
  exact ⟨by decide, by change 2 ^ L ≤ 2 ^ L * 1; rw [Nat.mul_one]; exact Nat.le_refl _, hBreak, hCeil⟩

/-- **Correlated `L`-Bit Buffer Collapse (`correlatedBufferWorseThanSingleAndBlind`):**
when an `L`-bit buffer (`L ≥ 2`) pays per-bit screening overhead `L * c1` yet correlations destroy
its selectivity (`tp ≤ fpCorr` and `fpSingle ≤ fpCorr`), the correlated `L`-bit buffer is strictly
worse than BOTH the blind baseline (via `spuriousFloodWorseThanBlind`) AND a single-bit buffer
paying only `1 * c1`. -/
theorem correlatedBufferWorseThanSingleAndBlind {L M r c1 c2 tp fpSingle fpCorr D : Nat}
    (hL : 2 ≤ L) (hM : 0 < M) (hc1 : 0 < c1) (hD : 0 < D)
    (hSingleLeCorr : fpSingle ≤ fpCorr) (hCorrFlood : tp ≤ fpCorr) :
    let corrCost := (L * c1) * M * D + (r * tp + (M - r) * fpCorr) * c2
    let singleCost := c1 * M * D + (r * tp + (M - r) * fpSingle) * c2
    let blindCost := M * tp * c2
    blindCost < corrCost ∧ singleCost < corrCost := by
  intro corrCost singleCost blindCost
  have hLc1Pos : 0 < L * c1 := natMulPos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hL) hc1
  have hBlindLt : blindCost < corrCost :=
    spuriousFloodWorseThanBlind hM hLc1Pos hD hCorrFlood
  have hOverLt : c1 * M * D < (L * c1) * M * D := by
    have h1 : 1 * c1 < L * c1 :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hL) hc1
    rw [Nat.one_mul] at h1
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 hM) hD
  have hLiveLe : (r * tp + (M - r) * fpSingle) * c2 ≤ (r * tp + (M - r) * fpCorr) * c2 :=
    Nat.mul_le_mul_right c2 (Nat.add_le_add_left (Nat.mul_le_mul_left (M - r) hSingleLeCorr) _)
  exact ⟨hBlindLt, Nat.add_lt_add_of_lt_of_le hOverLt hLiveLe⟩

/-- Concrete `L = 3` witness exhibiting strict ordering
`indCost (200) < singleCost (450) < blindCost (800) < corrCost (830)`. -/
theorem correlatedBufferWorseThanSingleAndBlindWitness :
    let L := 3
    let M := 10
    let r := 1
    let c1 := 1
    let c2 := 10
    let tp := 8
    let D := 1
    let fpInd := 1
    let fpSingle := 4
    let fpCorr := 8
    let indCost := (L * c1) * M * D + (r * tp + (M - r) * fpInd) * c2
    let singleCost := c1 * M * D + (r * tp + (M - r) * fpSingle) * c2
    let blindCost := M * tp * c2
    let corrCost := (L * c1) * M * D + (r * tp + (M - r) * fpCorr) * c2
    indCost < singleCost ∧ singleCost < blindCost ∧ blindCost < corrCost ∧
    2 * indCost < blindCost ∧ fpInd * 2 ^ L = tp := by
  intro L M r c1 c2 tp D fpInd fpSingle fpCorr indCost singleCost blindCost corrCost
  have hCorr := correlatedBufferWorseThanSingleAndBlind
    (L := L) (M := M) (r := r) (c1 := c1) (c2 := c2)
    (tp := tp) (fpSingle := fpSingle) (fpCorr := fpCorr) (D := D)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, hCorr.1, by decide, by decide⟩

/-! ## 3. Mandatory Dumb-Baseline Dual Check and `ParamIndep` Normative Boundary -/

/-- **Dumb-Baseline Dual Check (`dumbUniformDilutionMatchesWeakBias`):**
compares dumb uniform allocation over `g * g` candidate pairs against any proposer whose target
enrichment over uniform is bounded by a fixed constant ratio `bNum / bDen` (for instance, a
`51:49`-style weak bias `bNum = 51, bDen = 50` or `bNum = 51, bDen = 49`):
1. For any fixed finite capacity `K`, target count `h`, threshold `(num, den)` (`0 < num`), and
   fixed constant bias ratio `(bNum, bDen)` (`0 < bDen`), there exists `g*` such that for
   all `g ≥ g*`, BOTH dumb uniform allocation AND the constant-biased proposer strictly fail to
   clear `(num, den)`.
2. Conversely, whenever finite capacity satisfies `num * (g * g) ≤ den * (K * h)`, dumb uniform
   allocation alone already clears `(num, den)` with zero bias needed. -/
theorem dumbUniformDilutionMatchesWeakBias
    (K h num den bNum bDen : Nat) (hNum : 0 < num) (hBDen : 0 < bDen) :
    (∃ gStar : Nat, ∀ g, gStar ≤ g →
      ¬ MeetsSurvivalThreshold ⟨g, K, h⟩ num den ∧
      ¬ MeetsSurvivalThreshold ⟨g, K, h⟩ (num * bDen) (den * bNum)) ∧
    (∀ g, num * (g * g) ≤ den * (K * h) → MeetsSurvivalThreshold ⟨g, K, h⟩ num den) := by
  refine ⟨?_, fun _ hLe => hLe⟩
  obtain ⟨gStar, hgStar⟩ := finiteCapacityEventuallyDilutes K h (num * bDen) (den * bNum)
    (natMulPos hNum hBDen)
  obtain ⟨gStar0, hgStar0⟩ := finiteCapacityEventuallyDilutes K h num den hNum
  refine ⟨natMax gStar gStar0, fun g hg => ?_⟩
  have h1 := (hgStar g (Nat.le_trans (leNatMaxLeft gStar gStar0) hg)).2
  have h2 := (hgStar0 g (Nat.le_trans (leNatMaxRight gStar gStar0) hg)).2
  exact ⟨h2, h1⟩

/-- Concrete `51:49`-style weak-bias dual witness: under `K = 10, h = 1, num = 1, den = 2`,
dumb uniform clears `g = 4` (`16 ≤ 20`), while both dumb uniform and a `51/49`-biased proposer
fail at `g = 5` (`20 < 25` and `2 * 51 * 10 = 1020 < 1225 = 49 * 25`). -/
theorem weakBiasFiftyOneFortyNineDilutesWitness :
    ¬ MeetsSurvivalThreshold ⟨5, 10, 1⟩ 1 2 ∧
    ¬ MeetsSurvivalThreshold ⟨5, 10, 1⟩ 49 (2 * 51) ∧
    MeetsSurvivalThreshold ⟨4, 10, 1⟩ 1 2 :=
  ⟨by show ¬ (1 * (5 * 5) ≤ 2 * (10 * 1)); decide,
   by show ¬ (49 * (5 * 5) ≤ 2 * 51 * (10 * 1)); decide,
   by show 1 * (4 * 4) ≤ 2 * (10 * 1); decide⟩

/-- Normative budget-allocation policy parameters: reserved conflict-buffer bits, reserved
exploration slack slots, and whether blind exploration remains enabled. -/
structure DilutionPolicy where
  bufferBits   : Nat
  exploreSlack : Nat
  keepBlind    : Bool

/-- **Normative Boundary (`finiteCapacityNormativeBoundary`):**
invokes `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` to show that any structural
dilution law independent of `DilutionPolicy` cannot entail a normative priority `Ought` whenever
a rival policy satisfies the law while violating `Ought`. -/
theorem finiteCapacityNormativeBoundary
    (dynLaw : CapacityPool → DilutionPolicy → Prop) (hIndep : ParamIndep dynLaw)
    {Ought : DilutionPolicy → Prop} {pool : CapacityPool}
    {pGood pBad : DilutionPolicy}
    (hHolds : dynLaw pool pGood) (hNo : ¬ Ought pBad) :
    (dynLaw pool pBad ∧ ¬ Ought pBad) ∧
    (¬ ∀ p' v', dynLaw p' v' → Ought v') :=
  ⟨hIndep.admitsRival hHolds hNo, hIndep.cannotEntail hHolds hNo⟩

/-- Concrete witness instantiating `finiteCapacityNormativeBoundary` on the diluted pool
`⟨3, 3, 1⟩` with threshold `(1, 2)`: the failure of uniform survival holds independently of
`DilutionPolicy`, admitting both a policy reserving buffer bits and blind exploration and a policy
allocating none. -/
theorem dilutionPolicyUnderdeterminedWitness :
    let pool : CapacityPool := ⟨3, 3, 1⟩
    let dynLaw : CapacityPool → DilutionPolicy → Prop :=
      fun p _ => ¬ MeetsSurvivalThreshold p 1 2
    let Ought : DilutionPolicy → Prop :=
      fun v => 2 ≤ v.bufferBits ∧ 0 < v.exploreSlack ∧ v.keepBlind = true
    let pGood : DilutionPolicy := ⟨2, 1, true⟩
    let pBad : DilutionPolicy := ⟨0, 0, false⟩
    (dynLaw pool pGood ∧ Ought pGood) ∧
    (dynLaw pool pBad ∧ ¬ Ought pBad) ∧
    (¬ ∀ p' v', dynLaw p' v' → Ought v') := by
  intro pool dynLaw Ought pGood pBad
  have hFail : ¬ MeetsSurvivalThreshold pool 1 2 := by
    show ¬ (1 * (3 * 3) ≤ 2 * (3 * 1)); decide
  have hRes := finiteCapacityNormativeBoundary dynLaw
    (paramIndepOfDynamics (fun p => ¬ MeetsSurvivalThreshold p 1 2))
    (Ought := Ought) (pool := pool) (pGood := pGood) (pBad := pBad)
    hFail (fun h => Nat.not_succ_le_zero 1 h.1)
  exact ⟨⟨hFail, ⟨Nat.le_refl 2, Nat.succ_pos 0, rfl⟩⟩, hRes.1, hRes.2⟩

end Dao.Learning.Discrete.FiniteCapacityDilution
