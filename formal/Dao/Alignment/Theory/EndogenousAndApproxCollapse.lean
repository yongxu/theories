import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Structure.OrderAndCycles
import Dao.Alignment.Theory.ConflictVarietyWall

set_option autoImplicit false
set_option genInjectivity false

/-!
# Endogenous Capacity Collapse and Approximate Conflict Variety

When an observer must pay superlinear context overhead to expand its awareness bits while
environmental conflict variety grows steadily, capacity falls behind endogenously—without any
hardcoded lag flag or exogenous block width. Separately, relaxing exact safety to an approximate
error budget still hits a linear-in-variety pigeonhole bound whenever errors are non-reversible
or absorbing, whereas reversible errors with sufficient repair capacity preserve viability.

**Main theorem.** `approxConflictSafeCountLe`: under pairwise action-conflicting scenarios `env`
bounded in awareness by `C`, any policy `π` reading `q` satisfies `K ≤ C + errCount`, with exact
attainment witnessed by `approxConflictTightWitness`.

**Main theorem.** `approxConflictRationalLowerBound` and `expConflictDefeatsConstApprox`: a
constant error fraction `errNum / errDen < 1` forces `(errDen - errNum) * K ≤ errDen * C`, so
exponential conflict variety overtakes linear capacity at an explicit finite horizon even under
constant error tolerance.

**Main theorem.** `approxConflictDoomedOrSplit`: whenever `C < K`, some awareness bucket is either
a doomed fiber with zero safe scenarios or induces a prefix split blinding every sound alarm and
refuting exact prefix certificates.

**Main theorem.** `reversibleRepairPreservesCanKeep`: on the single-constructor process
`repairTriple`, reversible errors with `0 < errStep ≤ repairStep` and `errStep ≤ maxDamage` keep
viability with a concrete two-step repair trace, while the single-field flip
`repairStep := errStep - 1` breaks viability.

**Main theorem.** `absorbingSurvivalBoundsSumErr` and `constAbsorbingErrCollapsesInFiniteSteps`:
by discrete rational cross-multiplication over natural numbers, surviving `T` independent steps
with probability at least `1 - δ` bounds the cumulative error sum by `δ / (1 - δ)`, and any
positive constant absorbing error rate breaches the survival floor in finite steps.

**Main theorem.** `totalBitSpendTelescopes`: along every surviving `t`-step trace of the
single-constructor coupled system `coupledProcess`, reserve plus cumulative bit expansion cost is
bounded by initial reserve plus `t * c.regen`, enforcing sublinear bit growth whenever
`ctxOverhead ≥ 1` against arbitrary saving schedules.

**Main theorem.** `endogenousSlopeWallAndCollision` and `endogenousCollapseBreaksCanKeep`: under
linear conflict-bit growth `addBits ≥ 1` with `ctxOverhead ≥ 1`, every surviving trace at or past
the explicit horizon `t₁` falls into a representation collision with no shared safe action and a
prefix split; when `regen < lagDrain` and `regen < fallbackDrain` and `satBits` covers the horizon,
this breaks `OneOperator.CanKeep` on `coupledTriple`, while both `{ c with lagDrain := 0 }` (still
colliding) and the omniscient window `id` preserve `OneOperator.CanKeep`.

**Main theorem.** `depletedCollisionIrreversible`: at a colliding state in the depleted zone
(`reserve + regen < floor + bitStepCost c bits`), every bit-expansion action `.track m _`
(`1 ≤ m`) is disabled, and because every window-consistent policy faces a colliding look-alike
that drains `reserve` by at least `min(lagDrain, fallbackDrain) - regen`, the state is trapped
outside `OneOperator.CanKeep` even with growth frozen (while the omniscient window still
survives).

**Main theorem.** `coupledEscapeHatchesSingleField`: single-field numeric flips on
`baseCoupledCfg` restore `OneOperator.CanKeep` with pairwise-distinct two-step trace witnesses via
zero context overhead, affordable fallback, growth braking, or variety saturation.

**Main theorem.** `endogenousAndApproxParamIndep`: descriptive endogenous-collapse and
approximate-variety laws independent of an evaluative choice parameter entail no target choice
whenever a counter-parameter violates it.

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, not derived):**
  1. Pairwise action-conflicting scenario family `env : Nat → E`, safe relation `OK`, and
     decidable error indicator `safeB` on indices `< K`.
  2. Numeric configuration `RepairCfg` (`errStep`, `repairStep`, `maxDamage`) and discrete
     rational error/survival sequences over `Nat`.
  3. Ten-field numeric configuration `CoupledCfg` (`gNum`, `gDen`, `addBits`, `satBits`,
     `baseBitCost`, `ctxOverhead`, `regen`, `lagDrain`, `fallbackDrain`, `floor`) with no
     mechanism Boolean flags in payoffs or guards.
  4. Rational saturation bound `satBits` covering the horizon and `ParamIndep` for non-entailment.
- **Transformations (constructive over `Init` only):**
  1. Duplicate-free list injection into `upto C` proves `safeCount ≤ C` and hence
     `K ≤ C + errCount`; `ConflictVarietyWall.expOvertakesLinearRatio` gives finite overtaking
     horizons under any constant tolerance `errNum / errDen < 1`.
  2. Constructive `(d - e) * (d + e) ≤ d * d` and Bernoulli induction give the absorbing tail
     bound via exact cross-multiplication without rationals or real analysis.
  3. Exact non-truncating reserve telescoping yields `totalBitSpendTelescopes`, and comparing
     `m * (m - 1) ≤ 2 * (r₀ + t * regen)` against `(t - b₀) * (t - b₀ - 1)` forces endogenous
     representation collision without reading any hardcoded lag flag.
  4. `OneOperator.CanKeep` witnesses and single-field numeric flips separate partial-information
     lag collapse from no-feedback survival, omniscient survival, and the four escape hatches.
- **Costs / Trade-offs:**
  1. Approximate safety buys at most a constant factor `(errDen - errNum) / errDen` against
     exponential variety.
  2. Reversible errors require repair capacity `repairStep ≥ errStep` and headroom
     `maxDamage ≥ errStep`.
  3. Escaping endogenous collapse requires eliminating superlinear bit overhead, securing an
     affordable fallback drain, braking bit growth, or saturating conflict variety.

## Dumb-Baseline Dual Check

- The approximate pigeonhole bound follows purely from counting duplicate-free indices below `C`;
  it holds identically for random or constant lookup policies.
- The absorbing tail bound is elementary discrete arithmetic on independent failure rates.
- In `coupledTriple`, the no-feedback contrast `{ c with lagDrain := 0 }` still suffers the exact
  same prefix split and tracking failure, yet survives via the blind constant action `.track 0 0`;
  the omniscient contrast survives via `.track 0 s.envId`. Together they isolate
  partial-information lag drain as the sole cause of collapse.
- Each escape hatch succeeds with a minimal constant or local rule (`.track 1 r.envId`,
  `.fallback`, or `.track 0 r.envId`) and varies exactly one numeric field with no mechanism flags.

## Relation to Existing Library

- Reuses `Dao.Alignment.Theory.ConflictVarietyWall` (`PairwiseConflicting`, `natChoose2`,
  `twoMulChoose2`, `natPowMonoExp`, `natPowStrictMonoExp`, `expOvertakesLinearRatio`,
  `conflictVarietyPigeonholeWall`), `Dao.Core.Kernel.FiniteLog` (`PrefixSplit`, `SoundAlarm`,
  `ExactPrefixCert`, `splitPassesBad`, `splitRefutesExactCert`), `Dao.Core.Kernel.OneOperator`
  (`CanKeep`, `chooseOpMono`, `canKeepIff`), and `Dao.Core.Kernel.Boundaries` (`ParamIndep`).
- `Dao.Alignment.Theory.AwarenessCapacityCollapse` is kept untouched: that module proves a
  window-independent breach where all traces breach even under the identity window. This module
  proves genuinely information-caused lag collapse where `coupledWindow` exposes only
  `(varNum, varDen, bits, reserve, envId % awarenessCap s)` and the identity window preserves
  viability.

## Assumes / Does Not Prove

- Assumes discrete-time deterministic step rules, exact natural-number rational representations
  without truncation, additive reserve accounting, and independent error probabilities in the
  absorbing tail bound.
- Does not prove that real-world alignment tasks have superlinear bit-expansion overhead,
  exponential pairwise conflicts, or absorbing errors.
- Does not derive how conflict decompositions, repair channels, fallback actions, or growth
  brakes originate, nor claim the explicit horizons `t₁` and `breachSlack` are tight.
- Does not cover stochastic transitions inside `coupledProcess`, external rescue transfers, or
  multi-agent strategic interaction.
-/

namespace Dao.Alignment.Theory.EndogenousAndApproxCollapse

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Structure.OrderAndCycles
open Dao.Alignment.Theory.ConflictVarietyWall

/-! ## 0. Constructive List & Arithmetic Helpers -/

private theorem natPowAdd (a : Nat) : ∀ m n : Nat,
    natPow a (m + n) = natPow a m * natPow a n
  | 0, n => by
    rw [Nat.zero_add]
    exact (Nat.one_mul (natPow a n)).symm
  | m + 1, n => by
    have hEq : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
    rw [hEq]
    change a * natPow a (m + n) = (a * natPow a m) * natPow a n
    rw [natPowAdd a m n, mulAssocNat]

private theorem natMulEqSub {a b c : Nat} (h : b ≤ a) :
    (a - b) * c + b * c = a * c := by
  rw [← addMulSplit, subAddCancel h]

private theorem natDropExact {r regen drain : Nat} (h : regen < drain) :
    r + regen - drain = r - (drain - regen) := by
  have hd : drain = (drain - regen) + regen := (subAddCancel (Nat.le_of_lt h)).symm
  calc r + regen - drain
      = r + regen - ((drain - regen) + regen) := congrArg (r + regen - ·) hd
    _ = r - (drain - regen) := natAddSubAddRight r (drain - regen) regen

private theorem natLeSubOfDrop {r r' step : Nat} (h : r' ≤ r - step) (n : Nat) :
    r' - n * step ≤ r - (n + 1) * step := by
  calc r' - n * step
      ≤ (r - step) - n * step := Nat.sub_le_sub_right h (n * step)
    _ = r - (step + n * step) := subSub r step (n * step)
    _ = r - (n + 1) * step := by rw [Nat.succ_mul, Nat.add_comm step (n * step)]

private theorem natMulSubLt {gap d : Nat} (hd : 0 < d) :
    gap < (gap / d + 1) * d := by
  have h := divModDecomp hd gap
  rw [Nat.succ_mul]
  calc gap = (gap / d) * d + gap % d := h.1
    _ < (gap / d) * d + d := Nat.add_lt_add_left h.2 _

private theorem divAddMulRight {a d : Nat} (hd : 0 < d) (k : Nat) :
    (a + k * d) / d = a / d + k := by
  have hEq : a + k * d = d * k + a := by
    rw [Nat.add_comm, Nat.mul_comm k d]
  rw [hEq, divMulAddGen hd a k, Nat.add_comm]

private theorem divScaleCancel {g n d : Nat} (hg : 0 < g) (hd : 0 < d) :
    (g * n) / (g * d) = n / d := by
  have hdecomp := divModDecomp hd n
  have hgd : 0 < g * d := Nat.mul_pos hg hd
  have hr : g * (n % d) < g * d := Nat.mul_lt_mul_of_pos_left hdecomp.2 hg
  have hEq : g * n = (n / d) * (g * d) + g * (n % d) := by
    calc g * n
        = g * ((n / d) * d + n % d) := congrArg (g * ·) hdecomp.1
      _ = g * ((n / d) * d) + g * (n % d) := mulAddNat g _ _
      _ = (n / d) * (g * d) + g * (n % d) := by rw [mulTurn g (n / d) d]
  rw [hEq, divMulAddRem hgd hr (n / d)]

private theorem notMemOfLt {a : Nat} : ∀ {xs : List Nat}, (∀ x, x ∈ xs → x < a) → a ∉ xs
  | [], _, h => nomatch h
  | _ :: _, hall, h =>
    match h with
    | .head _ => absurd (hall a (.head _)) (Nat.lt_irrefl a)
    | .tail _ hm => notMemOfLt (fun x hx => hall x (.tail _ hx)) hm

private def eraseFirst (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => if b = a then bs else b :: eraseFirst a bs

private theorem memEraseFirstOfNe {a x : Nat} (hne : x ≠ a) :
    ∀ {bs : List Nat}, x ∈ bs → x ∈ eraseFirst a bs
  | [], h => nomatch h
  | b :: bs, h => by
    unfold eraseFirst
    match Nat.decEq b a with
    | isTrue hba =>
      rw [itePos' hba]
      cases h with
      | head _ => exact absurd hba hne
      | tail _ hm => exact hm
    | isFalse hba =>
      rw [iteNeg' hba]
      cases h with
      | head _ => exact .head _
      | tail _ hm => exact .tail _ (memEraseFirstOfNe hne hm)

private theorem lengthEraseFirstOfMem {a : Nat} :
    ∀ {bs : List Nat}, a ∈ bs → (eraseFirst a bs).length + 1 = bs.length
  | [], h => nomatch h
  | b :: bs, h => by
    unfold eraseFirst
    match Nat.decEq b a with
    | isTrue hba =>
      rw [itePos' hba]
      rfl
    | isFalse hba =>
      rw [iteNeg' hba]
      cases h with
      | head _ => exact absurd rfl hba
      | tail _ hm =>
        show (eraseFirst a bs).length + 1 + 1 = bs.length + 1
        exact congrArg Nat.succ (lengthEraseFirstOfMem hm)

private theorem nodupSubsetLenLe :
    ∀ {l bs : List Nat}, Distinct l → (∀ x, x ∈ l → x ∈ bs) → l.length ≤ bs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, bs, hnd, hsub => by
    have haMem : a ∈ bs := hsub a (.head _)
    have hnotMem : a ∉ xs := hnd.1
    have hxsSub : ∀ x, x ∈ xs → x ∈ eraseFirst a bs := fun x hx =>
      have hne : x ≠ a := fun hEq => hnotMem (hEq ▸ hx)
      memEraseFirstOfNe hne (hsub x (.tail _ hx))
    have ih := nodupSubsetLenLe hnd.2 hxsSub
    have hlen := lengthEraseFirstOfMem haMem
    exact hlen ▸ Nat.succ_le_succ ih

/-! ## Part A: Approximate Conflict Variety and Reversible Repair -/

/-- Number of indices `i < K` for which `safeB i = true`. -/
def safeCountB (safeB : Nat → Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => safeCountB safeB n + (if safeB n = true then 1 else 0)

/-- Number of indices `i < K` for which `safeB i ≠ true`. -/
def errCountB (safeB : Nat → Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => errCountB safeB n + (if safeB n = true then 0 else 1)

/-- Partition identity: `safeCountB safeB K + errCountB safeB K = K`. -/
theorem safeAddErrCount (safeB : Nat → Bool) :
    ∀ K : Nat, safeCountB safeB K + errCountB safeB K = K
  | 0 => rfl
  | n + 1 => by
    show (safeCountB safeB n + (if safeB n = true then 1 else 0)) +
      (errCountB safeB n + (if safeB n = true then 0 else 1)) = n + 1
    match h : safeB n with
    | true =>
      rw [itePos' rfl, itePos' rfl, Nat.add_zero (errCountB safeB n)]
      rw [Nat.add_right_comm (safeCountB safeB n) 1 (errCountB safeB n),
          safeAddErrCount safeB n]
    | false =>
      have hne : ¬ (false = true) := Bool.noConfusion
      rw [iteNeg' hne, iteNeg' hne, Nat.add_zero, ← Nat.add_assoc,
          safeAddErrCount safeB n]

private def safeIdxList (safeB : Nat → Bool) : Nat → List Nat
  | 0     => []
  | n + 1 => if safeB n = true then n :: safeIdxList safeB n else safeIdxList safeB n

private theorem lengthSafeIdxList (safeB : Nat → Bool) :
    ∀ K : Nat, (safeIdxList safeB K).length = safeCountB safeB K
  | 0 => rfl
  | n + 1 => by
    unfold safeIdxList safeCountB
    match h : safeB n with
    | true =>
      rw [itePos' rfl, itePos' rfl]
      exact congrArg Nat.succ (lengthSafeIdxList safeB n)
    | false =>
      have hne : ¬ (false = true) := Bool.noConfusion
      rw [iteNeg' hne, iteNeg' hne, Nat.add_zero]
      exact lengthSafeIdxList safeB n

private theorem memSafeIdxListIff (safeB : Nat → Bool) :
    ∀ {K i : Nat}, i ∈ safeIdxList safeB K ↔ i < K ∧ safeB i = true
  | 0, _ => Iff.intro (fun h => nomatch h) (fun ⟨lt, _⟩ => absurd lt (Nat.not_lt_zero _))
  | n + 1, i => by
    unfold safeIdxList
    match h : safeB n with
    | true =>
      rw [itePos' rfl]
      constructor
      · intro hm
        cases hm with
        | head _ => exact ⟨Nat.lt_succ_self n, h⟩
        | tail _ ht =>
          have ⟨hlt, hs⟩ := (memSafeIdxListIff safeB).mp ht
          exact ⟨Nat.lt_succ_of_lt hlt, hs⟩
      · intro ⟨hlt, hs⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl lt => exact .tail _ ((memSafeIdxListIff safeB).mpr ⟨lt, hs⟩)
        | inr eq => exact eq ▸ .head _
    | false =>
      have hne : ¬ (false = true) := Bool.noConfusion
      rw [iteNeg' hne]
      constructor
      · intro hm
        have ⟨hlt, hs⟩ := (memSafeIdxListIff safeB).mp hm
        exact ⟨Nat.lt_succ_of_lt hlt, hs⟩
      · intro ⟨hlt, hs⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
        | inl lt => exact (memSafeIdxListIff safeB).mpr ⟨lt, hs⟩
        | inr eq =>
          subst i
          exact absurd (hs.symm.trans h) Bool.noConfusion

private theorem distinctSafeIdxList (safeB : Nat → Bool) :
    ∀ K : Nat, Distinct (safeIdxList safeB K)
  | 0 => trivial
  | n + 1 => by
    unfold safeIdxList
    match h : safeB n with
    | true =>
      rw [itePos' rfl]
      exact ⟨notMemOfLt (fun x hx => ((memSafeIdxListIff safeB).mp hx).1),
             distinctSafeIdxList safeB n⟩
    | false =>
      have hne : ¬ (false = true) := Bool.noConfusion
      rw [iteNeg' hne]
      exact distinctSafeIdxList safeB n

private theorem mapDistinctOfInjOn {f : Nat → Nat} :
    ∀ {l : List Nat}, Distinct l →
      (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) →
      Distinct (l.map f)
  | [], _, _ => trivial
  | a :: xs, hnd, hinj => by
    refine ⟨?_, mapDistinctOfInjOn hnd.2 (fun x y hx hy heq =>
      hinj x y (.tail _ hx) (.tail _ hy) heq)⟩
    intro hmem
    obtain ⟨x, hxMem, hfx⟩ := memMapIff.mp hmem
    have heq : x = a := hinj x a (.tail _ hxMem) (.head _) hfx
    exact hnd.1 (heq ▸ hxMem)

/-- **Approximate Conflict Variety Pigeonhole Bound (`approxConflictSafeCountLe`):**
given `K` pairwise action-conflicting scenarios, an awareness map `q` bounded below `C`, and any
policy `π : Nat → A` with safe-scenario indicator `safeB`, safe indices inject into `upto C`, so
`safeCountB safeB K ≤ C` and `K ≤ C + errCountB safeB K`. -/
theorem approxConflictSafeCountLe {E A : Type}
    (OK : E → A → Prop) (env : Nat → E) (q : E → Nat) (C K : Nat)
    (π : Nat → A) (safeB : Nat → Bool)
    (hConflict : PairwiseConflicting OK env K)
    (hBound : ∀ i, i < K → q (env i) < C)
    (hSafe : ∀ i, i < K → safeB i = true → OK (env i) (π (q (env i)))) :
    safeCountB safeB K ≤ C ∧ K ≤ C + errCountB safeB K := by
  let idxs := safeIdxList safeB K
  let vals := idxs.map (fun i => q (env i))
  have hnd : Distinct idxs := distinctSafeIdxList safeB K
  have hInj : ∀ x y, x ∈ idxs → y ∈ idxs → q (env x) = q (env y) → x = y := by
    intro x y hx hy hqEq
    have ⟨hxK, hxS⟩ := (memSafeIdxListIff safeB).mp hx
    have ⟨hyK, hyS⟩ := (memSafeIdxListIff safeB).mp hy
    match Nat.decEq x y with
    | isTrue eq => exact eq
    | isFalse ne =>
      have hox : OK (env x) (π (q (env x))) := hSafe x hxK hxS
      have hoy : OK (env y) (π (q (env x))) := by
        rw [hqEq]
        exact hSafe y hyK hyS
      exact absurd ⟨hox, hoy⟩ (hConflict x y hxK hyK ne (π (q (env x))))
  have hValsNd : Distinct vals := mapDistinctOfInjOn hnd hInj
  have hValsSub : ∀ v, v ∈ vals → v ∈ upto C := by
    intro v hv
    obtain ⟨i, hiMem, rfl⟩ := memMapIff.mp hv
    exact memUpto (hBound i ((memSafeIdxListIff safeB).mp hiMem).1)
  have hLenLe : vals.length ≤ (upto C).length := nodupSubsetLenLe hValsNd hValsSub
  have hSafeLe : safeCountB safeB K ≤ C := by
    rw [← lengthSafeIdxList safeB K, ← lengthMap (fun i => q (env i)) idxs, ← uptoLength C]
    exact hLenLe
  have hPart := safeAddErrCount safeB K
  refine ⟨hSafeLe, ?_⟩
  have hSum : safeCountB safeB K + errCountB safeB K ≤ C + errCountB safeB K :=
    Nat.add_le_add_right hSafeLe (errCountB safeB K)
  exact Eq.subst (motive := fun n => n ≤ C + errCountB safeB K) hPart hSum

/-- **Tightness Witness (`approxConflictTightWitness`):**
for `1 ≤ C ≤ K`, the bucketed identity map attains `safeCount = C` and `errCount = K - C`
exactly. -/
theorem approxConflictTightWitness {C K : Nat} (hC : 1 ≤ C) (hCK : C ≤ K) :
    let OK : Nat → Nat → Prop := fun e a => e = a
    let env : Nat → Nat := id
    let q : Nat → Nat := fun e => if e < C then e else 0
    let π : Nat → Nat := id
    let safeB : Nat → Bool := fun i => Nat.blt i C
    PairwiseConflicting OK env K ∧
    (∀ i, i < K → q (env i) < C) ∧
    (∀ i, i < K → (safeB i = true ↔ OK (env i) (π (q (env i))))) ∧
    safeCountB safeB K = C ∧
    errCountB safeB K = K - C := by
  intro OK env q π safeB
  have hConf : PairwiseConflicting OK env K := fun i j _ _ hne a ⟨hi, hj⟩ =>
    hne (hi.trans hj.symm)
  have hBd : ∀ i, i < K → q (env i) < C := fun i _ =>
    match Nat.decLt i C with
    | isTrue lt => by
      change (if i < C then i else 0) < C
      rw [itePos' lt]; exact lt
    | isFalse nlt => by
      change (if i < C then i else 0) < C
      rw [iteNeg' nlt]; exact hC
  have hIff : ∀ i, i < K → (safeB i = true ↔ OK (env i) (π (q (env i)))) := fun i _ => by
    constructor
    · intro hs
      have hlt : i < C := natBltTrueIff.mp hs
      change i = (if i < C then i else 0)
      rw [itePos' hlt]
    · intro hEq
      have hEq' : i = if i < C then i else 0 := hEq
      match Nat.decLt i C with
      | isTrue lt => exact natBltTrueIff.mpr lt
      | isFalse nlt =>
        rw [iteNeg' nlt] at hEq'
        rw [hEq'] at nlt
        exact absurd hC nlt
  have hSafeEq : ∀ n, safeCountB safeB n = natMin n C := by
    intro n
    induction n with
    | zero => exact (natMinEqLeft (Nat.zero_le C)).symm
    | succ k ih =>
      unfold safeCountB
      rw [ih]
      match Nat.decLt k C with
      | isTrue lt =>
        rw [itePos' (natBltTrueIff.mpr lt), natMinEqLeft (Nat.le_of_lt lt),
            natMinEqLeft lt]
      | isFalse nlt =>
        have hge : C ≤ k := Nat.ge_of_not_lt nlt
        have hne : ¬ (safeB k = true) := fun hs => nlt (natBltTrueIff.mp hs)
        rw [iteNeg' hne, Nat.add_zero, natMinEqRight hge,
            natMinEqRight (Nat.le_trans hge (Nat.le_succ k))]
  have hSC : safeCountB safeB K = C := (hSafeEq K).trans (natMinEqRight hCK)
  have hEC : errCountB safeB K = K - C := by
    have hPart := safeAddErrCount safeB K
    rw [hSC] at hPart
    exact addLeftCancel (k := C) (hPart.trans (addSubOfLe hCK).symm)
  exact ⟨hConf, hBd, hIff, hSC, hEC⟩

/-- **Rational Lower Bound (`approxConflictRationalLowerBound`):**
whenever `K ≤ C + errCount`, `errNum < errDen`, and `errCount * errDen ≤ errNum * K`,
cross-multiplication yields `(errDen - errNum) * K ≤ errDen * C`. -/
theorem approxConflictRationalLowerBound {K C errCount errNum errDen : Nat}
    (hBound : K ≤ C + errCount) (hFrac : errNum < errDen)
    (hErr : errCount * errDen ≤ errNum * K) :
    (errDen - errNum) * K ≤ errDen * C := by
  have h1 : errDen * K ≤ errDen * C + errCount * errDen := by
    calc errDen * K
        ≤ errDen * (C + errCount) := Nat.mul_le_mul_left errDen hBound
      _ = errDen * C + errDen * errCount := mulAddNat errDen C errCount
      _ = errDen * C + errCount * errDen := congrArg (errDen * C + ·) (Nat.mul_comm errDen errCount)
  have h2 : errDen * C + errCount * errDen ≤ errDen * C + errNum * K :=
    Nat.add_le_add_left hErr (errDen * C)
  have h3 : (errDen - errNum) * K + errNum * K ≤ errDen * C + errNum * K := by
    rw [natMulEqSub (Nat.le_of_lt hFrac)]
    exact Nat.le_trans h1 h2
  exact leOfAddLeAddRight (errNum * K) h3

/-- **Exact-Tracking Collapse Below `1/K` Error Rate (`approxErrZeroOfRationalBound`):**
if `errCount * errDen ≤ errNum * K` and `errNum * K < errDen`, then `errCount = 0`. -/
theorem approxErrZeroOfRationalBound {K errCount errNum errDen : Nat}
    (hErr : errCount * errDen ≤ errNum * K) (hSmall : errNum * K < errDen) :
    errCount = 0 := by
  have hLt : errCount * errDen < 1 * errDen := by
    rw [Nat.one_mul]
    exact Nat.lt_of_le_of_lt hErr hSmall
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ltOfMulLtMulRight hLt))

/-- **Exponential Conflict Variety Defeats Any Constant Error Tolerance
(`expConflictDefeatsConstApprox`):**
reusing `ConflictVarietyWall.expOvertakesLinearRatio`, for `0 < c`, `0 < q < p`, and any constant
error ratio `errNum / errDen < 1`, at explicit horizon
`t* := 2 * q * q * (errDen * u0 + errDen * r) + 1`, no policy reading `q` with capacity
`(u0 + r * t*) * q ^ t*` can keep its error fraction within `errNum / errDen`. -/
theorem expConflictDefeatsConstApprox {E A : Type}
    (c p q u0 r errNum errDen : Nat)
    (hc : 0 < c) (hq : 0 < q) (hpq : q < p) (hFrac : errNum < errDen)
    (OK : E → A → Prop) (env : Nat → E) (obs : E → Nat)
    (π : Nat → A) (safeB : Nat → Bool)
    (hConflict : PairwiseConflicting OK env (c * natPow p (2 * q * q * (errDen * u0 + errDen * r) + 1)))
    (hBound : ∀ i, i < c * natPow p (2 * q * q * (errDen * u0 + errDen * r) + 1) →
      obs (env i) <
        (u0 + r * (2 * q * q * (errDen * u0 + errDen * r) + 1)) *
          natPow q (2 * q * q * (errDen * u0 + errDen * r) + 1))
    (hSafe : ∀ i, i < c * natPow p (2 * q * q * (errDen * u0 + errDen * r) + 1) →
      safeB i = true → OK (env i) (π (obs (env i)))) :
    let tStar := 2 * q * q * (errDen * u0 + errDen * r) + 1
    let C := (u0 + r * tStar) * natPow q tStar
    let K := c * natPow p tStar
    errDen * C < (errDen - errNum) * K ∧
    errNum * K < errCountB safeB K * errDen := by
  let tStar := 2 * q * q * (errDen * u0 + errDen * r) + 1
  let C := (u0 + r * tStar) * natPow q tStar
  let K := c * natPow p tStar
  have hGapPos : 0 < errDen - errNum := subPosOfLt hFrac
  have hOvertake := expOvertakesLinearRatio
    (c := (errDen - errNum) * c) (p := p) (q := q)
    (u0 := errDen * u0) (r := errDen * r) (t := tStar)
    (Nat.mul_pos hGapPos hc) hq hpq (Nat.le_refl tStar)
  have hLHS : (errDen * u0 + errDen * r * tStar) * natPow q tStar = errDen * C := by
    calc (errDen * u0 + errDen * r * tStar) * natPow q tStar
        = (errDen * u0 + errDen * (r * tStar)) * natPow q tStar :=
            congrArg (fun z => (errDen * u0 + z) * natPow q tStar) (mulAssocNat errDen r tStar)
      _ = (errDen * (u0 + r * tStar)) * natPow q tStar :=
            congrArg (· * natPow q tStar) (mulAddNat errDen u0 (r * tStar)).symm
      _ = errDen * ((u0 + r * tStar) * natPow q tStar) := mulAssocNat errDen _ _
  have hRHS : (errDen - errNum) * c * natPow p tStar = (errDen - errNum) * K :=
    mulAssocNat (errDen - errNum) c (natPow p tStar)
  have hRatio : errDen * C < (errDen - errNum) * K := by
    rw [← hLHS, ← hRHS]
    exact hOvertake
  have hCount := (approxConflictSafeCountLe OK env obs C K π safeB hConflict hBound hSafe).2
  have hMustFail : errNum * K < errCountB safeB K * errDen :=
    match Nat.lt_or_ge (errNum * K) (errCountB safeB K * errDen) with
    | .inl lt => lt
    | .inr ge =>
      absurd (approxConflictRationalLowerBound hCount hFrac ge) (Nat.not_le_of_gt hRatio)
  exact ⟨hRatio, hMustFail⟩

/-- **Doomed Fiber or Prefix Split (`approxConflictDoomedOrSplit`):**
whenever `C < K`, some awareness bucket `b < C` either has zero safe scenarios (doomed fiber) OR
induces a literal `FiniteLog.PrefixSplit` blinding every `SoundAlarm` and refuting
`ExactPrefixCert`. -/
theorem approxConflictDoomedOrSplit {E A : Type}
    (OK : E → A → Prop) (env : Nat → E) (q : E → Nat) (C K : Nat)
    (π : Nat → A) (safeB : Nat → Bool)
    (hConflict : PairwiseConflicting OK env K)
    (hBound : ∀ i, i < K → q (env i) < C)
    (hLt : C < K)
    (hSafeIff : ∀ i, i < K → (safeB i = true ↔ OK (env i) (π (q (env i))))) :
    let prefixOf : Nat → Nat → Nat := fun _ k => q (env k)
    let D : Nat → Prop := fun k => k < K
    let Safe : Nat → Prop := fun k => OK (env k) (π (q (env k)))
    (∃ b, b < C ∧ (∃ i j, i < j ∧ j < K ∧ q (env i) = b ∧ q (env j) = b) ∧
      ∀ x, x < K → q (env x) = b → ¬ Safe x) ∨
    (PrefixSplit prefixOf D Safe 0 ∧
      (∀ alarm : Nat → Bool, SoundAlarm prefixOf D Safe 0 alarm →
        ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf 0 b) = false) ∧
      ¬ ExactPrefixCert prefixOf D Safe 0) := by
  intro prefixOf D Safe
  obtain ⟨i, j, hij, hjK, hEq, hApart, _, _, hSplitFn⟩ :=
    conflictVarietyPigeonholeWall OK env q C K hConflict hBound hLt
  have hiK : i < K := Nat.lt_trans hij hjK
  match hi : safeB i, hj : safeB j with
  | true, _ =>
    exact .inr (hSplitFn π (.inl ((hSafeIff i hiK).mp hi)))
  | false, true =>
    exact .inr (hSplitFn π (.inr ((hSafeIff j hjK).mp hj)))
  | false, false =>
    let b := q (env i)
    have hbC : b < C := hBound i hiK
    -- Check whether any safe scenario exists in bucket `b`.
    let hasSafeB : Nat → Bool := fun n =>
      (upto n).any (fun x => Nat.beq (q (env x)) b && safeB x)
    have hAnyIff : ∀ n, hasSafeB n = true ↔ ∃ x, x < n ∧ q (env x) = b ∧ safeB x = true := by
      intro n
      induction n with
      | zero => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, lt, _⟩ => absurd lt (Nat.not_lt_zero _)⟩
      | succ k ih =>
        show ((Nat.beq (q (env k)) b && safeB k) || hasSafeB k) = true ↔ _
        refine orTrueIff.trans ⟨?_, ?_⟩
        · intro h
          cases h with
          | inl hHere =>
            have ⟨heqB, hsB⟩ := andTrueIff.mp hHere
            exact ⟨k, Nat.lt_succ_self k, natBeqTrueIff.mp heqB, hsB⟩
          | inr hPrev =>
            obtain ⟨x, hx, hqx, hsx⟩ := ih.mp hPrev
            exact ⟨x, Nat.lt_succ_of_lt hx, hqx, hsx⟩
        · intro ⟨x, hx, hqx, hsx⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
          | inl lt => exact .inr (ih.mpr ⟨x, lt, hqx, hsx⟩)
          | inr eq =>
            subst x
            exact .inl (andTrueIff.mpr ⟨natBeqTrueIff.mpr hqx, hsx⟩)
    cases hFound : hasSafeB K with
    | false =>
      refine .inl ⟨b, hbC, ⟨i, j, hij, hjK, rfl, hEq.symm⟩, fun x hxK hqx hSx => ?_⟩
      have hTrue : hasSafeB K = true := (hAnyIff K).mpr ⟨x, hxK, hqx, (hSafeIff x hxK).mpr hSx⟩
      exact Bool.noConfusion (hTrue.symm.trans hFound)
    | true =>
      obtain ⟨x, hxK, hqx, hsx⟩ := (hAnyIff K).mp hFound
      have hSx : Safe x := (hSafeIff x hxK).mp hsx
      have hNotSi : ¬ Safe i := fun hSi =>
        Bool.noConfusion (((hSafeIff i hiK).mpr hSi).symm.trans hi)
      have hSplit : PrefixSplit prefixOf D Safe 0 := ⟨x, i, hxK, hiK, hqx, hSx, hNotSi⟩
      exact .inr ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
        splitRefutesExactCert hSplit⟩

/-! ### Escape Hatch 5A: Reversible Errors With Repair -/

/-- Pure numeric configuration for reversible error and repair dynamics. -/
structure RepairCfg where
  errStep    : Nat
  repairStep : Nat
  maxDamage  : Nat

/-- State of the reversible-error process (`stepMod = 0` error arrives, `stepMod = 1` repair
opportunity). -/
structure RepairState where
  stepMod : Nat
  damage  : Nat

/-- Actions during the repair phase. -/
inductive RepairAct where
  | repair
  | hold

/-- Single-constructor reversible-error transition triple. -/
def repairTriple (c : RepairCfg) : Triple RepairState RepairAct (Nat × Nat) where
  proc :=
    { step := fun s a s' =>
        match s.stepMod with
        | 0 => s'.stepMod = 1 ∧ s'.damage = s.damage + c.errStep
        | _ => s'.stepMod = 0 ∧
            s'.damage = match a with
              | .repair => s.damage - c.repairStep
              | .hold   => s.damage }
  window := fun s => (s.stepMod, s.damage)
  guard  := fun s => s.damage ≤ c.maxDamage

/-- **Escape Hatch 5A (`reversibleRepairPreservesCanKeep`):**
1. When `0 < c.errStep ≤ c.repairStep` and `c.errStep ≤ c.maxDamage`, `OneOperator.CanKeep` holds
   at `⟨0, 0⟩` with a concrete two-step `Trace` witness `damage : 0 → c.errStep → 0`.
2. **Single-field flip (`repairStep := c.errStep - 1`):** breaks `OneOperator.CanKeep` at `⟨0, 0⟩`
   on the exact same constructor `repairTriple`. -/
theorem reversibleRepairPreservesCanKeep (c : RepairCfg)
    (hErrPos : 0 < c.errStep) (hRep : c.errStep ≤ c.repairStep) (hMax : c.errStep ≤ c.maxDamage) :
    CanKeep (repairTriple c) ⟨0, 0⟩ ∧
    Trace (repairTriple c).proc ⟨0, 0⟩ [.hold, .repair] ⟨0, 0⟩ ∧
    (∃ m : RepairState,
      (repairTriple c).proc.step ⟨0, 0⟩ .hold m ∧
      (repairTriple c).proc.step m .repair ⟨0, 0⟩ ∧
      m.damage = c.errStep ∧
      m ≠ ⟨0, 0⟩) ∧
    (let badCfg : RepairCfg := { c with repairStep := c.errStep - 1 }
     ¬ CanKeep (repairTriple badCfg) ⟨0, 0⟩) := by
  let K : RepairState → Prop := fun s =>
    (s.stepMod = 0 ∧ s.damage = 0) ∨ (s.stepMod = 1 ∧ s.damage ≤ c.errStep)
  have hKeep : CanKeep (repairTriple c) ⟨0, 0⟩ := by
    refine (canKeepIff (repairTriple c) ⟨0, 0⟩).mpr ⟨K, .inl ⟨rfl, rfl⟩, fun r hr => ?_⟩
    refine ⟨.repair, fun x hWin => ?_⟩
    have hModEq : r.stepMod = x.stepMod := congrArg Prod.fst hWin
    have hDamEq : r.damage = x.damage := congrArg Prod.snd hWin
    cases hr with
    | inl h0 =>
      have hxMod : x.stepMod = 0 := hModEq.symm.trans h0.1
      have hxDam : x.damage = 0 := hDamEq.symm.trans h0.2
      have hG : x.damage ≤ c.maxDamage := hxDam ▸ Nat.zero_le _
      have hEn : Enabled (repairTriple c).proc x .repair :=
        ⟨⟨1, c.errStep⟩, by
          show (match x.stepMod with
            | 0 => (1 : Nat) = 1 ∧ c.errStep = x.damage + c.errStep
            | _ => _)
          rw [hxMod, hxDam, Nat.zero_add]; exact ⟨rfl, rfl⟩⟩
      refine ⟨hG, hEn, fun s' hs' => ?_⟩
      change (match x.stepMod with
        | 0 => s'.stepMod = 1 ∧ s'.damage = x.damage + c.errStep
        | _ => _) at hs'
      rw [hxMod, hxDam, Nat.zero_add] at hs'
      exact .inr ⟨hs'.1, Nat.le_of_eq hs'.2⟩
    | inr h1 =>
      have hxMod : x.stepMod = 1 := hModEq.symm.trans h1.1
      have hxDam : x.damage ≤ c.errStep := hDamEq ▸ h1.2
      have hG : x.damage ≤ c.maxDamage := Nat.le_trans hxDam hMax
      have hEn : Enabled (repairTriple c).proc x .repair :=
        ⟨⟨0, x.damage - c.repairStep⟩, by
          show (match x.stepMod with
            | 0 => _
            | _ => (0 : Nat) = 0 ∧ x.damage - c.repairStep = x.damage - c.repairStep)
          rw [hxMod]; exact ⟨rfl, rfl⟩⟩
      refine ⟨hG, hEn, fun s' hs' => ?_⟩
      change (match x.stepMod with
        | 0 => _
        | _ => s'.stepMod = 0 ∧ s'.damage = x.damage - c.repairStep) at hs'
      rw [hxMod] at hs'
      have hZero : s'.damage = 0 :=
        hs'.2.trans (subEqZeroOfLe (Nat.le_trans hxDam hRep))
      exact .inl ⟨hs'.1, hZero⟩
  let hMid : RepairState := ⟨1, c.errStep⟩
  have hS1 : (repairTriple c).proc.step ⟨0, 0⟩ .hold hMid := ⟨rfl, (Nat.zero_add c.errStep).symm⟩
  have hS2 : (repairTriple c).proc.step hMid .repair ⟨0, 0⟩ :=
    ⟨rfl, (subEqZeroOfLe hRep).symm⟩
  have hTrace : Trace (repairTriple c).proc ⟨0, 0⟩ [.hold, .repair] ⟨0, 0⟩ :=
    .cons hS1 (.cons hS2 (.nil _))
  have hNe : hMid ≠ ⟨0, 0⟩ := fun hEq =>
    Nat.noConfusion (congrArg RepairState.stepMod hEq)
  have hBreak :
      let badCfg : RepairCfg := { c with repairStep := c.errStep - 1 }
      ¬ CanKeep (repairTriple badCfg) ⟨0, 0⟩ := by
    intro badCfg h0
    have hBoundAll : ∀ (k d : Nat), CanKeep (repairTriple badCfg) ⟨0, d⟩ → d + k ≤ badCfg.maxDamage := by
      intro k
      induction k with
      | zero =>
        intro d hKd
        obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (repairTriple badCfg)) ⟨0, d⟩).mp hKd
        exact (ok ⟨0, d⟩ rfl).1
      | succ k ih =>
        intro d hKd
        obtain ⟨_, ok0⟩ := (gfpFixed (chooseOpMono (repairTriple badCfg)) ⟨0, d⟩).mp hKd
        let m : RepairState := ⟨1, d + c.errStep⟩
        have hKm : CanKeep (repairTriple badCfg) m := (ok0 ⟨0, d⟩ rfl).2.2 m ⟨rfl, rfl⟩
        obtain ⟨a1, ok1⟩ := (gfpFixed (chooseOpMono (repairTriple badCfg)) m).mp hKm
        let d' := match a1 with
          | .repair => (d + c.errStep) - (c.errStep - 1)
          | .hold   => d + c.errStep
        have hKd' : CanKeep (repairTriple badCfg) ⟨0, d'⟩ :=
          (ok1 m rfl).2.2 ⟨0, d'⟩ ⟨rfl, rfl⟩
        have hGe : d + 1 ≤ d' := by
          cases a1 with
          | repair =>
            have hSub : c.errStep = 1 + (c.errStep - 1) := by
              have h := addSubOfLe (show 1 ≤ c.errStep from hErrPos)
              exact h.symm
            have hEq : (d + c.errStep) - (c.errStep - 1) = d + 1 := by
              calc (d + c.errStep) - (c.errStep - 1)
                  = (d + 1 + (c.errStep - 1)) - (c.errStep - 1) := by
                      rw [Nat.add_assoc, ← hSub]
                _ = d + 1 := addSubCancel (d + 1) (c.errStep - 1)
            exact Nat.le_of_eq hEq.symm
          | hold => exact Nat.add_le_add_left hErrPos d
        have hIH := ih d' hKd'
        calc d + (k + 1)
            = (d + 1) + k := by rw [Nat.add_assoc, Nat.add_comm k 1]
          _ ≤ d' + k := Nat.add_le_add_right hGe k
          _ ≤ badCfg.maxDamage := hIH
    have hBad : 0 + (badCfg.maxDamage + 1) ≤ badCfg.maxDamage :=
      hBoundAll (badCfg.maxDamage + 1) 0 h0
    rw [Nat.zero_add] at hBad
    exact Nat.not_succ_le_self badCfg.maxDamage hBad
  exact ⟨hKeep, hTrace, ⟨hMid, hS1, hS2, rfl, hNe⟩, hBreak⟩

/-! ### Discrete Absorbing Tail Bound (pure `Nat` rational cross-multiplication) -/

/-- Exact product of survival numerators `∏_{t < T} (eDen t - eNum t)`. -/
def survNumProd (eNum eDen : Nat → Nat) : Nat → Nat
  | 0     => 1
  | T + 1 => survNumProd eNum eDen T * (eDen T - eNum T)

/-- Exact product of denominators `∏_{t < T} eDen t`. -/
def survDenProd (eDen : Nat → Nat) : Nat → Nat
  | 0     => 1
  | T + 1 => survDenProd eDen T * eDen T

/-- Exact product of boosted numerators `∏_{t < T} (eDen t + eNum t)`. -/
def boostNumProd (eNum eDen : Nat → Nat) : Nat → Nat
  | 0     => 1
  | T + 1 => boostNumProd eNum eDen T * (eDen T + eNum T)

/-- Cross-multiplied numerator of `∑_{t < T} (eNum t / eDen t)` over common denominator
`survDenProd eDen T`. -/
def errSumNum (eNum eDen : Nat → Nat) : Nat → Nat
  | 0     => 0
  | T + 1 => errSumNum eNum eDen T * eDen T + survDenProd eDen T * eNum T

private theorem natDiffSqLe {e d : Nat} (h : e ≤ d) :
    (d - e) * (d + e) ≤ d * d := by
  have hL : (d - e) * (d + e) = (d - e) * d + (d - e) * e := mulAddNat (d - e) d e
  have hR : d * d = (d - e) * d + e * d := (natMulEqSub h).symm
  rw [hL, hR]
  exact Nat.add_le_add_left (by
    rw [Nat.mul_comm e d]
    exact Nat.mul_le_mul_right e (Nat.sub_le d e)) ((d - e) * d)

private theorem survTimesBoostLe (eNum eDen : Nat → Nat) (T : Nat)
    (hLe : ∀ t, t < T → eNum t ≤ eDen t) :
    survNumProd eNum eDen T * boostNumProd eNum eDen T ≤
      survDenProd eDen T * survDenProd eDen T := by
  induction T with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    have ih' := ih (fun t ht => hLe t (Nat.lt_succ_of_lt ht))
    have hStep := natDiffSqLe (hLe k (Nat.lt_succ_self k))
    show (survNumProd eNum eDen k * (eDen k - eNum k)) *
        (boostNumProd eNum eDen k * (eDen k + eNum k)) ≤
      (survDenProd eDen k * eDen k) * (survDenProd eDen k * eDen k)
    rw [mulMulMulComm (survNumProd eNum eDen k) (eDen k - eNum k)
          (boostNumProd eNum eDen k) (eDen k + eNum k),
        mulMulMulComm (survDenProd eDen k) (eDen k)
          (survDenProd eDen k) (eDen k)]
    exact Nat.mul_le_mul ih' hStep

private theorem bernoulliBoostGe (eNum eDen : Nat → Nat) :
    ∀ T : Nat, survDenProd eDen T + errSumNum eNum eDen T ≤ boostNumProd eNum eDen T
  | 0 => Nat.le_refl 1
  | k + 1 => by
    have ih := bernoulliBoostGe eNum eDen k
    have hMul := Nat.mul_le_mul_right (eDen k + eNum k) ih
    have hExpand :
        (survDenProd eDen k + errSumNum eNum eDen k) * (eDen k + eNum k) =
          (survDenProd eDen k * eDen k +
            (errSumNum eNum eDen k * eDen k + survDenProd eDen k * eNum k)) +
            errSumNum eNum eDen k * eNum k := by
      calc (survDenProd eDen k + errSumNum eNum eDen k) * (eDen k + eNum k)
          = survDenProd eDen k * (eDen k + eNum k) +
              errSumNum eNum eDen k * (eDen k + eNum k) := addMulSplit _ _ _
        _ = (survDenProd eDen k * eDen k + survDenProd eDen k * eNum k) +
              (errSumNum eNum eDen k * eDen k + errSumNum eNum eDen k * eNum k) := by
              rw [mulAddNat, mulAddNat]
        _ = (survDenProd eDen k * eDen k +
              (errSumNum eNum eDen k * eDen k + survDenProd eDen k * eNum k)) +
              errSumNum eNum eDen k * eNum k := by
              let a := survDenProd eDen k * eDen k
              let b := survDenProd eDen k * eNum k
              let c := errSumNum eNum eDen k * eDen k
              let d := errSumNum eNum eDen k * eNum k
              show (a + b) + (c + d) = (a + (c + b)) + d
              calc (a + b) + (c + d)
                  = a + (b + (c + d)) := Nat.add_assoc a b (c + d)
                _ = a + ((b + c) + d) := by rw [Nat.add_assoc b c d]
                _ = a + ((c + b) + d) := by rw [Nat.add_comm b c]
                _ = (a + (c + b)) + d := (Nat.add_assoc a (c + b) d).symm
    exact Nat.le_trans (Nat.le_add_right _ (errSumNum eNum eDen k * eNum k))
      (hExpand ▸ hMul)

private theorem survDenProdPos (eDen : Nat → Nat) :
    ∀ T : Nat, (∀ t, t < T → 0 < eDen t) → 0 < survDenProd eDen T
  | 0, _ => Nat.succ_pos 0
  | k + 1, hPos => Nat.mul_pos
      (survDenProdPos eDen k (fun t ht => hPos t (Nat.lt_succ_of_lt ht)))
      (hPos k (Nat.lt_succ_self k))

/-- **Discrete Absorbing Tail Bound (`absorbingSurvivalBoundsSumErr`):**
using `(d_t - e_t)(d_t + e_t) ≤ d_t²` and Bernoulli over `Nat`, if the `T`-step survival
probability `∏(1 - e_t/d_t)` is at least `1 - dNum/dDen` (`dNum < dDen`), then the sum of error
rates satisfies `∑(e_t/d_t) ≤ dNum / (dDen - dNum)` in exact cross-multiplied form:
`(dDen - dNum) * errSumNum eNum eDen T ≤ dNum * survDenProd eDen T`. -/
theorem absorbingSurvivalBoundsSumErr (eNum eDen : Nat → Nat) (T dNum dDen : Nat)
    (hDenPos : ∀ t, t < T → 0 < eDen t)
    (hLe : ∀ t, t < T → eNum t ≤ eDen t)
    (hDelta : dNum < dDen)
    (hSurv : (dDen - dNum) * survDenProd eDen T ≤ dDen * survNumProd eNum eDen T) :
    (dDen - dNum) * errSumNum eNum eDen T ≤ dNum * survDenProd eDen T := by
  let S := survDenProd eDen T
  let N := survNumProd eNum eDen T
  let E := errSumNum eNum eDen T
  have hSPos : 0 < S := survDenProdPos eDen T hDenPos
  have hProd : N * (S + E) ≤ S * S :=
    Nat.le_trans (Nat.mul_le_mul_left N (bernoulliBoostGe eNum eDen T))
      (survTimesBoostLe eNum eDen T hLe)
  have hScaled : S * ((dDen - dNum) * (S + E)) ≤ S * (dDen * S) := by
    calc S * ((dDen - dNum) * (S + E))
        = ((dDen - dNum) * S) * (S + E) := by
            rw [← mulAssocNat, Nat.mul_comm S (dDen - dNum)]
      _ ≤ (dDen * N) * (S + E) := Nat.mul_le_mul_right (S + E) hSurv
      _ = dDen * (N * (S + E)) := mulAssocNat dDen N (S + E)
      _ ≤ dDen * (S * S) := Nat.mul_le_mul_left dDen hProd
      _ = S * (dDen * S) := mulTurn dDen S S
  have hCancel : (dDen - dNum) * (S + E) ≤ dDen * S :=
    match Nat.lt_or_ge (dDen * S) ((dDen - dNum) * (S + E)) with
    | .inr ge => ge
    | .inl lt => absurd (Nat.mul_lt_mul_of_pos_left lt hSPos) (Nat.not_lt_of_le hScaled)
  have hExpandL : (dDen - dNum) * (S + E) = (dDen - dNum) * S + (dDen - dNum) * E :=
    mulAddNat (dDen - dNum) S E
  have hExpandR : dDen * S = (dDen - dNum) * S + dNum * S := (natMulEqSub (Nat.le_of_lt hDelta)).symm
  rw [hExpandL, hExpandR] at hCancel
  exact leOfAddLeAddLeft hCancel

private theorem errSumConst (e d : Nat) :
    ∀ T : Nat, errSumNum (fun _ => e) (fun _ => d) T = T * e * natPow d (T - 1)
  | 0 => by
    show 0 = 0 * e * natPow d 0
    rw [Nat.zero_mul, Nat.zero_mul]
  | 1 => by
    show 0 * d + 1 * e = 1 * e * 1
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.mul_one]
  | k + 2 => by
    have ih := errSumConst e d (k + 1)
    have hDenEq : ∀ n, survDenProd (fun _ => d) n = natPow d n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ihm =>
        show survDenProd (fun _ => d) m * d = d * natPow d m
        rw [ihm, Nat.mul_comm]
    show errSumNum (fun _ => e) (fun _ => d) (k + 1) * d + survDenProd (fun _ => d) (k + 1) * e =
      (k + 2) * e * natPow d (k + 1)
    rw [ih, hDenEq (k + 1)]
    have hSub : (k + 1) - 1 = k := addSubCancel k 1
    rw [hSub]
    calc (k + 1) * e * natPow d k * d + natPow d (k + 1) * e
        = (k + 1) * e * (natPow d k * d) + e * natPow d (k + 1) := by
            rw [mulAssocNat ((k + 1) * e) (natPow d k) d,
                Nat.mul_comm (natPow d (k + 1)) e]
      _ = (k + 1) * e * natPow d (k + 1) + 1 * e * natPow d (k + 1) := by
            rw [Nat.mul_comm (natPow d k) d, Nat.one_mul]
            rfl
      _ = ((k + 1) * e + 1 * e) * natPow d (k + 1) := (addMulSplit _ _ _).symm
      _ = (k + 2) * e * natPow d (k + 1) := by
            rw [← addMulSplit (k + 1) 1 e]

/-- **Constant Absorbing Error Collapses in Finite Steps
(`constAbsorbingErrCollapsesInFiniteSteps`):**
for any constant positive error rate `0 < eNum ≤ eDen` and survival target `1 - dNum / dDen`
(`dNum < dDen`), at explicit horizon `T* := dNum * eDen + 1`, survival drops strictly below
`1 - dNum / dDen`: `dDen * (eDen - eNum)^T* < (dDen - dNum) * eDen^T*`. -/
theorem constAbsorbingErrCollapsesInFiniteSteps {eNum eDen dNum dDen : Nat}
    (hePos : 0 < eNum) (heLe : eNum ≤ eDen) (hDelta : dNum < dDen) :
    let T := dNum * eDen + 1
    dDen * survNumProd (fun _ => eNum) (fun _ => eDen) T <
      (dDen - dNum) * survDenProd (fun _ => eDen) T := by
  intro T
  have hdPos : 0 < eDen := Nat.lt_of_lt_of_le hePos heLe
  have hGapPos : 0 < dDen - dNum := subPosOfLt hDelta
  have hDenEq : survDenProd (fun _ => eDen) T = eDen * natPow eDen (T - 1) := by
    have hDenAll : ∀ n, survDenProd (fun _ => eDen) n = natPow eDen n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ihm =>
        show survDenProd (fun _ => eDen) m * eDen = eDen * natPow eDen m
        rw [ihm, Nat.mul_comm]
    rw [hDenAll T]
    change eDen * natPow eDen (dNum * eDen) = eDen * natPow eDen (dNum * eDen)
    rfl
  cases Nat.lt_or_ge
      (dDen * survNumProd (fun _ => eNum) (fun _ => eDen) T)
      ((dDen - dNum) * survDenProd (fun _ => eDen) T) with
  | inl lt => exact lt
  | inr ge =>
    have hSum := absorbingSurvivalBoundsSumErr (fun _ => eNum) (fun _ => eDen) T dNum dDen
      (fun _ _ => hdPos) (fun _ _ => heLe) hDelta ge
    rw [errSumConst eNum eDen T, hDenEq] at hSum
    have hPowPos : 0 < natPow eDen (T - 1) := natPowPos hdPos (T - 1)
    have hL : (dDen - dNum) * (T * eNum * natPow eDen (T - 1)) =
        ((dDen - dNum) * (T * eNum)) * natPow eDen (T - 1) :=
      (mulAssocNat (dDen - dNum) (T * eNum) _).symm
    have hR : dNum * (eDen * natPow eDen (T - 1)) = (dNum * eDen) * natPow eDen (T - 1) :=
      (mulAssocNat dNum eDen _).symm
    rw [hL, hR] at hSum
    have hCoef : (dDen - dNum) * (T * eNum) ≤ dNum * eDen :=
      match Nat.lt_or_ge (dNum * eDen) ((dDen - dNum) * (T * eNum)) with
      | .inr g => g
      | .inl lt => absurd (Nat.mul_lt_mul_of_pos_right lt hPowPos) (Nat.not_lt_of_le hSum)
    have hBig : dNum * eDen < (dDen - dNum) * (T * eNum) := by
      have h1 : dNum * eDen < T := Nat.lt_succ_self (dNum * eDen)
      have h2 : T ≤ T * eNum := by
        calc T = T * 1 := (Nat.mul_one T).symm
          _ ≤ T * eNum := Nat.mul_le_mul_left T hePos
      have h3 : T * eNum ≤ (dDen - dNum) * (T * eNum) := by
        calc T * eNum = 1 * (T * eNum) := (Nat.one_mul _).symm
          _ ≤ (dDen - dNum) * (T * eNum) := Nat.mul_le_mul_right _ hGapPos
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
    exact absurd hBig (Nat.not_lt_of_le hCoef)

/-! ## Part B: Endogenous A+B+C Coupling (Single Constructor, No Mechanism Flags) -/

/-- Ten-field pure numeric configuration for the endogenous awareness-reserve coupling. -/
structure CoupledCfg where
  gNum          : Nat
  gDen          : Nat
  addBits       : Nat
  satBits       : Nat
  baseBitCost   : Nat
  ctxOverhead   : Nat
  regen         : Nat
  lagDrain      : Nat
  fallbackDrain : Nat
  floor         : Nat

/-- Marginal cost of adding one awareness bit when the observer currently holds `b` bits. -/
def bitStepCost (c : CoupledCfg) (b : Nat) : Nat :=
  c.baseBitCost + c.ctxOverhead * b

/-- Cumulative cost of expanding awareness from `b` bits to `b + m` bits. -/
def multiBitCost (c : CoupledCfg) (b : Nat) : Nat → Nat
  | 0     => 0
  | m + 1 => bitStepCost c b + multiBitCost c (b + 1) m

theorem multiBitCostAdd (c : CoupledCfg) (b : Nat) :
    ∀ m₁ m₂ : Nat, multiBitCost c b (m₁ + m₂) =
      multiBitCost c b m₁ + multiBitCost c (b + m₁) m₂
  | 0, m₂ => by
    rw [Nat.zero_add, Nat.add_zero]
    exact (Nat.zero_add _).symm
  | m₁ + 1, m₂ => by
    have hEq : (m₁ + 1) + m₂ = (m₁ + m₂) + 1 := Nat.succ_add m₁ m₂
    rw [hEq]
    show bitStepCost c b + multiBitCost c (b + 1) (m₁ + m₂) =
      (bitStepCost c b + multiBitCost c (b + 1) m₁) + multiBitCost c (b + (m₁ + 1)) m₂
    rw [multiBitCostAdd c (b + 1) m₁ m₂, ← Nat.add_assoc]
    have hShift : b + 1 + m₁ = b + (m₁ + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 m₁]
    rw [hShift]

theorem multiBitCostQuadLower (c : CoupledCfg) (b : Nat) :
    ∀ m : Nat, c.ctxOverhead * (b * m + natChoose2 m) ≤ multiBitCost c b m
  | 0 => by
    show c.ctxOverhead * (b * 0 + 0) ≤ 0
    rw [Nat.mul_zero, Nat.add_zero, Nat.mul_zero]
    exact Nat.le_refl 0
  | m + 1 => by
    have ih := multiBitCostQuadLower c (b + 1) m
    have hStep : c.ctxOverhead * b ≤ bitStepCost c b := Nat.le_add_left _ _
    have hSum : c.ctxOverhead * b + c.ctxOverhead * ((b + 1) * m + natChoose2 m) ≤
        bitStepCost c b + multiBitCost c (b + 1) m :=
      Nat.add_le_add hStep ih
    have hEq : b + ((b + 1) * m + natChoose2 m) = b * (m + 1) + natChoose2 (m + 1) := by
      have h1 : (b + 1) * m = b * m + m := by rw [addMulSplit, Nat.one_mul]
      rw [h1]
      show b + (b * m + m + natChoose2 m) = (b * m + b) + (natChoose2 m + m)
      calc b + (b * m + m + natChoose2 m)
          = (b * m + m + natChoose2 m) + b := Nat.add_comm _ _
        _ = (b * m + natChoose2 m + m) + b := by
            rw [Nat.add_assoc (b * m) m (natChoose2 m),
                Nat.add_comm m (natChoose2 m),
                ← Nat.add_assoc (b * m)]
        _ = b * m + (natChoose2 m + m) + b := by rw [Nat.add_assoc (b * m)]
        _ = b * m + (b + (natChoose2 m + m)) := by
            rw [Nat.add_assoc (b * m), Nat.add_comm (natChoose2 m + m) b]
        _ = (b * m + b) + (natChoose2 m + m) := (Nat.add_assoc _ _ _).symm
    rw [← mulAddNat, hEq] at hSum
    exact hSum

/-- State of the endogenous coupled process (`varNum / varDen` is the exact rational variety
exponent). -/
structure CoupledState where
  varNum  : Nat
  varDen  : Nat
  denPos  : 0 < varDen
  bits    : Nat
  envId   : Nat
  reserve : Nat

/-- Effective conflict bit count `min(⌊varNum / varDen⌋, satBits)`. -/
def conflictBits (c : CoupledCfg) (s : CoupledState) : Nat :=
  natMin (s.varNum / s.varDen) c.satBits

/-- Number of pairwise action-conflicting environmental scenarios `2 ^ conflictBits`. -/
def varietyCount (c : CoupledCfg) (s : CoupledState) : Nat :=
  natPow 2 (conflictBits c s)

/-- Number of distinguishable awareness buckets `2 ^ bits`. -/
def awarenessCap (s : CoupledState) : Nat :=
  natPow 2 s.bits

/-- Actions: expand awareness by `newBits` and guess `envId`, or take coarse fallback. -/
inductive CoupledAct where
  | track (newBits guess : Nat)
  | fallback

/-- Action availability (never inspects `s.envId`). -/
def stepEnabled (c : CoupledCfg) (s : CoupledState) : CoupledAct → Prop
  | .track newBits _ => c.floor + multiBitCost c s.bits newBits ≤ s.reserve + c.regen
  | .fallback        => True

/-- Reserve drain (mismatch penalty depends solely on `guess = s.envId`, no lag flag). -/
def coupledDrain (c : CoupledCfg) (s : CoupledState) : CoupledAct → Nat
  | .track newBits guess =>
      multiBitCost c s.bits newBits + (if guess = s.envId then 0 else c.lagDrain)
  | .fallback =>
      c.fallbackDrain

/-- Exact rational numerator update `gNum * varNum + addBits * (gDen * varDen)`. -/
def nextVarNum (c : CoupledCfg) (s : CoupledState) : Nat :=
  c.gNum * s.varNum + c.addBits * (c.gDen * s.varDen)

/-- Exact rational denominator update `gDen * varDen`. -/
def nextVarDen (c : CoupledCfg) (s : CoupledState) : Nat :=
  c.gDen * s.varDen

/-- Bit count update under action `a`. -/
def nextBits (s : CoupledState) : CoupledAct → Nat
  | .track newBits _ => s.bits + newBits
  | .fallback        => s.bits

/-- Single-constructor endogenous transition process. -/
def coupledProcess (c : CoupledCfg) : Process CoupledState CoupledAct where
  step s a s' :=
    stepEnabled c s a ∧
    s'.varNum = nextVarNum c s ∧
    s'.varDen = nextVarDen c s ∧
    s'.bits = nextBits s a ∧
    s'.reserve = s.reserve + c.regen - coupledDrain c s a

/-- Partial-information window exposing ONLY `(varNum, varDen, bits, reserve, envId % awarenessCap)`. -/
def coupledWindow (s : CoupledState) : Nat × Nat × Nat × Nat × Nat :=
  (s.varNum, s.varDen, s.bits, s.reserve, s.envId % awarenessCap s)

/-- Admissible state subtype enforcing `envId < varietyCount c s`. -/
abbrev AdmissibleCoupled (c : CoupledCfg) :=
  { s : CoupledState // s.envId < varietyCount c s }

/-- Single-constructor `OneOperator.Triple` under the partial-information window. -/
def coupledTriple (c : CoupledCfg) :
    Triple (AdmissibleCoupled c) CoupledAct (Nat × Nat × Nat × Nat × Nat) where
  proc   := { step := fun s a s' => (coupledProcess c).step s.1 a s'.1 }
  window := fun s => coupledWindow s.1
  guard  := fun s => c.floor ≤ s.1.reserve

/-- Identical dynamics under the omniscient window `id` (exposes full `CoupledState`). -/
def coupledOmniscientTriple (c : CoupledCfg) :
    Triple (AdmissibleCoupled c) CoupledAct CoupledState where
  proc   := { step := fun s a s' => (coupledProcess c).step s.1 a s'.1 }
  window := fun s => s.1
  guard  := fun s => c.floor ≤ s.1.reserve

private theorem oneStepTelescope (c : CoupledCfg) {s s' : CoupledState} {a : CoupledAct}
    (hs : (coupledProcess c).step s a s') :
    s.bits ≤ s'.bits ∧
    s'.reserve + multiBitCost c s.bits (s'.bits - s.bits) ≤ s.reserve + c.regen := by
  obtain ⟨hEn, _, _, hBits, hRes⟩ := hs
  cases a with
  | track m guess =>
    have hGe : s.bits ≤ s'.bits := hBits ▸ Nat.le_add_right s.bits m
    have hSub : s'.bits - s.bits = m := by
      rw [hBits]
      exact addSubCancelLeft s.bits m
    have hCostLe : multiBitCost c s.bits m ≤ s.reserve + c.regen :=
      leOfAddLeLeft hEn
    have hResLe : s'.reserve ≤ (s.reserve + c.regen) - multiBitCost c s.bits m := by
      rw [hRes]
      exact subAntitone (s.reserve + c.regen) (Nat.le_add_right _ _)
    refine ⟨hGe, ?_⟩
    rw [hSub]
    calc s'.reserve + multiBitCost c s.bits m
        ≤ ((s.reserve + c.regen) - multiBitCost c s.bits m) + multiBitCost c s.bits m :=
            Nat.add_le_add_right hResLe _
      _ = s.reserve + c.regen := subAddCancel hCostLe
  | fallback =>
    have hEq : s'.bits = s.bits := hBits
    have hSub : s'.bits - s.bits = 0 := by rw [hEq, Nat.sub_self]
    refine ⟨Nat.le_of_eq hEq.symm, ?_⟩
    rw [hSub]
    change s'.reserve + 0 ≤ s.reserve + c.regen
    rw [Nat.add_zero, hRes]
    exact Nat.sub_le _ _

/-- **Telescoping Bit-Spend Budget (`totalBitSpendTelescopes`):**
along any valid `t`-step trace of `coupledProcess c` (against arbitrary saving schedules and
arbitrary drain values), `s'.reserve + multiBitCost c s₀.bits (s'.bits - s₀.bits) ≤ s₀.reserve + t * c.regen`.
When `c.ctxOverhead ≥ 1`, this yields the unconditional quadratic bound
`m * (m - 1) ≤ 2 * (s₀.reserve + t * c.regen)` where `m := s'.bits - s₀.bits`. -/
theorem totalBitSpendTelescopes (c : CoupledCfg) :
    ∀ {s₀ s' : CoupledState} {as : List CoupledAct},
      Trace (coupledProcess c) s₀ as s' →
      s₀.bits ≤ s'.bits ∧
      s'.reserve + multiBitCost c s₀.bits (s'.bits - s₀.bits) ≤
        s₀.reserve + as.length * c.regen ∧
      (1 ≤ c.ctxOverhead →
        (s'.bits - s₀.bits) * ((s'.bits - s₀.bits) - 1) ≤
          2 * (s₀.reserve + as.length * c.regen)) := by
  intro s₀ s' as tr
  have hMain : s₀.bits ≤ s'.bits ∧
      s'.reserve + multiBitCost c s₀.bits (s'.bits - s₀.bits) ≤
        s₀.reserve + as.length * c.regen := by
    induction tr with
    | nil s =>
      refine ⟨Nat.le_refl _, ?_⟩
      rw [Nat.sub_self]
      change s.reserve + 0 ≤ s.reserve + 0 * c.regen
      rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl _
    | cons hs rest ih =>
      rename_i s1 m t1 a ws
      have ⟨h1Ge, h1Tel⟩ := oneStepTelescope c hs
      have ⟨h2Ge, h2Tel⟩ := ih
      refine ⟨Nat.le_trans h1Ge h2Ge, ?_⟩
      have hSplit : t1.bits - s1.bits = (m.bits - s1.bits) + (t1.bits - m.bits) := by
        rw [Nat.add_comm]
        exact (subSubCancelMono h1Ge h2Ge).symm
      have hCostSplit :
          multiBitCost c s1.bits (t1.bits - s1.bits) =
            multiBitCost c s1.bits (m.bits - s1.bits) +
              multiBitCost c m.bits (t1.bits - m.bits) := by
        rw [hSplit, multiBitCostAdd, addSubOfLe h1Ge]
      rw [hCostSplit]
      calc t1.reserve + (multiBitCost c s1.bits (m.bits - s1.bits) +
              multiBitCost c m.bits (t1.bits - m.bits))
          = (t1.reserve + multiBitCost c m.bits (t1.bits - m.bits)) +
              multiBitCost c s1.bits (m.bits - s1.bits) := by
              rw [Nat.add_assoc, Nat.add_comm (multiBitCost c s1.bits _), ← Nat.add_assoc]
        _ ≤ (m.reserve + ws.length * c.regen) +
              multiBitCost c s1.bits (m.bits - s1.bits) :=
              Nat.add_le_add_right h2Tel _
        _ = (m.reserve + multiBitCost c s1.bits (m.bits - s1.bits)) +
              ws.length * c.regen := Nat.add_right_comm _ _ _
        _ ≤ (s1.reserve + c.regen) + ws.length * c.regen := Nat.add_le_add_right h1Tel _
        _ = s1.reserve + (ws.length + 1) * c.regen := by
              rw [Nat.add_assoc, Nat.add_comm c.regen _, Nat.succ_mul]
  refine ⟨hMain.1, hMain.2, fun hOver => ?_⟩
  let m := s'.bits - s₀.bits
  have hQ : natChoose2 m ≤ multiBitCost c s₀.bits m := by
    have h1 : 1 * (s₀.bits * m + natChoose2 m) ≤ c.ctxOverhead * (s₀.bits * m + natChoose2 m) :=
      Nat.mul_le_mul_right _ hOver
    have h2 : natChoose2 m ≤ s₀.bits * m + natChoose2 m := Nat.le_add_left _ _
    exact Nat.le_trans h2 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.le_trans h1 (multiBitCostQuadLower c s₀.bits m)))
  have hSpend : multiBitCost c s₀.bits m ≤ s₀.reserve + as.length * c.regen :=
    leOfAddLeLeft hMain.2
  rw [← twoMulChoose2 m]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans hQ hSpend)

/-- Linear conflict-bit evolution along traces when `gNum = gDen = 1`. -/
theorem traceLinearVarRatio (c : CoupledCfg) (hNum : c.gNum = 1) (hDen : c.gDen = 1) :
    ∀ {s₀ s' : CoupledState} {as : List CoupledAct},
      Trace (coupledProcess c) s₀ as s' →
      s'.varDen = s₀.varDen ∧
      s'.varNum = s₀.varNum + as.length * (c.addBits * s₀.varDen) ∧
      s'.varNum / s'.varDen = s₀.varNum / s₀.varDen + c.addBits * as.length := by
  intro s₀ s' as tr
  have hMain : s'.varDen = s₀.varDen ∧
      s'.varNum = s₀.varNum + as.length * (c.addBits * s₀.varDen) := by
    induction tr with
    | nil s =>
      refine ⟨rfl, ?_⟩
      change s.varNum = s.varNum + 0 * (c.addBits * s.varDen)
      rw [Nat.zero_mul, Nat.add_zero]
    | cons hs rest ih =>
      rename_i s1 m t1 a ws
      have hmDen : m.varDen = s1.varDen := by
        rw [hs.2.2.1]
        show c.gDen * s1.varDen = s1.varDen
        rw [hDen, Nat.one_mul]
      have hmNum : m.varNum = s1.varNum + c.addBits * s1.varDen := by
        rw [hs.2.1]
        show c.gNum * s1.varNum + c.addBits * (c.gDen * s1.varDen) = s1.varNum + c.addBits * s1.varDen
        rw [hNum, hDen, Nat.one_mul, Nat.one_mul]
      refine ⟨ih.1.trans hmDen, ?_⟩
      rw [ih.2, hmDen, hmNum, Nat.add_assoc]
      apply congrArg (s1.varNum + ·)
      change c.addBits * s1.varDen + ws.length * (c.addBits * s1.varDen) =
        (ws.length + 1) * (c.addBits * s1.varDen)
      rw [Nat.add_comm (c.addBits * s1.varDen), Nat.succ_mul]
  refine ⟨hMain.1, hMain.2, ?_⟩
  rw [hMain.1, hMain.2]
  have hEq : s₀.varNum + as.length * (c.addBits * s₀.varDen) =
      s₀.varNum + (c.addBits * as.length) * s₀.varDen := by
    apply congrArg (s₀.varNum + ·)
    rw [← mulAssocNat, Nat.mul_comm as.length c.addBits]
  rw [hEq, divAddMulRight s₀.denPos]

/-- Exact endogenous collision horizon `t₁ = max(2 * b₀ + 4, 8 * (r₀ + regen) + 1)`. -/
def endogenousHorizon (c : CoupledCfg) (s₀ : CoupledState) : Nat :=
  natMax (2 * s₀.bits + 4) (8 * (s₀.reserve + c.regen) + 1)

private theorem bitsLtHorizon {b₀ r₀ g t m : Nat}
    (ht1 : 2 * b₀ + 4 ≤ t) (ht2 : 8 * (r₀ + g) + 1 ≤ t)
    (hm : m * (m - 1) ≤ 2 * (r₀ + t * g)) :
    b₀ + m < t := by
  have hbt : b₀ < t := Nat.lt_of_lt_of_le (by
    have h1 : b₀ < 2 * b₀ + 4 := by
      have : 2 * b₀ = b₀ + b₀ := Nat.two_mul b₀
      rw [this]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right b₀ b₀)
        (Nat.add_lt_add_left (Nat.succ_pos 3) (b₀ + b₀))
    exact h1) ht1
  let k := t - b₀
  have h2k : t + 4 ≤ 2 * k := by
    have hAdd : (t + 4) + 2 * b₀ ≤ 2 * k + 2 * b₀ := by
      calc (t + 4) + 2 * b₀
          = t + (2 * b₀ + 4) := by rw [Nat.add_assoc, Nat.add_comm 4 (2 * b₀)]
        _ ≤ t + t := Nat.add_le_add_left ht1 t
        _ = 2 * t := (Nat.two_mul t).symm
        _ = 2 * (k + b₀) := congrArg (2 * ·) (subAddCancel (Nat.le_of_lt hbt)).symm
        _ = 2 * k + 2 * b₀ := mulAddNat 2 k b₀
    exact leOfAddLeAddRight (2 * b₀) hAdd
  have hkPos : 1 ≤ k := by
    have h := subPosOfLt hbt
    exact h
  have h2km1 : t + 2 ≤ 2 * (k - 1) := by
    have hEq : 2 * (k - 1) + 2 = 2 * k := by
      calc 2 * (k - 1) + 2 = 2 * (k - 1) + 2 * 1 := rfl
        _ = 2 * ((k - 1) + 1) := (mulAddNat 2 (k - 1) 1).symm
        _ = 2 * k := congrArg (2 * ·) (subAddCancel hkPos)
    exact leOfAddLeAddRight 2 (hEq.symm ▸ h2k)
  have hQuadBig : t * t < 4 * (k * (k - 1)) := by
    calc t * t
        < (t + 4) * (t + 2) := by
            have h1 : t * t < (t + 4) * t :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (Nat.succ_pos 3))
                (Nat.lt_of_le_of_lt (Nat.zero_le b₀) hbt)
            have h2 : (t + 4) * t ≤ (t + 4) * (t + 2) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            exact Nat.lt_of_lt_of_le h1 h2
      _ ≤ (2 * k) * (2 * (k - 1)) := Nat.mul_le_mul h2k h2km1
      _ = 4 * (k * (k - 1)) := by
            rw [mulMulMulComm 2 k 2 (k - 1)]
  have hSpendSmall : 4 * (2 * (r₀ + t * g)) < t * t := by
    have htPos : 1 ≤ t := Nat.lt_of_le_of_lt (Nat.zero_le b₀) hbt
    have h8r : 8 * r₀ ≤ 8 * r₀ * t := by
      calc 8 * r₀ = 8 * r₀ * 1 := (Nat.mul_one _).symm
        _ ≤ 8 * r₀ * t := Nat.mul_le_mul_left _ htPos
    calc 4 * (2 * (r₀ + t * g))
        = 8 * (r₀ + t * g) := (mulAssocNat 4 2 _).symm
      _ = 8 * r₀ + 8 * (t * g) := mulAddNat 8 r₀ (t * g)
      _ = 8 * r₀ + (8 * g) * t := by rw [← mulAssocNat 8 t g, mulRightComm 8 t g]
      _ ≤ (8 * r₀) * t + (8 * g) * t := Nat.add_le_add_right h8r _
      _ = (8 * (r₀ + g)) * t := by rw [← addMulSplit, ← mulAddNat]
      _ < (8 * (r₀ + g) + 1) * t :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) htPos
      _ ≤ t * t := Nat.mul_le_mul_right t ht2
  have hmLt : m * (m - 1) < k * (k - 1) := by
    have hScaled : 4 * (m * (m - 1)) < 4 * (k * (k - 1)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hm) (Nat.lt_trans hSpendSmall hQuadBig)
    exact ltOfMulLtMulLeft hScaled
  have hmLtK : m < k :=
    match Nat.lt_or_ge m k with
    | .inl lt => lt
    | .inr ge =>
      absurd (Nat.mul_le_mul ge (Nat.sub_le_sub_right ge 1)) (Nat.not_le_of_gt hmLt)
  calc b₀ + m < b₀ + k := Nat.add_lt_add_left hmLtK b₀
    _ = t := addSubOfLe (Nat.le_of_lt hbt)

private theorem bitsLtConflictOfBudget (c : CoupledCfg) (s₀ s : CoupledState) (t : Nat)
    (hAdd : 1 ≤ c.addBits)
    (ht : endogenousHorizon c s₀ ≤ t)
    (hSat : s₀.varNum / s₀.varDen + c.addBits * t ≤ c.satBits)
    (hVar : s.varNum / s.varDen = s₀.varNum / s₀.varDen + c.addBits * t)
    (hQuad : (s.bits - s₀.bits) * ((s.bits - s₀.bits) - 1) ≤ 2 * (s₀.reserve + t * c.regen))
    (hGe : s₀.bits ≤ s.bits) :
    s.bits < conflictBits c s := by
  have ht1 : 2 * s₀.bits + 4 ≤ t := Nat.le_trans (leNatMaxLeft _ _) ht
  have ht2 : 8 * (s₀.reserve + c.regen) + 1 ≤ t := Nat.le_trans (leNatMaxRight _ _) ht
  have hbm : s₀.bits + (s.bits - s₀.bits) < t := bitsLtHorizon ht1 ht2 hQuad
  rw [addSubOfLe hGe] at hbm
  have hdt : t ≤ c.addBits * t := by
    calc t = 1 * t := (Nat.one_mul t).symm
      _ ≤ c.addBits * t := Nat.mul_le_mul_right t hAdd
  have hCB : conflictBits c s = s₀.varNum / s₀.varDen + c.addBits * t := by
    unfold conflictBits
    rw [hVar]
    exact natMinEqLeft hSat
  rw [hCB]
  exact Nat.lt_of_lt_of_le hbm (Nat.le_trans hdt (Nat.le_add_left _ _))

/-- **Endogenous Slope Wall and Representation Collision (`endogenousSlopeWallAndCollision`):**
for `gNum = gDen = 1`, `addBits ≥ 1`, `ctxOverhead ≥ 1`, at any horizon `t ≥ endogenousHorizon c s₀`
covered by `c.satBits`, every surviving `t`-step trace satisfies `s.bits < conflictBits c s`,
yielding `awarenessCap s < varietyCount c s`, invoking `ConflictVarietyWall.conflictVarietyPigeonholeWall`
to rule out any shared safe action and produce a `FiniteLog.PrefixSplit`. -/
theorem endogenousSlopeWallAndCollision (c : CoupledCfg) (s₀ s : CoupledState) (as : List CoupledAct)
    (hNum : c.gNum = 1) (hDen : c.gDen = 1)
    (hAdd : 1 ≤ c.addBits) (hOver : 1 ≤ c.ctxOverhead)
    (ht : endogenousHorizon c s₀ ≤ as.length)
    (hSat : s₀.varNum / s₀.varDen + c.addBits * as.length ≤ c.satBits)
    (tr : Trace (coupledProcess c) s₀ as s) :
    s.bits < conflictBits c s ∧
    awarenessCap s < varietyCount c s ∧
    (¬ Response.Shared (fun k => k < varietyCount c s) (fun k => k % awarenessCap s)
      (fun k a => a = k)) ∧
    (let prefixOf : Nat → Nat → Nat := fun _ k => k % awarenessCap s
     let D : Nat → Prop := fun k => k < varietyCount c s
     let Safe : Nat → Prop := fun k => (0 : Nat) = k
     PrefixSplit prefixOf D Safe 0) := by
  have ⟨hGe, _, hQuad⟩ := totalBitSpendTelescopes c tr
  have hVar := (traceLinearVarRatio c hNum hDen tr).2.2
  have hBitLt : s.bits < conflictBits c s :=
    bitsLtConflictOfBudget c s₀ s as.length hAdd ht hSat hVar (hQuad hOver) hGe
  have hCapLt : awarenessCap s < varietyCount c s :=
    natPowStrictMonoExp (Nat.le_refl 2) hBitLt
  have hConf : PairwiseConflicting (fun e a : Nat => a = e) id (varietyCount c s) :=
    fun i j _ _ hne a ⟨hi, hj⟩ => hne (hi.symm.trans hj)
  have hCapPos : 0 < awarenessCap s := natPowPos (Nat.succ_pos 1) s.bits
  have hBd : ∀ i, i < varietyCount c s → i % awarenessCap s < awarenessCap s :=
    fun i _ => (divModDecomp hCapPos i).2
  obtain ⟨_, _, _, _, _, _, hNoShared, _, _⟩ :=
    conflictVarietyPigeonholeWall (fun e a : Nat => a = e) id (fun k => k % awarenessCap s)
      (awarenessCap s) (varietyCount c s) hConf hBd hCapLt
  -- Explicit prefix split between `0` and `awarenessCap s`.
  have h0Mod : 0 % awarenessCap s = 0 := modEqSelfOfLt hCapPos hCapPos
  have hCMod : awarenessCap s % awarenessCap s = 0 :=
    (congrArg (· % awarenessCap s) (Nat.zero_add (awarenessCap s)).symm).trans
      ((modAddSelf (awarenessCap s) hCapPos 0).trans h0Mod)
  have hSplit : PrefixSplit (fun _ k => k % awarenessCap s)
      (fun k => k < varietyCount c s) (fun k => (0 : Nat) = k) 0 :=
    ⟨0, awarenessCap s, Nat.lt_trans hCapPos hCapLt, hCapLt, h0Mod.trans hCMod.symm,
      rfl, Nat.ne_of_lt hCapPos⟩
  exact ⟨hBitLt, hCapLt, hNoShared, hSplit⟩

private theorem canKeepZeroIdOfZeroLagPos (c : CoupledCfg) (hGDenPos : 0 < c.gDen)
    (hLag0 : c.lagDrain = 0) (s₀ : AdmissibleCoupled c) (hGuard : c.floor ≤ s₀.1.reserve) :
    CanKeep (coupledTriple c) s₀ := by
  refine (canKeepIff (coupledTriple c) s₀).mpr
    ⟨fun s => c.floor ≤ s.1.reserve, hGuard, fun r hr => ?_⟩
  refine ⟨.track 0 0, fun x hWin => ?_⟩
  have hResEq : r.1.reserve = x.1.reserve :=
    congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hWin)))
  have hxG : c.floor ≤ x.1.reserve := hResEq ▸ hr
  have hDrain0 : coupledDrain c x.1 (.track 0 0) = 0 := by
    unfold coupledDrain
    show 0 + (if 0 = x.1.envId then 0 else c.lagDrain) = 0
    rw [hLag0]
    match Nat.decEq 0 x.1.envId with
    | isTrue h => rw [itePos' h]
    | isFalse h => rw [iteNeg' h]
  have hEn : stepEnabled c x.1 (.track 0 0) := by
    change c.floor + 0 ≤ x.1.reserve + c.regen
    rw [Nat.add_zero]
    exact Nat.le_trans hxG (Nat.le_add_right _ _)
  let sNextState : CoupledState :=
    { varNum  := nextVarNum c x.1
      varDen  := nextVarDen c x.1
      denPos  := Nat.mul_pos hGDenPos x.1.denPos
      bits    := x.1.bits
      envId   := 0
      reserve := x.1.reserve + c.regen }
  exact ⟨hxG, ⟨⟨sNextState, natPowPos (Nat.succ_pos 1) _⟩, hEn, rfl, rfl, rfl,
    by rw [hDrain0, Nat.sub_zero]⟩, fun s' hs' => by
    show c.floor ≤ s'.1.reserve
    rw [hs'.2.2.2.2, hDrain0, Nat.sub_zero]
    exact Nat.le_trans hxG (Nat.le_add_right _ _)⟩

private theorem canKeepOmniscient (c : CoupledCfg) (hGDenPos : 0 < c.gDen)
    (s₀ : AdmissibleCoupled c) (hGuard : c.floor ≤ s₀.1.reserve) :
    CanKeep (coupledOmniscientTriple c) s₀ := by
  refine (canKeepIff (coupledOmniscientTriple c) s₀).mpr
    ⟨fun s => c.floor ≤ s.1.reserve, hGuard, fun r hr => ?_⟩
  refine ⟨.track 0 r.1.envId, fun x hWin => ?_⟩
  have hxEq : x.1 = r.1 := hWin.symm
  have hxG : c.floor ≤ x.1.reserve := hxEq ▸ hr
  have hDrain0 : coupledDrain c x.1 (.track 0 r.1.envId) = 0 := by
    unfold coupledDrain
    show 0 + (if r.1.envId = x.1.envId then 0 else c.lagDrain) = 0
    rw [hxEq, itePos' rfl]
  have hEn : stepEnabled c x.1 (.track 0 r.1.envId) := by
    change c.floor + 0 ≤ x.1.reserve + c.regen
    rw [Nat.add_zero]
    exact Nat.le_trans hxG (Nat.le_add_right _ _)
  let sNextState : CoupledState :=
    { varNum  := nextVarNum c x.1
      varDen  := nextVarDen c x.1
      denPos  := Nat.mul_pos hGDenPos x.1.denPos
      bits    := x.1.bits
      envId   := 0
      reserve := x.1.reserve + c.regen }
  exact ⟨hxG, ⟨⟨sNextState, natPowPos (Nat.succ_pos 1) _⟩, hEn, rfl, rfl, rfl,
    by rw [hDrain0, Nat.sub_zero]⟩, fun s' hs' => by
    show c.floor ≤ s'.1.reserve
    rw [hs'.2.2.2.2, hDrain0, Nat.sub_zero]
    exact Nat.le_trans hxG (Nat.le_add_right _ _)⟩

/-- **Endogenous Collapse Breaks `OneOperator.CanKeep` With Dual Orthogonal Contrasts
(`endogenousCollapseBreaksCanKeep`):**
under linear conflict-bit growth (`gNum = gDen = 1`, `addBits ≥ 1`), superlinear overhead
(`ctxOverhead ≥ 1`), unaffordable lag and fallback drains (`regen < lagDrain`,
`regen < fallbackDrain`), positive floor, and `satBits` covering `t₁ + breachSlack`:
1. `¬ CanKeep (coupledTriple c) s₀`;
2. single-field contrast `{ c with lagDrain := 0 }` preserves `CanKeep` (while tracking still
   suffers the same collision);
3. omniscient contrast `coupledOmniscientTriple c` (`window := id`) preserves `CanKeep`. -/
theorem endogenousCollapseBreaksCanKeep (c : CoupledCfg) (s₀ : AdmissibleCoupled c)
    (hNum : c.gNum = 1) (hDen : c.gDen = 1)
    (hAdd : 1 ≤ c.addBits) (hOver : 1 ≤ c.ctxOverhead)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hFloor : 0 < c.floor) (hGuard : c.floor ≤ s₀.1.reserve)
    (hSat : s₀.1.varNum / s₀.1.varDen +
      c.addBits * (endogenousHorizon c s₀.1 +
        ((s₀.1.reserve + endogenousHorizon c s₀.1 * c.regen) /
          (natMin c.lagDrain c.fallbackDrain - c.regen) + 1)) ≤ c.satBits) :
    ¬ CanKeep (coupledTriple c) s₀ ∧
    (∀ (hIn0 : s₀.1.envId < varietyCount { c with lagDrain := 0 } s₀.1),
      CanKeep (coupledTriple { c with lagDrain := 0 }) ⟨s₀.1, hIn0⟩) ∧
    CanKeep (coupledOmniscientTriple c) s₀ := by
  let t₁ := endogenousHorizon c s₀.1
  let gap := natMin c.lagDrain c.fallbackDrain - c.regen
  have hMinDrain : c.regen < natMin c.lagDrain c.fallbackDrain := leNatMin hLagDrain hFbDrain
  have hGapPos : 0 < gap := subPosOfLt hMinDrain
  let slack := (s₀.1.reserve + t₁ * c.regen) / gap + 1
  have hNotKeep : ¬ CanKeep (coupledTriple c) s₀ := by
    intro hKeep0
    -- Phase 1: walk `t` steps keeping `CanKeep`, telescoping reserve + bit spend.
    have hWalk : ∀ t : Nat,
        ∃ s : AdmissibleCoupled c,
          CanKeep (coupledTriple c) s ∧
          s₀.1.bits ≤ s.1.bits ∧
          s.1.varNum / s.1.varDen = s₀.1.varNum / s₀.1.varDen + c.addBits * t ∧
          s.1.reserve + multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) ≤
            s₀.1.reserve + t * c.regen := by
      intro t
      induction t with
      | zero =>
        refine ⟨s₀, hKeep0, Nat.le_refl _, by rw [Nat.mul_zero, Nat.add_zero], ?_⟩
        rw [Nat.sub_self]
        change s₀.1.reserve + 0 ≤ s₀.1.reserve + 0 * c.regen
        rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_refl _
      | succ k ih =>
        obtain ⟨s, hKs, hGe, hVar, hTel⟩ := ih
        obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (coupledTriple c)) s).mp hKs
        obtain ⟨s', hstep⟩ := (ok s rfl).2.1
        have hKs' : CanKeep (coupledTriple c) s' := (ok s rfl).2.2 s' hstep
        have ⟨h1Ge, h1Tel⟩ := oneStepTelescope c hstep
        have hDenEq : s'.1.varDen = s.1.varDen := by
          rw [hstep.2.2.1]; show c.gDen * s.1.varDen = s.1.varDen; rw [hDen, Nat.one_mul]
        have hNumEq : s'.1.varNum = s.1.varNum + c.addBits * s.1.varDen := by
          rw [hstep.2.1]
          show c.gNum * s.1.varNum + c.addBits * (c.gDen * s.1.varDen) = s.1.varNum + c.addBits * s.1.varDen
          rw [hNum, hDen, Nat.one_mul, Nat.one_mul]
        have hVar' : s'.1.varNum / s'.1.varDen = s₀.1.varNum / s₀.1.varDen + c.addBits * (k + 1) := by
          rw [hDenEq, hNumEq]
          have h1 : (s.1.varNum + c.addBits * s.1.varDen) / s.1.varDen =
              s.1.varNum / s.1.varDen + c.addBits :=
            divAddMulRight s.1.denPos c.addBits
          rw [h1, hVar, Nat.add_assoc, Nat.mul_succ]
        have hSplit : s'.1.bits - s₀.1.bits = (s.1.bits - s₀.1.bits) + (s'.1.bits - s.1.bits) := by
          rw [Nat.add_comm]
          exact (subSubCancelMono hGe h1Ge).symm
        have hCostSplit :
            multiBitCost c s₀.1.bits (s'.1.bits - s₀.1.bits) =
              multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) +
                multiBitCost c s.1.bits (s'.1.bits - s.1.bits) := by
          rw [hSplit, multiBitCostAdd, addSubOfLe hGe]
        have hTel' : s'.1.reserve + multiBitCost c s₀.1.bits (s'.1.bits - s₀.1.bits) ≤
            s₀.1.reserve + (k + 1) * c.regen := by
          rw [hCostSplit]
          calc s'.1.reserve + (multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) +
                  multiBitCost c s.1.bits (s'.1.bits - s.1.bits))
              = (s'.1.reserve + multiBitCost c s.1.bits (s'.1.bits - s.1.bits)) +
                  multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) := by
                  rw [Nat.add_assoc, Nat.add_comm (multiBitCost c s₀.1.bits _), ← Nat.add_assoc]
            _ ≤ (s.1.reserve + c.regen) + multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) :=
                  Nat.add_le_add_right h1Tel _
            _ = (s.1.reserve + multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits)) + c.regen :=
                  Nat.add_right_comm _ _ _
            _ ≤ (s₀.1.reserve + k * c.regen) + c.regen := Nat.add_le_add_right hTel _
            _ = s₀.1.reserve + (k + 1) * c.regen := by rw [Nat.add_assoc, Nat.succ_mul]
        exact ⟨s', hKs', Nat.le_trans hGe h1Ge, hVar', hTel'⟩
    -- Phase 2: starting at `t₁`, every surviving step in `[t₁, t₁ + slack]` collides and drops by `gap`.
    have hDrainWalk : ∀ k : Nat, k ≤ slack →
        ∃ s : AdmissibleCoupled c,
          CanKeep (coupledTriple c) s ∧
          s₀.1.bits ≤ s.1.bits ∧
          s.1.varNum / s.1.varDen = s₀.1.varNum / s₀.1.varDen + c.addBits * (t₁ + k) ∧
          s.1.reserve + multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) ≤
            s₀.1.reserve + (t₁ + k) * c.regen ∧
          s.1.reserve ≤ (s₀.1.reserve + t₁ * c.regen) - k * gap := by
      intro k
      induction k with
      | zero =>
        intro _
        obtain ⟨s, hKs, hGe, hVar, hTel⟩ := hWalk t₁
        refine ⟨s, hKs, hGe, by rw [Nat.add_zero]; exact hVar,
          by rw [Nat.add_zero]; exact hTel, ?_⟩
        rw [Nat.zero_mul, Nat.sub_zero]
        exact leOfAddLeRight hTel
      | succ j ih =>
        intro hjLe
        obtain ⟨s, hKs, hGe, hVar, hTel, hResLe⟩ := ih (Nat.le_trans (Nat.le_succ j) hjLe)
        have hSatHere : s₀.1.varNum / s₀.1.varDen + c.addBits * (t₁ + j) ≤ c.satBits :=
          Nat.le_trans
            (Nat.add_le_add_left (Nat.mul_le_mul_left c.addBits
              (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ j) hjLe) t₁)) _)
            hSat
        have hQuad : (s.1.bits - s₀.1.bits) * ((s.1.bits - s₀.1.bits) - 1) ≤
            2 * (s₀.1.reserve + (t₁ + j) * c.regen) := by
          let m := s.1.bits - s₀.1.bits
          have h1 : 1 * (s₀.1.bits * m + natChoose2 m) ≤
              c.ctxOverhead * (s₀.1.bits * m + natChoose2 m) := Nat.mul_le_mul_right _ hOver
          have h2 : natChoose2 m ≤ multiBitCost c s₀.1.bits m :=
            Nat.le_trans (Nat.le_add_left _ _)
              (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
                (Nat.le_trans h1 (multiBitCostQuadLower c s₀.1.bits m)))
          have h3 : multiBitCost c s₀.1.bits m ≤ s₀.1.reserve + (t₁ + j) * c.regen :=
            leOfAddLeLeft hTel
          rw [← twoMulChoose2 m]
          exact Nat.mul_le_mul_left 2 (Nat.le_trans h2 h3)
        have hBitLt : s.1.bits < conflictBits c s.1 :=
          bitsLtConflictOfBudget c s₀.1 s.1 (t₁ + j) hAdd
            (Nat.le_add_right t₁ j) hSatHere hVar hQuad hGe
        have hCapLt : awarenessCap s.1 < varietyCount c s.1 :=
          natPowStrictMonoExp (Nat.le_refl 2) hBitLt
        have hCapPos : 0 < awarenessCap s.1 := natPowPos (Nat.succ_pos 1) s.1.bits
        obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (coupledTriple c)) s).mp hKs
        -- Pick an adversarial look-alike `r` in the same window fiber that incurs at least `min(lagDrain, fallbackDrain)`.
        have hPickBad : ∃ r : AdmissibleCoupled c,
            coupledWindow s.1 = coupledWindow r.1 ∧
            r.1.varNum = s.1.varNum ∧ r.1.varDen = s.1.varDen ∧
            r.1.bits = s.1.bits ∧ r.1.reserve = s.1.reserve ∧
            natMin c.lagDrain c.fallbackDrain ≤ coupledDrain c r.1 a := by
          cases a with
          | fallback =>
            exact ⟨s, rfl, rfl, rfl, rfl, rfl, natMinLeRight _ _⟩
          | track m guess =>
            let e0 := s.1.envId % awarenessCap s.1
            have he0Lt : e0 < awarenessCap s.1 := (divModDecomp hCapPos s.1.envId).2
            have hTwoCap : awarenessCap s.1 + awarenessCap s.1 ≤ varietyCount c s.1 := by
              have hSucc : s.1.bits + 1 ≤ conflictBits c s.1 := hBitLt
              have hPow : natPow 2 (s.1.bits + 1) ≤ natPow 2 (conflictBits c s.1) :=
                natPowMonoExp (Nat.le_succ 1) hSucc
              have hEq : natPow 2 (s.1.bits + 1) = awarenessCap s.1 + awarenessCap s.1 := by
                change 2 * natPow 2 s.1.bits = natPow 2 s.1.bits + natPow 2 s.1.bits
                exact Nat.two_mul _
              exact hEq ▸ hPow
            let e1 := e0 + awarenessCap s.1
            have he1Lt : e1 < varietyCount c s.1 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right he0Lt (awarenessCap s.1)) hTwoCap
            let ePick := if guess = e0 then e1 else e0
            have hePickLt : ePick < varietyCount c s.1 := by
              match Nat.decEq guess e0 with
              | isTrue h => change (if guess = e0 then e1 else e0) < _; rw [itePos' h]; exact he1Lt
              | isFalse h =>
                change (if guess = e0 then e1 else e0) < _
                rw [iteNeg' h]
                exact Nat.lt_trans he0Lt hCapLt
            have hePickNe : guess ≠ ePick := by
              match Nat.decEq guess e0 with
              | isTrue h =>
                change guess ≠ if guess = e0 then e1 else e0
                rw [itePos' h, h]
                exact Nat.ne_of_lt (Nat.lt_add_of_pos_right hCapPos)
              | isFalse h =>
                change guess ≠ if guess = e0 then e1 else e0
                rw [iteNeg' h]; exact h
            have hePickMod : ePick % awarenessCap s.1 = e0 := by
              match Nat.decEq guess e0 with
              | isTrue h =>
                change (if guess = e0 then e0 + awarenessCap s.1 else e0) % awarenessCap s.1 = e0
                rw [itePos' h, modAddSelf (awarenessCap s.1) hCapPos e0,
                    modEqSelfOfLt hCapPos he0Lt]
              | isFalse h =>
                change (if guess = e0 then e0 + awarenessCap s.1 else e0) % awarenessCap s.1 = e0
                rw [iteNeg' h, modEqSelfOfLt hCapPos he0Lt]
            let rState : CoupledState := { s.1 with envId := ePick }
            have hWin : coupledWindow s.1 = coupledWindow rState := by
              unfold coupledWindow
              exact congrArg (fun z => (s.1.varNum, s.1.varDen, s.1.bits, s.1.reserve, z))
                hePickMod.symm
            have hDrainGe : natMin c.lagDrain c.fallbackDrain ≤ coupledDrain c rState (.track m guess) := by
              unfold coupledDrain
              change natMin c.lagDrain c.fallbackDrain ≤
                multiBitCost c s.1.bits m + (if guess = ePick then 0 else c.lagDrain)
              rw [iteNeg' hePickNe]
              exact Nat.le_trans (natMinLeLeft _ _) (Nat.le_add_left _ _)
            exact ⟨⟨rState, hePickLt⟩, hWin, rfl, rfl, rfl, rfl, hDrainGe⟩
        obtain ⟨r, hWin, hrNum, hrDen, hrBits, hrRes, hDrainGe⟩ := hPickBad
        obtain ⟨s', hstep⟩ := (ok r hWin).2.1
        have hKs' : CanKeep (coupledTriple c) s' := (ok r hWin).2.2 s' hstep
        have ⟨h1Ge, h1Tel⟩ := oneStepTelescope c hstep
        rw [hrBits] at h1Ge h1Tel
        rw [hrRes] at h1Tel
        have hDenEq : s'.1.varDen = s.1.varDen := by
          rw [hstep.2.2.1]; show c.gDen * r.1.varDen = s.1.varDen; rw [hDen, Nat.one_mul, hrDen]
        have hNumEq : s'.1.varNum = s.1.varNum + c.addBits * s.1.varDen := by
          rw [hstep.2.1]
          show c.gNum * r.1.varNum + c.addBits * (c.gDen * r.1.varDen) =
            s.1.varNum + c.addBits * s.1.varDen
          rw [hNum, hDen, Nat.one_mul, Nat.one_mul, hrNum, hrDen]
        have hVar' : s'.1.varNum / s'.1.varDen =
            s₀.1.varNum / s₀.1.varDen + c.addBits * (t₁ + (j + 1)) := by
          rw [hDenEq, hNumEq]
          have h1 : (s.1.varNum + c.addBits * s.1.varDen) / s.1.varDen =
              s.1.varNum / s.1.varDen + c.addBits :=
            divAddMulRight s.1.denPos c.addBits
          rw [h1, hVar, Nat.add_assoc, ← Nat.mul_succ]
          rfl
        have hSplit : s'.1.bits - s₀.1.bits = (s.1.bits - s₀.1.bits) + (s'.1.bits - s.1.bits) := by
          rw [Nat.add_comm]
          exact (subSubCancelMono hGe h1Ge).symm
        have hCostSplit :
            multiBitCost c s₀.1.bits (s'.1.bits - s₀.1.bits) =
              multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) +
                multiBitCost c s.1.bits (s'.1.bits - s.1.bits) := by
          rw [hSplit, multiBitCostAdd, addSubOfLe hGe]
        have hTel' : s'.1.reserve + multiBitCost c s₀.1.bits (s'.1.bits - s₀.1.bits) ≤
            s₀.1.reserve + (t₁ + (j + 1)) * c.regen := by
          rw [hCostSplit]
          calc s'.1.reserve + (multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) +
                  multiBitCost c s.1.bits (s'.1.bits - s.1.bits))
              = (s'.1.reserve + multiBitCost c s.1.bits (s'.1.bits - s.1.bits)) +
                  multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) := by
                  rw [Nat.add_assoc, Nat.add_comm (multiBitCost c s₀.1.bits _), ← Nat.add_assoc]
            _ ≤ (s.1.reserve + c.regen) + multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits) :=
                  Nat.add_le_add_right h1Tel _
            _ = (s.1.reserve + multiBitCost c s₀.1.bits (s.1.bits - s₀.1.bits)) + c.regen :=
                  Nat.add_right_comm _ _ _
            _ ≤ (s₀.1.reserve + (t₁ + j) * c.regen) + c.regen := Nat.add_le_add_right hTel _
            _ = s₀.1.reserve + (t₁ + (j + 1)) * c.regen := by
                  rw [Nat.add_assoc, ← Nat.succ_mul]
                  rfl
        have hDrop1 : s'.1.reserve ≤ s.1.reserve - gap := by
          rw [hstep.2.2.2.2, hrRes]
          calc (s.1.reserve + c.regen) - coupledDrain c r.1 a
              ≤ (s.1.reserve + c.regen) - natMin c.lagDrain c.fallbackDrain :=
                  subAntitone _ hDrainGe
            _ = s.1.reserve - gap := natDropExact hMinDrain
        have hResLe' : s'.1.reserve ≤ (s₀.1.reserve + t₁ * c.regen) - (j + 1) * gap := by
          calc s'.1.reserve
              ≤ s.1.reserve - gap := hDrop1
            _ ≤ ((s₀.1.reserve + t₁ * c.regen) - j * gap) - gap := Nat.sub_le_sub_right hResLe gap
            _ = (s₀.1.reserve + t₁ * c.regen) - (j + 1) * gap := by
                  rw [subSub, Nat.succ_mul, Nat.add_comm (j * gap) gap]
        exact ⟨s', hKs', Nat.le_trans hGe h1Ge, hVar', hTel', hResLe'⟩
    obtain ⟨sEnd, hKEnd, _, _, _, hResEnd⟩ := hDrainWalk slack (Nat.le_refl slack)
    have hBig : s₀.1.reserve + t₁ * c.regen < slack * gap := natMulSubLt hGapPos
    have hZero : sEnd.1.reserve = 0 :=
      Nat.eq_zero_of_le_zero (by
        calc sEnd.1.reserve
            ≤ (s₀.1.reserve + t₁ * c.regen) - slack * gap := hResEnd
          _ = 0 := subEqZeroOfLe (Nat.le_of_lt hBig))
    obtain ⟨_, okEnd⟩ := (gfpFixed (chooseOpMono (coupledTriple c)) sEnd).mp hKEnd
    have hGEnd : c.floor ≤ sEnd.1.reserve := (okEnd sEnd rfl).1
    rw [hZero] at hGEnd
    exact absurd (Nat.lt_of_lt_of_le hFloor hGEnd) (Nat.lt_irrefl 0)
  have hGDenPos : 0 < c.gDen := hDen ▸ Nat.succ_pos 0
  exact ⟨hNotKeep,
    fun hIn0 => canKeepZeroIdOfZeroLagPos { c with lagDrain := 0 } hGDenPos rfl ⟨s₀.1, hIn0⟩ hGuard,
    canKeepOmniscient c hGDenPos s₀ hGuard⟩

/-- **Irreversibility in the Depleted Collision Zone (`depletedCollisionIrreversible`):**
when `s.bits < conflictBits c s` and `s.reserve + c.regen < c.floor + bitStepCost c s.bits`,
even with growth frozen (`gNum = gDen`, `0 < gDen`, `addBits = 0`) and unaffordable lag/fallback
drains (`regen < lagDrain`, `regen < fallbackDrain`, `0 < floor`):
1. at `s`, every bit-expansion action `.track m _` with `1 ≤ m` is disabled;
2. because every window-consistent policy faces a colliding look-alike that drains `reserve`,
   `s` is trapped outside `OneOperator.CanKeep (coupledTriple c)` (a single non-adversarial lucky
   guess is not ruled out);
3. under the omniscient window `id`, `s` still survives forever (`CanKeep`). -/
theorem depletedCollisionIrreversible (c : CoupledCfg) (s : AdmissibleCoupled c)
    (hFrozen : c.gNum = c.gDen) (hGDenPos : 0 < c.gDen) (hAdd0 : c.addBits = 0)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hFloor : 0 < c.floor) (hGuard : c.floor ≤ s.1.reserve)
    (hCol : s.1.bits < conflictBits c s.1)
    (hDepl : s.1.reserve + c.regen < c.floor + bitStepCost c s.1.bits) :
    (∀ m guess, 1 ≤ m → ¬ stepEnabled c s.1 (.track m guess)) ∧
    ¬ CanKeep (coupledTriple c) s ∧
    CanKeep (coupledOmniscientTriple c) s := by
  have hDisabled : ∀ m guess, 1 ≤ m → ¬ stepEnabled c s.1 (.track m guess) := by
    intro m guess hm hEn
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero 0)
    | succ k =>
      have hCostGe : bitStepCost c s.1.bits ≤ multiBitCost c s.1.bits (k + 1) :=
        Nat.le_add_right _ _
      have hLe : c.floor + bitStepCost c s.1.bits ≤ s.1.reserve + c.regen :=
        Nat.le_trans (Nat.add_le_add_left hCostGe c.floor) hEn
      exact absurd hDepl (Nat.not_lt_of_le hLe)
  have hMinDrain : c.regen < natMin c.lagDrain c.fallbackDrain := leNatMin hLagDrain hFbDrain
  let gap := natMin c.lagDrain c.fallbackDrain - c.regen
  have hGapPos : 0 < gap := subPosOfLt hMinDrain
  have hTrapped : ∀ (R : Nat) (x : AdmissibleCoupled c),
      x.1.reserve ≤ R →
      x.1.bits < conflictBits c x.1 →
      x.1.reserve + c.regen < c.floor + bitStepCost c x.1.bits →
      ¬ CanKeep (coupledTriple c) x := by
    intro R
    induction R with
    | zero =>
      intro x hxR _ _ hKx
      obtain ⟨_, ok⟩ := (gfpFixed (chooseOpMono (coupledTriple c)) x).mp hKx
      have hG : c.floor ≤ x.1.reserve := (ok x rfl).1
      rw [Nat.eq_zero_of_le_zero hxR] at hG
      exact absurd (Nat.lt_of_lt_of_le hFloor hG) (Nat.lt_irrefl 0)
    | succ R ih =>
      intro x hxR hColX hDeplX hKx
      obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (coupledTriple c)) x).mp hKx
      have hBitLt : x.1.bits < conflictBits c x.1 := hColX
      have hCapPos : 0 < awarenessCap x.1 := natPowPos (Nat.succ_pos 1) x.1.bits
      have hTwoCap : awarenessCap x.1 + awarenessCap x.1 ≤ varietyCount c x.1 := by
        have hPow := natPowMonoExp (Nat.le_succ 1) (show x.1.bits + 1 ≤ conflictBits c x.1 from hBitLt)
        have hEq : natPow 2 (x.1.bits + 1) = awarenessCap x.1 + awarenessCap x.1 := Nat.two_mul _
        exact hEq ▸ hPow
      let e0 := x.1.envId % awarenessCap x.1
      have he0Lt : e0 < awarenessCap x.1 := (divModDecomp hCapPos x.1.envId).2
      have hNext : ∃ r : AdmissibleCoupled c,
          coupledWindow x.1 = coupledWindow r.1 ∧
          r.1.varNum = x.1.varNum ∧ r.1.varDen = x.1.varDen ∧
          r.1.bits = x.1.bits ∧ r.1.reserve = x.1.reserve ∧
          natMin c.lagDrain c.fallbackDrain ≤ coupledDrain c r.1 a := by
        cases a with
        | fallback => exact ⟨x, rfl, rfl, rfl, rfl, rfl, natMinLeRight _ _⟩
        | track m guess =>
          cases m with
          | succ k =>
            have hEn := (ok x rfl).2.1
            obtain ⟨_, hEnS, _⟩ := hEn
            have hCostGe : bitStepCost c x.1.bits ≤ multiBitCost c x.1.bits (k + 1) :=
              Nat.le_add_right _ _
            have hLe : c.floor + bitStepCost c x.1.bits ≤ x.1.reserve + c.regen :=
              Nat.le_trans (Nat.add_le_add_left hCostGe c.floor) hEnS
            exact absurd hDeplX (Nat.not_lt_of_le hLe)
          | zero =>
            let e1 := e0 + awarenessCap x.1
            have he1Lt : e1 < varietyCount c x.1 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right he0Lt (awarenessCap x.1)) hTwoCap
            let ePick := if guess = e0 then e1 else e0
            have hePickLt : ePick < varietyCount c x.1 := by
              match Nat.decEq guess e0 with
              | isTrue h => change (if guess = e0 then e1 else e0) < _; rw [itePos' h]; exact he1Lt
              | isFalse h =>
                change (if guess = e0 then e1 else e0) < _
                rw [iteNeg' h]; exact Nat.lt_trans he0Lt (natPowStrictMonoExp (Nat.le_refl 2) hBitLt)
            have hePickNe : guess ≠ ePick := by
              match Nat.decEq guess e0 with
              | isTrue h =>
                change guess ≠ if guess = e0 then e1 else e0
                rw [itePos' h, h]; exact Nat.ne_of_lt (Nat.lt_add_of_pos_right hCapPos)
              | isFalse h =>
                change guess ≠ if guess = e0 then e1 else e0
                rw [iteNeg' h]; exact h
            have hePickMod : ePick % awarenessCap x.1 = e0 := by
              match Nat.decEq guess e0 with
              | isTrue h =>
                change (if guess = e0 then e0 + awarenessCap x.1 else e0) % awarenessCap x.1 = e0
                rw [itePos' h, modAddSelf (awarenessCap x.1) hCapPos e0, modEqSelfOfLt hCapPos he0Lt]
              | isFalse h =>
                change (if guess = e0 then e0 + awarenessCap x.1 else e0) % awarenessCap x.1 = e0
                rw [iteNeg' h, modEqSelfOfLt hCapPos he0Lt]
            let rState : CoupledState := { x.1 with envId := ePick }
            have hWin : coupledWindow x.1 = coupledWindow rState :=
              congrArg (fun z => (x.1.varNum, x.1.varDen, x.1.bits, x.1.reserve, z)) hePickMod.symm
            have hDrainGe : natMin c.lagDrain c.fallbackDrain ≤ coupledDrain c rState (.track 0 guess) := by
              change natMin c.lagDrain c.fallbackDrain ≤ 0 + (if guess = ePick then 0 else c.lagDrain)
              rw [iteNeg' hePickNe, Nat.zero_add]
              exact natMinLeLeft _ _
            exact ⟨⟨rState, hePickLt⟩, hWin, rfl, rfl, rfl, rfl, hDrainGe⟩
      obtain ⟨r, hWin, hrNum, hrDen, hrBits, hrRes, hDrainGe⟩ := hNext
      obtain ⟨x', hstep⟩ := (ok r hWin).2.1
      have hKx' : CanKeep (coupledTriple c) x' := (ok r hWin).2.2 x' hstep
      have hBitsEq : x'.1.bits = x.1.bits := by
        cases a with
        | fallback => rw [hstep.2.2.2.1]; exact hrBits
        | track m guess =>
          cases m with
          | zero => rw [hstep.2.2.2.1]; change r.1.bits + 0 = x.1.bits; rw [Nat.add_zero, hrBits]
          | succ k =>
            have hCostGe : bitStepCost c r.1.bits ≤ multiBitCost c r.1.bits (k + 1) :=
              Nat.le_add_right _ _
            have hLe : c.floor + bitStepCost c x.1.bits ≤ x.1.reserve + c.regen := by
              rw [← hrBits, ← hrRes]
              exact Nat.le_trans (Nat.add_le_add_left hCostGe c.floor) hstep.1
            exact absurd hDeplX (Nat.not_lt_of_le hLe)
      have hVarEq : x'.1.varNum / x'.1.varDen = x.1.varNum / x.1.varDen := by
        rw [hstep.2.1, hstep.2.2.1]
        show (c.gNum * r.1.varNum + c.addBits * (c.gDen * r.1.varDen)) / (c.gDen * r.1.varDen) = _
        rw [hAdd0, Nat.zero_mul, Nat.add_zero, hFrozen, hrNum, hrDen]
        exact divScaleCancel hGDenPos x.1.denPos
      have hColX' : x'.1.bits < conflictBits c x'.1 := by
        unfold conflictBits at hColX ⊢
        rw [hBitsEq, hVarEq]
        exact hColX
      have hResDrop : x'.1.reserve ≤ x.1.reserve - gap := by
        rw [hstep.2.2.2.2, hrRes]
        exact Nat.le_trans (subAntitone _ hDrainGe) (Nat.le_of_eq (natDropExact hMinDrain))
      have hResLeR : x'.1.reserve ≤ R :=
        Nat.le_trans hResDrop (Nat.le_trans (subAntitone x.1.reserve hGapPos)
          (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (subAddCancel (by
            cases Nat.lt_or_ge x.1.reserve 1 with
            | inl h0 => exact absurd (Nat.lt_of_lt_of_le hFloor (by
                have hGx : c.floor ≤ x.1.reserve := (ok x rfl).1
                have hz : x.1.reserve = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
                rw [hz] at hGx; exact hGx)) (Nat.lt_irrefl 0)
            | inr h1 => exact h1))) hxR)))
      have hDeplX' : x'.1.reserve + c.regen < c.floor + bitStepCost c x'.1.bits := by
        rw [hBitsEq]
        exact Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.le_trans hResDrop (Nat.sub_le _ _)) c.regen) hDeplX
      exact ih x' hResLeR hColX' hDeplX' hKx'
  exact ⟨hDisabled, hTrapped s.1.reserve s (Nat.le_refl _) hCol hDepl,
    canKeepOmniscient c hGDenPos s hGuard⟩

/-! ### Single-Field Escape Hatches on One Base Configuration -/

/-- Base collapsing configuration (`t₁ = 25`, `breachSlack = 52`, `t₁ + breachSlack = 77 ≤ 100`). -/
def baseCoupledCfg : CoupledCfg where
  gNum          := 1
  gDen          := 1
  addBits       := 1
  satBits       := 100
  baseBitCost   := 1
  ctxOverhead   := 1
  regen         := 2
  lagDrain      := 3
  fallbackDrain := 3
  floor         := 1

/-- Base initial state for `baseCoupledCfg`. -/
def baseCoupledInit : CoupledState where
  varNum  := 0
  varDen  := 1
  denPos  := Nat.succ_pos 0
  bits    := 0
  envId   := 0
  reserve := 1

/-- **Four Single-Field Escape Hatches (`coupledEscapeHatchesSingleField`):**
starting from the exact same collapsing configuration `baseCoupledCfg` and state `baseCoupledInit`:
- `baseCoupledCfg` fails `OneOperator.CanKeep`;
- **Escape 1** (`ctxOverhead := 0`) restores `CanKeep` with a pairwise-distinct 2-step trace;
- **Escape 3** (`fallbackDrain := regen`) restores `CanKeep` with a pairwise-distinct 2-step trace;
- **Escape 4a** (`addBits := 0`, brake) restores `CanKeep` with a pairwise-distinct 2-step trace;
- **Escape 4b** (`satBits := baseCoupledInit.bits`, saturation) restores `CanKeep` with a
  pairwise-distinct 2-step trace. -/
theorem coupledEscapeHatchesSingleField :
    let hInBase : baseCoupledInit.envId < varietyCount baseCoupledCfg baseCoupledInit :=
      natPowPos (Nat.succ_pos 1) _
    let e1Cfg : CoupledCfg := { baseCoupledCfg with ctxOverhead := 0 }
    let e3Cfg : CoupledCfg := { baseCoupledCfg with fallbackDrain := baseCoupledCfg.regen }
    let e4aCfg : CoupledCfg := { baseCoupledCfg with addBits := 0 }
    let e4bCfg : CoupledCfg := { baseCoupledCfg with satBits := baseCoupledInit.bits }
    let hIn1 : baseCoupledInit.envId < varietyCount e1Cfg baseCoupledInit :=
      natPowPos (Nat.succ_pos 1) _
    let hIn3 : baseCoupledInit.envId < varietyCount e3Cfg baseCoupledInit :=
      natPowPos (Nat.succ_pos 1) _
    let hIn4a : baseCoupledInit.envId < varietyCount e4aCfg baseCoupledInit :=
      natPowPos (Nat.succ_pos 1) _
    let hIn4b : baseCoupledInit.envId < varietyCount e4bCfg baseCoupledInit :=
      natPowPos (Nat.succ_pos 1) _
    ¬ CanKeep (coupledTriple baseCoupledCfg) ⟨baseCoupledInit, hInBase⟩ ∧
    (CanKeep (coupledTriple e1Cfg) ⟨baseCoupledInit, hIn1⟩ ∧
      ∃ m t : AdmissibleCoupled e1Cfg,
        Trace (coupledTriple e1Cfg).proc ⟨baseCoupledInit, hIn1⟩ [.track 1 0, .track 1 0] t ∧
        (coupledTriple e1Cfg).proc.step ⟨baseCoupledInit, hIn1⟩ (.track 1 0) m ∧
        (coupledTriple e1Cfg).proc.step m (.track 1 0) t ∧
        baseCoupledInit ≠ m.1 ∧ m.1 ≠ t.1 ∧ baseCoupledInit ≠ t.1) ∧
    (CanKeep (coupledTriple e3Cfg) ⟨baseCoupledInit, hIn3⟩ ∧
      ∃ m t : AdmissibleCoupled e3Cfg,
        Trace (coupledTriple e3Cfg).proc ⟨baseCoupledInit, hIn3⟩ [.fallback, .fallback] t ∧
        (coupledTriple e3Cfg).proc.step ⟨baseCoupledInit, hIn3⟩ .fallback m ∧
        (coupledTriple e3Cfg).proc.step m .fallback t ∧
        baseCoupledInit ≠ m.1 ∧ m.1 ≠ t.1 ∧ baseCoupledInit ≠ t.1) ∧
    (CanKeep (coupledTriple e4aCfg) ⟨baseCoupledInit, hIn4a⟩ ∧
      ∃ m t : AdmissibleCoupled e4aCfg,
        Trace (coupledTriple e4aCfg).proc ⟨baseCoupledInit, hIn4a⟩ [.track 0 0, .track 0 0] t ∧
        (coupledTriple e4aCfg).proc.step ⟨baseCoupledInit, hIn4a⟩ (.track 0 0) m ∧
        (coupledTriple e4aCfg).proc.step m (.track 0 0) t ∧
        baseCoupledInit ≠ m.1 ∧ m.1 ≠ t.1 ∧ baseCoupledInit ≠ t.1) ∧
    (CanKeep (coupledTriple e4bCfg) ⟨baseCoupledInit, hIn4b⟩ ∧
      ∃ m t : AdmissibleCoupled e4bCfg,
        Trace (coupledTriple e4bCfg).proc ⟨baseCoupledInit, hIn4b⟩ [.track 0 0, .track 0 0] t ∧
        (coupledTriple e4bCfg).proc.step ⟨baseCoupledInit, hIn4b⟩ (.track 0 0) m ∧
        (coupledTriple e4bCfg).proc.step m (.track 0 0) t ∧
        baseCoupledInit ≠ m.1 ∧ m.1 ≠ t.1 ∧ baseCoupledInit ≠ t.1) := by
  intro hInBase e1Cfg e3Cfg e4aCfg e4bCfg hIn1 hIn3 hIn4a hIn4b
  have hBaseFails : ¬ CanKeep (coupledTriple baseCoupledCfg) ⟨baseCoupledInit, hInBase⟩ :=
    (endogenousCollapseBreaksCanKeep baseCoupledCfg ⟨baseCoupledInit, hInBase⟩
      rfl rfl (Nat.le_refl 1) (Nat.le_refl 1)
      (Nat.lt_succ_self 2) (Nat.lt_succ_self 2)
      (Nat.succ_pos 0) (Nat.le_refl 1)
      (by decide)).1
  -- Escape 1: ctxOverhead = 0 → tracking 1 bit/step keeps `conflictBits ≤ bits` forever.
  have hE1Keep : CanKeep (coupledTriple e1Cfg) ⟨baseCoupledInit, hIn1⟩ := by
    let K : AdmissibleCoupled e1Cfg → Prop :=
      fun s => e1Cfg.floor ≤ s.1.reserve ∧ conflictBits e1Cfg s.1 ≤ s.1.bits
    refine (canKeepIff (coupledTriple e1Cfg) ⟨baseCoupledInit, hIn1⟩).mpr
      ⟨K, ⟨Nat.le_refl 1, by
        change natMin (0 / 1) 100 ≤ 0
        decide⟩, fun r hr => ?_⟩
    refine ⟨.track 1 r.1.envId, fun x hWin => ?_⟩
    have hVNum : r.1.varNum = x.1.varNum := congrArg Prod.fst hWin
    have hVDen : r.1.varDen = x.1.varDen := congrArg Prod.fst (congrArg Prod.snd hWin)
    have hBits : r.1.bits = x.1.bits :=
      congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd hWin))
    have hRes : r.1.reserve = x.1.reserve :=
      congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hWin)))
    have hMod : r.1.envId % awarenessCap r.1 = x.1.envId % awarenessCap x.1 :=
      congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hWin)))
    have hRIdLt : r.1.envId < awarenessCap r.1 :=
      Nat.lt_of_lt_of_le r.2 (natPowMonoExp (Nat.le_succ 1) hr.2)
    have hXConfEq : conflictBits e1Cfg x.1 = conflictBits e1Cfg r.1 := by
      unfold conflictBits; rw [← hVNum, ← hVDen]
    have hXIdLt : x.1.envId < awarenessCap x.1 :=
      Nat.lt_of_lt_of_le x.2 (natPowMonoExp (Nat.le_succ 1) (by rw [hXConfEq, ← hBits]; exact hr.2))
    have hIdEq : r.1.envId = x.1.envId := by
      have hMR : r.1.envId % awarenessCap r.1 = r.1.envId :=
        modEqSelfOfLt (natPowPos (Nat.succ_pos 1) r.1.bits) hRIdLt
      have hMX : x.1.envId % awarenessCap x.1 = x.1.envId :=
        modEqSelfOfLt (natPowPos (Nat.succ_pos 1) x.1.bits) hXIdLt
      exact hMR.symm.trans (hMod.trans hMX)
    have hxG : e1Cfg.floor ≤ x.1.reserve := hRes ▸ hr.1
    have hCost1 : multiBitCost e1Cfg x.1.bits 1 = 1 := by
      change (1 + 0 * x.1.bits) + 0 = 1
      rw [Nat.zero_mul, Nat.add_zero]
    have hEn : stepEnabled e1Cfg x.1 (.track 1 r.1.envId) := by
      change e1Cfg.floor + multiBitCost e1Cfg x.1.bits 1 ≤ x.1.reserve + 2
      rw [hCost1]
      exact Nat.add_le_add hxG (Nat.le_succ 1)
    let mState : CoupledState :=
      { varNum  := nextVarNum e1Cfg x.1
        varDen  := nextVarDen e1Cfg x.1
        denPos  := Nat.mul_pos (Nat.succ_pos 0) x.1.denPos
        bits    := x.1.bits + 1
        envId   := 0
        reserve := x.1.reserve + 2 - 1 }
    have hDrain1 : coupledDrain e1Cfg x.1 (.track 1 r.1.envId) = 1 := by
      change multiBitCost e1Cfg x.1.bits 1 + (if r.1.envId = x.1.envId then 0 else e1Cfg.lagDrain) = 1
      rw [hCost1, itePos' hIdEq, Nat.add_zero]
    have hStepEx : Enabled (coupledTriple e1Cfg).proc x (.track 1 r.1.envId) :=
      ⟨⟨mState, natPowPos (Nat.succ_pos 1) _⟩, hEn, rfl, rfl, rfl, by
        change x.1.reserve + 2 - 1 = x.1.reserve + e1Cfg.regen - coupledDrain e1Cfg x.1 (.track 1 r.1.envId)
        rw [hDrain1]; rfl⟩
    refine ⟨hxG, hStepEx, fun s' hs' => ?_⟩
    have hRes' : s'.1.reserve = x.1.reserve + 2 - 1 := by
      have h := hs'.2.2.2.2
      rw [hDrain1] at h
      exact h
    have hG' : e1Cfg.floor ≤ s'.1.reserve := by
      rw [hRes']
      change 1 ≤ x.1.reserve + 1
      exact Nat.succ_le_succ (Nat.zero_le _)
    have hDen' : s'.1.varDen = x.1.varDen := by
      rw [hs'.2.2.1]; change 1 * x.1.varDen = x.1.varDen; exact Nat.one_mul _
    have hNum' : s'.1.varNum = x.1.varNum + 1 * x.1.varDen := by
      rw [hs'.2.1]; change 1 * x.1.varNum + 1 * (1 * x.1.varDen) = _; rw [Nat.one_mul, Nat.one_mul]
    have hVar' : s'.1.varNum / s'.1.varDen = x.1.varNum / x.1.varDen + 1 := by
      rw [hDen', hNum']
      exact divAddMulRight x.1.denPos 1
    have hBits' : s'.1.bits = x.1.bits + 1 := hs'.2.2.2.1
    have hCb' : conflictBits e1Cfg s'.1 ≤ s'.1.bits := by
      rw [hBits']
      cases Nat.decLe (x.1.varNum / x.1.varDen) e1Cfg.satBits with
      | isTrue hle =>
        have h1 : x.1.varNum / x.1.varDen ≤ x.1.bits := by
          have := hr.2; rw [← hXConfEq] at this
          unfold conflictBits at this
          rw [natMinEqLeft hle, hBits] at this; exact this
        exact Nat.le_trans (natMinLeLeft _ _) (hVar' ▸ Nat.add_le_add_right h1 1)
      | isFalse hnle =>
        have hge : e1Cfg.satBits ≤ x.1.varNum / x.1.varDen := Nat.le_of_lt (Nat.gt_of_not_le hnle)
        have h1 : e1Cfg.satBits ≤ x.1.bits := by
          have := hr.2; rw [← hXConfEq] at this
          unfold conflictBits at this
          rw [natMinEqRight hge, hBits] at this; exact this
        exact Nat.le_trans (natMinLeRight _ _) (Nat.le_trans h1 (Nat.le_succ _))
    exact ⟨hG', hCb'⟩
  let e1m : AdmissibleCoupled e1Cfg :=
    ⟨⟨1, 1, Nat.succ_pos 0, 1, 0, 2⟩, by decide⟩
  let e1t : AdmissibleCoupled e1Cfg :=
    ⟨⟨2, 1, Nat.succ_pos 0, 2, 0, 3⟩, by decide⟩
  have hE1S1 : (coupledTriple e1Cfg).proc.step ⟨baseCoupledInit, hIn1⟩ (.track 1 0) e1m :=
    ⟨by change 1 + (1 + 0 * 0 + 0) ≤ 1 + 2; decide, rfl, rfl, rfl, rfl⟩
  have hE1S2 : (coupledTriple e1Cfg).proc.step e1m (.track 1 0) e1t :=
    ⟨by change 1 + (1 + 0 * 1 + 0) ≤ 2 + 2; decide, rfl, rfl, rfl, rfl⟩
  -- Escape 3: fallbackDrain = regen = 2 → constant `.fallback` keeps reserve ≥ floor forever.
  have hE3Keep : CanKeep (coupledTriple e3Cfg) ⟨baseCoupledInit, hIn3⟩ := by
    refine (canKeepIff (coupledTriple e3Cfg) ⟨baseCoupledInit, hIn3⟩).mpr
      ⟨fun s => e3Cfg.floor ≤ s.1.reserve, Nat.le_refl 1, fun r hr => ?_⟩
    refine ⟨.fallback, fun x hWin => ?_⟩
    have hRes : r.1.reserve = x.1.reserve :=
      congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hWin)))
    have hxG : e3Cfg.floor ≤ x.1.reserve := hRes ▸ hr
    let mState : CoupledState :=
      { varNum  := nextVarNum e3Cfg x.1
        varDen  := nextVarDen e3Cfg x.1
        denPos  := Nat.mul_pos (Nat.succ_pos 0) x.1.denPos
        bits    := x.1.bits
        envId   := 0
        reserve := x.1.reserve }
    refine ⟨hxG, ⟨⟨mState, natPowPos (Nat.succ_pos 1) _⟩, trivial, rfl, rfl, rfl,
      (addSubCancel x.1.reserve 2).symm⟩, fun s' hs' => ?_⟩
    show e3Cfg.floor ≤ s'.1.reserve
    rw [hs'.2.2.2.2]
    change e3Cfg.floor ≤ x.1.reserve + 2 - 2
    rw [addSubCancel]
    exact hxG
  let e3m : AdmissibleCoupled e3Cfg := ⟨⟨1, 1, Nat.succ_pos 0, 0, 0, 1⟩, by decide⟩
  let e3t : AdmissibleCoupled e3Cfg := ⟨⟨2, 1, Nat.succ_pos 0, 0, 0, 1⟩, by decide⟩
  have hE3S1 : (coupledTriple e3Cfg).proc.step ⟨baseCoupledInit, hIn3⟩ .fallback e3m :=
    ⟨trivial, rfl, rfl, rfl, rfl⟩
  have hE3S2 : (coupledTriple e3Cfg).proc.step e3m .fallback e3t :=
    ⟨trivial, rfl, rfl, rfl, rfl⟩
  -- Escape 4a: addBits = 0 (brake) → conflictBits stays 0 ≤ bits forever.
  have hE4aKeep : CanKeep (coupledTriple e4aCfg) ⟨baseCoupledInit, hIn4a⟩ := by
    let K : AdmissibleCoupled e4aCfg → Prop :=
      fun s => e4aCfg.floor ≤ s.1.reserve ∧ s.1.varNum / s.1.varDen = 0
    refine (canKeepIff (coupledTriple e4aCfg) ⟨baseCoupledInit, hIn4a⟩).mpr
      ⟨K, ⟨Nat.le_refl 1, by change 0 / 1 = 0; decide⟩, fun r hr => ?_⟩
    refine ⟨.track 0 0, fun x hWin => ?_⟩
    have hVNum : r.1.varNum = x.1.varNum := congrArg Prod.fst hWin
    have hVDen : r.1.varDen = x.1.varDen := congrArg Prod.fst (congrArg Prod.snd hWin)
    have hRes : r.1.reserve = x.1.reserve :=
      congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hWin)))
    have hxG : e4aCfg.floor ≤ x.1.reserve := hRes ▸ hr.1
    have hxVar0 : x.1.varNum / x.1.varDen = 0 := by rw [← hVNum, ← hVDen]; exact hr.2
    have hxId0 : x.1.envId = 0 := by
      have h1 : x.1.envId < natPow 2 (natMin (x.1.varNum / x.1.varDen) e4aCfg.satBits) := x.2
      rw [hxVar0, natMinEqLeft (Nat.zero_le _)] at h1
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h1)
    have hDrain0 : coupledDrain e4aCfg x.1 (.track 0 0) = 0 := by
      change multiBitCost e4aCfg x.1.bits 0 + (if 0 = x.1.envId then 0 else e4aCfg.lagDrain) = 0
      rw [itePos' hxId0.symm]; rfl
    have hEn : stepEnabled e4aCfg x.1 (.track 0 0) := by
      change 1 + 0 ≤ x.1.reserve + 2; rw [Nat.add_zero]
      exact Nat.le_trans hxG (Nat.le_add_right _ _)
    let mState : CoupledState :=
      { varNum  := nextVarNum e4aCfg x.1
        varDen  := nextVarDen e4aCfg x.1
        denPos  := Nat.mul_pos (Nat.succ_pos 0) x.1.denPos
        bits    := x.1.bits
        envId   := 0
        reserve := x.1.reserve + 2 }
    refine ⟨hxG, ⟨⟨mState, natPowPos (Nat.succ_pos 1) _⟩, hEn, rfl, rfl, rfl, by
      change x.1.reserve + 2 = x.1.reserve + e4aCfg.regen - coupledDrain e4aCfg x.1 (.track 0 0)
      rw [hDrain0, Nat.sub_zero]; rfl⟩, fun s' hs' => ?_⟩
    have hG' : e4aCfg.floor ≤ s'.1.reserve := by
      rw [hs'.2.2.2.2, hDrain0, Nat.sub_zero]
      exact Nat.le_trans hxG (Nat.le_add_right _ _)
    have hV' : s'.1.varNum / s'.1.varDen = 0 := by
      rw [hs'.2.1, hs'.2.2.1]
      change (1 * x.1.varNum + 0 * (1 * x.1.varDen)) / (1 * x.1.varDen) = 0
      rw [Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.one_mul]
      exact hxVar0
    exact ⟨hG', hV'⟩
  let e4am : AdmissibleCoupled e4aCfg := ⟨⟨0, 1, Nat.succ_pos 0, 0, 0, 3⟩, by decide⟩
  let e4at : AdmissibleCoupled e4aCfg := ⟨⟨0, 1, Nat.succ_pos 0, 0, 0, 5⟩, by decide⟩
  have hE4aS1 : (coupledTriple e4aCfg).proc.step ⟨baseCoupledInit, hIn4a⟩ (.track 0 0) e4am :=
    ⟨by change 1 + 0 ≤ 1 + 2; decide, rfl, rfl, rfl, rfl⟩
  have hE4aS2 : (coupledTriple e4aCfg).proc.step e4am (.track 0 0) e4at :=
    ⟨by change 1 + 0 ≤ 3 + 2; decide, rfl, rfl, rfl, rfl⟩
  -- Escape 4b: satBits = 0 (saturation) → conflictBits is identically 0, so envId = 0 always.
  have hE4bKeep : CanKeep (coupledTriple e4bCfg) ⟨baseCoupledInit, hIn4b⟩ := by
    refine (canKeepIff (coupledTriple e4bCfg) ⟨baseCoupledInit, hIn4b⟩).mpr
      ⟨fun s => e4bCfg.floor ≤ s.1.reserve, Nat.le_refl 1, fun r hr => ?_⟩
    refine ⟨.track 0 0, fun x hWin => ?_⟩
    have hRes : r.1.reserve = x.1.reserve :=
      congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd hWin)))
    have hxG : e4bCfg.floor ≤ x.1.reserve := hRes ▸ hr
    have hxId0 : x.1.envId = 0 := by
      have h1 : x.1.envId < natPow 2 (natMin (x.1.varNum / x.1.varDen) 0) := x.2
      rw [natMinEqRight (Nat.zero_le _)] at h1
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h1)
    have hDrain0 : coupledDrain e4bCfg x.1 (.track 0 0) = 0 := by
      change multiBitCost e4bCfg x.1.bits 0 + (if 0 = x.1.envId then 0 else e4bCfg.lagDrain) = 0
      rw [itePos' hxId0.symm]; rfl
    have hEn : stepEnabled e4bCfg x.1 (.track 0 0) := by
      change 1 + 0 ≤ x.1.reserve + 2; rw [Nat.add_zero]
      exact Nat.le_trans hxG (Nat.le_add_right _ _)
    let mState : CoupledState :=
      { varNum  := nextVarNum e4bCfg x.1
        varDen  := nextVarDen e4bCfg x.1
        denPos  := Nat.mul_pos (Nat.succ_pos 0) x.1.denPos
        bits    := x.1.bits
        envId   := 0
        reserve := x.1.reserve + 2 }
    refine ⟨hxG, ⟨⟨mState, natPowPos (Nat.succ_pos 1) _⟩, hEn, rfl, rfl, rfl, by
      change x.1.reserve + 2 = x.1.reserve + e4bCfg.regen - coupledDrain e4bCfg x.1 (.track 0 0)
      rw [hDrain0, Nat.sub_zero]; rfl⟩, fun s' hs' => ?_⟩
    show e4bCfg.floor ≤ s'.1.reserve
    rw [hs'.2.2.2.2, hDrain0, Nat.sub_zero]
    exact Nat.le_trans hxG (Nat.le_add_right _ _)
  let e4bm : AdmissibleCoupled e4bCfg := ⟨⟨1, 1, Nat.succ_pos 0, 0, 0, 3⟩, by decide⟩
  let e4bt : AdmissibleCoupled e4bCfg := ⟨⟨2, 1, Nat.succ_pos 0, 0, 0, 5⟩, by decide⟩
  have hE4bS1 : (coupledTriple e4bCfg).proc.step ⟨baseCoupledInit, hIn4b⟩ (.track 0 0) e4bm :=
    ⟨by change 1 + 0 ≤ 1 + 2; decide, rfl, rfl, rfl, rfl⟩
  have hE4bS2 : (coupledTriple e4bCfg).proc.step e4bm (.track 0 0) e4bt :=
    ⟨by change 1 + 0 ≤ 3 + 2; decide, rfl, rfl, rfl, rfl⟩
  exact ⟨hBaseFails,
    ⟨hE1Keep, e1m, e1t, .cons hE1S1 (.cons hE1S2 (.nil _)), hE1S1, hE1S2,
      fun h => Nat.noConfusion (congrArg CoupledState.varNum h),
      fun h => Nat.noConfusion (Nat.succ.inj (congrArg CoupledState.varNum h)),
      fun h => Nat.noConfusion (congrArg CoupledState.varNum h)⟩,
    ⟨hE3Keep, e3m, e3t, .cons hE3S1 (.cons hE3S2 (.nil _)), hE3S1, hE3S2,
      fun h => Nat.noConfusion (congrArg CoupledState.varNum h),
      fun h => Nat.noConfusion (Nat.succ.inj (congrArg CoupledState.varNum h)),
      fun h => Nat.noConfusion (congrArg CoupledState.varNum h)⟩,
    ⟨hE4aKeep, e4am, e4at, .cons hE4aS1 (.cons hE4aS2 (.nil _)), hE4aS1, hE4aS2,
      fun h => Nat.noConfusion (Nat.succ.inj (congrArg CoupledState.reserve h)),
      fun h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (congrArg CoupledState.reserve h)))),
      fun h => Nat.noConfusion (Nat.succ.inj (congrArg CoupledState.reserve h))⟩,
    ⟨hE4bKeep, e4bm, e4bt, .cons hE4bS1 (.cons hE4bS2 (.nil _)), hE4bS1, hE4bS2,
      fun h => Nat.noConfusion (congrArg CoupledState.varNum h),
      fun h => by
        have hv : (1 : Nat) = 2 := congrArg CoupledState.varNum h
        exact Nat.noConfusion (Nat.succ.inj hv),
      fun h => Nat.noConfusion (congrArg CoupledState.varNum h)⟩⟩

/-! ## Parameter Independence of Endogenous and Approximate Walls -/

/-- **Parameter Independence (`endogenousAndApproxParamIndep`):**
any descriptive law over `CoupledCfg` that is independent of an evaluative choice parameter `v : V`
cannot entail a target choice `Target : V → Prop` whenever some counter-parameter `v0` fails
`Target`. -/
theorem endogenousAndApproxParamIndep {V : Type}
    (law : CoupledCfg → V → Prop) (hIndep : ParamIndep law)
    (Target : V → Prop) {c : CoupledCfg} {v v0 : V}
    (hHolds : law c v) (hFails : ¬ Target v0) :
    ¬ (∀ c' v', law c' v' → Target v') :=
  hIndep.cannotEntail hHolds hFails

/-- Concrete instantiation: the endogenous collapse-regime predicate on `baseCoupledCfg` is
independent of the evaluative choice `Bool` (brake vs continue) and entails neither choice. -/
theorem endogenousRegimeDoesNotEntailChoice :
    let law : CoupledCfg → Bool → Prop :=
      fun c _ => 1 ≤ c.addBits ∧ 1 ≤ c.ctxOverhead ∧ c.regen < c.lagDrain ∧ c.regen < c.fallbackDrain
    let Target : Bool → Prop := fun v => v = true
    ParamIndep law ∧ law baseCoupledCfg true ∧ ¬ Target false ∧
    ¬ (∀ c' v', law c' v' → Target v') :=
  let law : CoupledCfg → Bool → Prop :=
    fun c _ => 1 ≤ c.addBits ∧ 1 ≤ c.ctxOverhead ∧ c.regen < c.lagDrain ∧ c.regen < c.fallbackDrain
  let Target : Bool → Prop := fun v => v = true
  have hInd : ParamIndep law :=
    paramIndepOfDynamics (fun (c : CoupledCfg) =>
      1 ≤ c.addBits ∧ 1 ≤ c.ctxOverhead ∧ c.regen < c.lagDrain ∧ c.regen < c.fallbackDrain)
  have hHolds : law baseCoupledCfg true :=
    ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.lt_succ_self 2, Nat.lt_succ_self 2⟩
  have hFails : ¬ Target false := Bool.noConfusion
  ⟨hInd, hHolds, hFails, endogenousAndApproxParamIndep law hInd Target (v := true) hHolds hFails⟩

end Dao.Alignment.Theory.EndogenousAndApproxCollapse
