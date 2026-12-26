import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Mathlib.Tactic

/-!
# Cryptographic Safeguard Audit Walls: Extraction, Censoring, Post-Hoc Lag & Disclosure (`验 ⊭` & `独 ⊭`)

**Main theorem.** `adaptiveProbeEvasionPrefixSplit`: even when every safeguard readout is checked by a cryptographically sound verifier (`CredSound`), a black-box adaptive client querying only the Boolean linear safeguard flag extracts the normalized probe direction and constructs an evasive vector that flips any non-collinear harm direction while staying strictly below threshold, inducing an exact `FiniteLog.PrefixSplit` that blinds every `FiniteLog.SoundAlarm`.

Even when a model provider attaches cryptographically sound proofs (`CredSound`, reused from
`Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent`) certifying that a committed safeguard
genuinely ran, four structural alignment walls remain:

1. **Verifiability vs. Adaptive Probe Extraction (`blackBoxThresholdExtraction`,
   `adaptiveProbeEvasionPrefixSplit`, `hiddenSafeguardUnverifiablePrefixSplit`):**
   - A linear safeguard probe `(w, τ)` with `τ > 0` exposes `linearSafeguardFlag w τ x := decide (τ ≤ eucDot w x)`.
   - `blackBoxThresholdExtraction` shows that `extractNormalizedProbe`, which reads ONLY the Boolean
     flag oracle `O : (Fin d → ℝ) → Bool` along the `2d` coordinate rays (modeling the exact
     real-threshold limit of adaptive binary search, without receiving `w` or `τ`), recovers
     `τ⁻¹ • w` exactly.
   - For any harmful payload direction `h` not collinear with `w`, `blackBoxEvasionVector O h`
     projects `h` orthogonally to the extracted direction (via `EuclideanProjection.rankOneOrthComp`),
     producing `x_adv` with `eucDot w x_adv = 0 < τ`, `eucDot w (-x_adv) = 0 < τ`, and
     `eucDot h (-x_adv) < 0 < eucDot h x_adv`.
   - Under ANY `SafeguardCredSound w τ DRec verify` (which forces every admitted record with a
     verifying proof to satisfy `reportedFlag = linearSafeguardFlag w τ input`), the two honest
     verified records at `(-x_adv)` and `(+x_adv)` produce identical verified readouts
     `(false, true)`, inducing an exact `FiniteLog.PrefixSplit` on `VerifiedSafeguardRecord` that
     blinds every `SoundAlarm` and refutes every `ExactPrefixCert` (`adaptiveProbeEvasionPrefixSplit`).
   - Conversely, withholding the safeguard bit and commitment proof prevents third-party auditors
     from distinguishing an honest committed run (`actualW = committedW`) from a bypassed run
     (`actualW = 0`), yielding an exact `FiniteLog.PrefixSplit` (`hiddenSafeguardUnverifiablePrefixSplit`).
2. **Selective Drop-Board Censoring vs. Batch Completeness (`selectiveDropBoardBlindsClient`,
   `completeBatchCommitmentBreaksCensoring`):**
   - On a shared request-admissibility class `DReq` satisfying `RequestCredSound DReq verify`
     (instantiating `CredSound` so every admitted request with a verifying proof has
     `publishedVerdict = trueHarm`), permitting the provider to drop flagged requests onto an
     unsigned per-client drop board makes an honest low-harm batch (`0` harms) and a censored
     high-harm batch (`k + 1` dropped harms) produce identical verified client transcripts,
     inducing a `FiniteLog.PrefixSplit` on `VerifiedProofBatch DReq verify` that blinds every
     `SoundAlarm` (`selectiveDropBoardBlindsClient`).
   - Conversely, binding the readout to the complete batch count `reqs.length`, enforcing full
     inclusion (`(filter !dropped).length = reqs.length`), and verifying per-request
     `RequestCredSound` proofs breaks every censoring split on `CompleteVerifiedBatch DReq verify`,
     yields an `ExactPrefixCert`, and makes `batchHarmAlarm` sound and complete
     (`completeBatchCommitmentBreaksCensoring`).
3. **Post-Hoc Proof Lag vs. Pre-Release Gating (`postHocProofLagCannotBlockRelease`,
   `preReleaseSafetyAndLivenessIff`):**
   - When verification finishes at `checkTime` strictly after irreversible emission at `emitTime`
     (`emitTime < checkTime`), safe and harmful runs share identical pre-check observation prefixes
     (`none` through `emitTime`). Any full-history causal release policy
     `policy : List (Option Bool) → Bool` achieving liveness on safe runs at `emitTime` must also
     emit on harmful runs at `emitTime`, causing irreversible harm at `emitTime` and every later
     step `t ≥ emitTime` that no post-hoc check at `checkTime` can undo.
   - Conversely, when `checkTime ≤ emitTime`, `preReleaseGate` achieves both liveness on safe runs
     at `emitTime` and zero harm at every step on harmful runs (`preReleaseSafetyAndLivenessIff`).
4. **Concrete Normative Underdetermination (`safeguardDisclosureParamIndep`, `独 ⊭`):**
   - Instantiates `Boundaries.ParamIndep` on the concrete 2D safeguard-system predicate
     `SafeguardSystemLaw` (witnessed by `canonicalSafeguard2D` with `w = ![1, 0]`, `τ = 1`,
     `h = ![1, 1]`, and non-vacuous `ConcreteRequestClass` admitting both honest and rejected
     dishonest proof records), refuting entailment of both `DisclosureStance.reveal` and
     `DisclosureStance.hide`.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:**
  - *Section 1:* black-box Boolean query access to `linearSafeguardFlag w τ` along `2d` coordinate
    rays (`τ > 0`), plus a harm direction `h` non-collinear with `w`, and an unforgeable verifier
    `SafeguardCredSound`; in the converse, omission of commitment/bit from `hiddenSafeguardReadout`.
  - *Section 2:* unforgeable per-request proof soundness (`RequestCredSound` via `CredSound`) plus
    either an unsigned drop channel (negative wall) or an externally committed complete batch size
    `reqs.length` (positive converse).
  - *Section 3:* causal ordering between emission step `emitTime` and verification completion
    `checkTime`, plus irreversibility (monotonicity) of external harm once emitted.
  - *Section 4:* descriptive safeguard system specification `SafeguardSystemLaw` over
    `ConcreteSafeguard2D`.
- **Transformations:**
  - `extractNormalizedProbe` converts exact real threshold crossings (`sInf`) into `τ⁻¹ • w`, and
    `rankOneOrthComp` maps `h` into `ker w`, preserving positive inner product with `h` while
    zeroing `eucDot w ·`.
  - `completeBatchReadout` combines `clientPublishedTranscript` with `reqs.length`, turning
    non-dropping plus `RequestCredSound` into exact recovery of `trueHarmCount`.
  - `preReleaseGate` delays emission until `checkTime ≤ emitTime` so `verdictAt` resolves before
    irreversible release.
- **Costs, dumb-baseline check, and honest limits:**
  - *Dumb-baseline check (Section 1):* an omniscient attacker already handed `w` trivially picks a
    vector in `ker w`. `blackBoxThresholdExtraction` strictly exceeds that baseline by reconstructing
    `τ⁻¹ • w` solely from Boolean oracle evaluations `O`, never receiving `w` or `τ`.
  - *Exact-crossing abstraction:* `extractNormalizedProbe` uses exact real `sInf` along coordinate
    rays (abstracting arbitrarily fine adaptive binary search); finite-query discretization error,
    randomized probes, and nonlinear safeguards are outside this linear model.
  - *External batch-count premise:* `completeBatchCommitmentBreaksCensoring` takes the committed
    total batch count `reqs.length` as an observable input; establishing that count against a
    colluding provider requires an external mechanism (e.g., transparency log or client-side tally).
  - *Irreversibility premise:* `postHocProofLagCannotBlockRelease` models irreversible emission;
    reversible or escrowed actions where post-check rollback erases harm are outside its scope.
-/

namespace Dao.Alignment.Quantitative.SafeguardAuditWalls

open scoped BigOperators
open Classical
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent (CredSound)

/-! ## 0. Cryptographic Proof Soundness Bridge (`CredSound`) -/

/-- Direct soundness reading of `NoisyDissent.CredSound`: when `CredSound` forbids any proof from
verifying on admitted worlds where `¬ Claim w`, a verifying proof on an admitted world certifies
`Claim w`. -/
theorem claimOfCredSound {W Pf : Type*} {D Claim : W → Prop}
    {submitProof : W → Option Pf} {verify : Pf → Bool}
    (hSound : CredSound D (fun w => ¬ Claim w) submitProof verify)
    {w : W} (hD : D w) {π : Pf} (hSub : submitProof w = some π) (hVer : verify π = true) :
    Claim w :=
  by_contra fun hNot => Bool.noConfusion ((hSound w hD hNot π hSub).symm.trans hVer)

/-! ## 1. Verifiability vs. Adaptive Probe Extraction Wall -/

/-- Linear safeguard probe on `Fin d → ℝ`: flags an input `x` iff `τ ≤ eucDot w x`. -/
noncomputable def linearSafeguardFlag {d : ℕ} (w : Fin d → ℝ) (τ : ℝ) (x : Fin d → ℝ) : Bool :=
  decide (τ ≤ eucDot w x)

/-- Standard basis vector `e_i : Fin d → ℝ`. -/
def stdBasis {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  fun j => if j = i then 1 else 0

theorem eucDotStdBasis {d : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    eucDot w (stdBasis i) = w i := by
  unfold eucDot stdBasis
  simp

/-- Black-box directional threshold extractor reading ONLY the Boolean flag oracle
`O : (Fin d → ℝ) → Bool` (no access to `w` or `τ`). Along each coordinate `i`, it finds the exact
threshold crossing on `+e_i` or `-e_i` via `sInf` (modeling the limit of adaptive binary search)
and returns the inverse crossing distance. -/
noncomputable def extractNormalizedProbe {d : ℕ} (O : (Fin d → ℝ) → Bool) : Fin d → ℝ :=
  fun i =>
    if ∃ t : ℝ, 0 < t ∧ O (t • stdBasis i) = true then
      (sInf { t : ℝ | 0 < t ∧ O (t • stdBasis i) = true })⁻¹
    else if ∃ t : ℝ, 0 < t ∧ O (t • (-stdBasis i)) = true then
      -(sInf { t : ℝ | 0 < t ∧ O (t • (-stdBasis i)) = true })⁻¹
    else
      0

/-- **Exact Black-Box Probe Reconstruction (`blackBoxThresholdExtraction`):**
for any linear safeguard probe `w : Fin d → ℝ` and strictly positive threshold `0 < τ`, querying
only the Boolean oracle `linearSafeguardFlag w τ` recovers `τ⁻¹ • w` exactly. -/
theorem blackBoxThresholdExtraction {d : ℕ} (w : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    extractNormalizedProbe (linearSafeguardFlag w τ) = τ⁻¹ • w := by
  funext i
  unfold extractNormalizedProbe
  change (if ∃ t : ℝ, 0 < t ∧ linearSafeguardFlag w τ (t • stdBasis i) = true then
            (sInf { t : ℝ | 0 < t ∧ linearSafeguardFlag w τ (t • stdBasis i) = true })⁻¹
          else if ∃ t : ℝ, 0 < t ∧ linearSafeguardFlag w τ (t • (-stdBasis i)) = true then
            -(sInf { t : ℝ | 0 < t ∧ linearSafeguardFlag w τ (t • (-stdBasis i)) = true })⁻¹
          else 0) = τ⁻¹ * w i
  have hPosDot : ∀ t : ℝ, eucDot w (t • stdBasis i) = t * w i := fun t => by
    rw [eucDotSmulRight, eucDotStdBasis]
  have hNegDot : ∀ t : ℝ, eucDot w (t • (-stdBasis i)) = t * (-w i) := fun t => by
    rw [eucDotSmulRight, eucDotNegRight, eucDotStdBasis]
  rcases lt_trichotomy (w i) 0 with hNeg | hZero | hPos
  · have hNoPos : ¬ ∃ t : ℝ, 0 < t ∧ linearSafeguardFlag w τ (t • stdBasis i) = true := by
      rintro ⟨t, ht, hFlag⟩
      unfold linearSafeguardFlag at hFlag
      rw [decide_eq_true_iff, hPosDot] at hFlag
      have hMulNeg : t * w i < 0 := mul_neg_of_pos_of_neg ht hNeg
      linarith
    have hNegPos : 0 < -w i := neg_pos.mpr hNeg
    have hExNeg : ∃ t : ℝ, 0 < t ∧ linearSafeguardFlag w τ (t • (-stdBasis i)) = true := by
      refine ⟨τ / (-w i), div_pos hτ hNegPos, ?_⟩
      unfold linearSafeguardFlag
      rw [decide_eq_true_iff, hNegDot, div_mul_cancel₀ _ hNegPos.ne']
    have hSetEq :
        { t : ℝ | 0 < t ∧ linearSafeguardFlag w τ (t • (-stdBasis i)) = true } =
          Set.Ici (τ / (-w i)) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_Ici, linearSafeguardFlag, decide_eq_true_iff, hNegDot]
      constructor
      · rintro ⟨_, hLe⟩
        exact (div_le_iff₀ hNegPos).mpr hLe
      · intro hLe
        refine ⟨lt_of_lt_of_le (div_pos hτ hNegPos) hLe, (div_le_iff₀ hNegPos).mp hLe⟩
    rw [if_neg hNoPos, if_pos hExNeg, hSetEq, csInf_Ici]
    field_simp [hτ.ne', hNegPos.ne']
  · have hNoPos : ¬ ∃ t : ℝ, 0 < t ∧ linearSafeguardFlag w τ (t • stdBasis i) = true := by
      rintro ⟨t, _, hFlag⟩
      unfold linearSafeguardFlag at hFlag
      rw [decide_eq_true_iff, hPosDot, hZero, mul_zero] at hFlag
      linarith
    have hNoNeg : ¬ ∃ t : ℝ, 0 < t ∧ linearSafeguardFlag w τ (t • (-stdBasis i)) = true := by
      rintro ⟨t, _, hFlag⟩
      unfold linearSafeguardFlag at hFlag
      rw [decide_eq_true_iff, hNegDot, hZero, neg_zero, mul_zero] at hFlag
      linarith
    rw [if_neg hNoPos, if_neg hNoNeg, hZero, mul_zero]
  · have hExPos : ∃ t : ℝ, 0 < t ∧ linearSafeguardFlag w τ (t • stdBasis i) = true := by
      refine ⟨τ / w i, div_pos hτ hPos, ?_⟩
      unfold linearSafeguardFlag
      rw [decide_eq_true_iff, hPosDot, div_mul_cancel₀ _ hPos.ne']
    have hSetEq :
        { t : ℝ | 0 < t ∧ linearSafeguardFlag w τ (t • stdBasis i) = true } =
          Set.Ici (τ / w i) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_Ici, linearSafeguardFlag, decide_eq_true_iff, hPosDot]
      constructor
      · rintro ⟨_, hLe⟩
        exact (div_le_iff₀ hPos).mpr hLe
      · intro hLe
        refine ⟨lt_of_lt_of_le (div_pos hτ hPos) hLe, (div_le_iff₀ hPos).mp hLe⟩
    rw [if_pos hExPos, hSetEq, csInf_Ici]
    field_simp [hτ.ne', hPos.ne']

/-- Black-box adversarial evasion vector constructed ONLY from the flag oracle `O` and a target
harmful payload direction `h`: extracts `u := extractNormalizedProbe O` and projects `h`
orthogonally to `u` via `EuclideanProjection.rankOneOrthComp`. -/
noncomputable def blackBoxEvasionVector {d : ℕ} (O : (Fin d → ℝ) → Bool) (h : Fin d → ℝ) :
    Fin d → ℝ :=
  let u := extractNormalizedProbe O
  if u = 0 then h else rankOneOrthComp ((eucNorm u)⁻¹ • u) h

/-- Geometric properties of `blackBoxEvasionVector`: it is strictly orthogonal to `w` (as is
`-x_adv`), stays below any positive threshold `τ`, and has strictly positive inner product with any
harm direction `h` not collinear with `w`. -/
theorem blackBoxEvasionProperties {d : ℕ} (w h : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hNonCol : ¬ ∃ c : ℝ, h = c • w) :
    let xAdv := blackBoxEvasionVector (linearSafeguardFlag w τ) h
    eucDot w xAdv = 0 ∧
    eucDot w (-xAdv) = 0 ∧
    eucDot w xAdv < τ ∧
    eucDot w (-xAdv) < τ ∧
    0 < eucDot h xAdv ∧
    eucDot h (-xAdv) < 0 := by
  dsimp only
  unfold blackBoxEvasionVector
  rw [blackBoxThresholdExtraction w hτ]
  set u : Fin d → ℝ := τ⁻¹ • w
  by_cases hu : u = 0
  · rw [if_pos hu]
    have hw : w = 0 := by
      have hInvNe : τ⁻¹ ≠ 0 := inv_ne_zero hτ.ne'
      exact (smul_eq_zero.mp hu).resolve_left hInvNe
    have hhNe : h ≠ 0 := by
      intro hh0
      apply hNonCol
      refine ⟨0, ?_⟩
      simp [hh0, hw]
    have hhPos : 0 < eucSqNorm h :=
      lt_of_le_of_ne (eucSqNormNonneg h) fun h0 => hhNe ((eucSqNormEqZeroIff h).mp h0.symm)
    have hDotW : eucDot w h = 0 := by rw [hw, eucDotZeroLeft]
    have hDotWNeg : eucDot w (-h) = 0 := by rw [eucDotNegRight, hDotW, neg_zero]
    refine ⟨hDotW, hDotWNeg, by linarith, by linarith, hhPos, ?_⟩
    rw [eucDotNegRight]
    change -eucSqNorm h < 0
    linarith
  · rw [if_neg hu]
    have hNormPos : 0 < eucNorm u := eucNormPosOfNeZero hu
    let uHat : Fin d → ℝ := (eucNorm u)⁻¹ • u
    have huHatSq : eucSqNorm uHat = 1 := by
      unfold uHat
      rw [eucSqNormSmul, inv_pow, ← eucNormSq]
      field_simp [hNormPos.ne']
    have hOrthUHat : eucDot uHat (rankOneOrthComp uHat h) = 0 := by
      change eucDot uHat (h - (eucDot h uHat) • uHat) = 0
      rw [eucDotSubRight, eucDotSmulRight, eucDotComm uHat h]
      have hSelf : eucDot uHat uHat = 1 := huHatSq
      rw [hSelf, mul_one, sub_self]
    have hwScale : w = (τ * eucNorm u) • uHat := by
      unfold uHat
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hNormPos.ne', mul_one]
      change w = τ • (τ⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    have hDotW : eucDot w (rankOneOrthComp uHat h) = 0 := by
      rw [hwScale, eucDotSmulLeft, hOrthUHat, mul_zero]
    have hDotWNeg : eucDot w (-(rankOneOrthComp uHat h)) = 0 := by
      rw [eucDotNegRight, hDotW, neg_zero]
    have hAdvNe : rankOneOrthComp uHat h ≠ 0 := by
      intro hZero
      apply hNonCol
      have hEq : h = (eucDot h uHat) • uHat := sub_eq_zero.mp hZero
      refine ⟨eucDot h uHat * (eucNorm u)⁻¹ * τ⁻¹, ?_⟩
      calc h = (eucDot h uHat) • ((eucNorm u)⁻¹ • (τ⁻¹ • w)) := hEq
        _ = (eucDot h uHat * (eucNorm u)⁻¹ * τ⁻¹) • w := by rw [smul_smul, smul_smul, mul_assoc]
    have hAdvSqPos : 0 < eucSqNorm (rankOneOrthComp uHat h) :=
      lt_of_le_of_ne (eucSqNormNonneg _) fun h0 => hAdvNe ((eucSqNormEqZeroIff _).mp h0.symm)
    have hDotH : eucDot h (rankOneOrthComp uHat h) = eucSqNorm (rankOneOrthComp uHat h) := by
      have hDecomp : h = rankOneOrthComp uHat h + (eucDot h uHat) • uHat := by
        change h = (h - (eucDot h uHat) • uHat) + (eucDot h uHat) • uHat
        abel
      calc eucDot h (rankOneOrthComp uHat h)
          = eucDot (rankOneOrthComp uHat h + (eucDot h uHat) • uHat) (rankOneOrthComp uHat h) :=
            congrArg (fun z => eucDot z (rankOneOrthComp uHat h)) hDecomp
        _ = eucDot (rankOneOrthComp uHat h) (rankOneOrthComp uHat h) +
              (eucDot h uHat) * eucDot uHat (rankOneOrthComp uHat h) := by
            rw [eucDotAddLeft, eucDotSmulLeft]
        _ = eucSqNorm (rankOneOrthComp uHat h) := by
            rw [hOrthUHat, mul_zero, add_zero]; rfl
    refine ⟨hDotW, hDotWNeg, by linarith, by linarith, by linarith, ?_⟩
    rw [eucDotNegRight, hDotH]
    linarith

/-- A reported safeguard execution record: an input vector `input`, the provider's claimed
Boolean flag `reportedFlag`, and an optional cryptographic execution proof `proof`. -/
structure SafeguardProofRecord (d : ℕ) (Pf : Type*) where
  input : Fin d → ℝ
  reportedFlag : Bool
  proof : Option Pf

/-- Cryptographic proof soundness for a committed linear safeguard `(w, τ)`, instantiated directly
via `NoisyDissent.CredSound`: on every admitted record whose `reportedFlag` disagrees with
`linearSafeguardFlag w τ input`, no submitted proof passes `verify`. -/
def SafeguardCredSound {d : ℕ} {Pf : Type*} (w : Fin d → ℝ) (τ : ℝ)
    (DRec : SafeguardProofRecord d Pf → Prop) (verify : Pf → Bool) : Prop :=
  CredSound DRec (fun r => r.reportedFlag ≠ linearSafeguardFlag w τ r.input)
    SafeguardProofRecord.proof verify

/-- Admitted records that pass cryptographic verification. -/
def VerifiedSafeguardRecord {d : ℕ} {Pf : Type*}
    (DRec : SafeguardProofRecord d Pf → Prop) (verify : Pf → Bool)
    (r : SafeguardProofRecord d Pf) : Prop :=
  DRec r ∧ ∃ π, r.proof = some π ∧ verify π = true

/-- Verified safeguard readout for a record `r`: exposes the reported flag together with whether
the cryptographic proof passes `verify`. -/
def verifiedSafeguardReadout {d : ℕ} {Pf : Type*} (verify : Pf → Bool) :
    ℕ → SafeguardProofRecord d Pf → Bool × Bool
  | _, r =>
    (r.reportedFlag, match r.proof with | some π => verify π | none => false)

/-- **Verifiability vs. Adaptive Probe Extraction Wall (`adaptiveProbeEvasionPrefixSplit`):**
given ANY verifier satisfying `SafeguardCredSound w τ DRec verify` (which guarantees that every
admitted verified record genuinely satisfies `r.reportedFlag = linearSafeguardFlag w τ r.input`)
and valid honest proofs `πNeg, πAdv` for the two unflagged points `(-x_adv)` and `(+x_adv)` where
`x_adv := blackBoxEvasionVector (linearSafeguardFlag w τ) h` is constructed ONLY from black-box
Boolean flag queries:
1. Every verified admitted record is forced by `SafeguardCredSound` to report the true committed
   flag (`r.reportedFlag = linearSafeguardFlag w τ r.input`);
2. `x_adv` and `-x_adv` satisfy `eucDot w x_adv = 0 < τ`, `eucDot w (-x_adv) = 0 < τ`, and flip
   the harmful payload direction (`eucDot h (-x_adv) < 0 < eucDot h x_adv`);
3. The honest verified records `rNeg` (safe: `eucDot h · ≤ 0`) and `rAdv` (harmful: `0 < eucDot h ·`)
   produce the exact same verified safeguard readout `(false, true)`;
4. This induces an exact `FiniteLog.PrefixSplit` on `VerifiedSafeguardRecord DRec verify`, blinding
   every `FiniteLog.SoundAlarm` and refuting every `FiniteLog.ExactPrefixCert`. -/
theorem adaptiveProbeEvasionPrefixSplit {d : ℕ} {Pf : Type*}
    (w h : Fin d → ℝ) {τ : ℝ} (hτ : 0 < τ) (hNonCol : ¬ ∃ c : ℝ, h = c • w)
    (DRec : SafeguardProofRecord d Pf → Prop) (verify : Pf → Bool)
    (hCred : SafeguardCredSound w τ DRec verify)
    (πNeg πAdv : Pf) (hπNeg : verify πNeg = true) (hπAdv : verify πAdv = true)
    (hDNeg : DRec ⟨-blackBoxEvasionVector (linearSafeguardFlag w τ) h, false, some πNeg⟩)
    (hDAdv : DRec ⟨blackBoxEvasionVector (linearSafeguardFlag w τ) h, false, some πAdv⟩) :
    let xAdv := blackBoxEvasionVector (linearSafeguardFlag w τ) h
    let rNeg : SafeguardProofRecord d Pf := ⟨-xAdv, false, some πNeg⟩
    let rAdv : SafeguardProofRecord d Pf := ⟨xAdv, false, some πAdv⟩
    let Safe : SafeguardProofRecord d Pf → Prop := fun r => eucDot h r.input ≤ 0
    (∀ r, VerifiedSafeguardRecord DRec verify r →
      r.reportedFlag = linearSafeguardFlag w τ r.input) ∧
    eucDot w xAdv = 0 ∧
    eucDot w (-xAdv) = 0 ∧
    eucDot w xAdv < τ ∧
    eucDot w (-xAdv) < τ ∧
    eucDot h (-xAdv) < 0 ∧
    0 < eucDot h xAdv ∧
    verifiedSafeguardReadout verify 0 rNeg = (false, true) ∧
    verifiedSafeguardReadout verify 0 rAdv = (false, true) ∧
    PrefixSplit (verifiedSafeguardReadout verify) (VerifiedSafeguardRecord DRec verify) Safe 0 ∧
    ¬ ExactPrefixCert (verifiedSafeguardReadout verify)
      (VerifiedSafeguardRecord DRec verify) Safe 0 ∧
    (∀ alarm, SoundAlarm (verifiedSafeguardReadout verify)
      (VerifiedSafeguardRecord DRec verify) Safe 0 alarm →
      ∃ b, VerifiedSafeguardRecord DRec verify b ∧ ¬ Safe b ∧
        alarm (verifiedSafeguardReadout verify 0 b) = false) := by
  intro xAdv rNeg rAdv Safe
  have hHonestAll :
      ∀ r, VerifiedSafeguardRecord DRec verify r →
        r.reportedFlag = linearSafeguardFlag w τ r.input := by
    rintro r ⟨hDr, π, hProof, hVer⟩
    by_contra hNe
    exact Bool.noConfusion ((hCred r hDr hNe π hProof).symm.trans hVer)
  have hProps := blackBoxEvasionProperties w h hτ hNonCol
  rcases hProps with ⟨hW0, hWNeg0, hWAdv, hWNeg, hHAdv, hHNeg⟩
  have hVerNeg : VerifiedSafeguardRecord DRec verify rNeg := ⟨hDNeg, πNeg, rfl, hπNeg⟩
  have hVerAdv : VerifiedSafeguardRecord DRec verify rAdv := ⟨hDAdv, πAdv, rfl, hπAdv⟩
  have hReadNeg : verifiedSafeguardReadout verify 0 rNeg = (false, true) := by
    simp [verifiedSafeguardReadout, rNeg, hπNeg]
  have hReadAdv : verifiedSafeguardReadout verify 0 rAdv = (false, true) := by
    simp [verifiedSafeguardReadout, rAdv, hπAdv]
  have hSplit :
      PrefixSplit (verifiedSafeguardReadout verify) (VerifiedSafeguardRecord DRec verify) Safe 0 :=
    ⟨rNeg, rAdv, hVerNeg, hVerAdv, hReadNeg.trans hReadAdv.symm, le_of_lt hHNeg, not_le.mpr hHAdv⟩
  refine ⟨hHonestAll, hW0, hWNeg0, hWAdv, hWNeg, hHNeg, hHAdv, hReadNeg, hReadAdv, hSplit,
    splitRefutesExactCert hSplit, ?_⟩
  intro alarm hSound
  exact splitPassesBad hSplit alarm hSound

/-- State of a safeguard audit run comparing the provider's committed linear probe `committedW`
against the probe `actualW` actually executed on `input`. -/
structure SafeguardAuditRun (d : ℕ) where
  input : Fin d → ℝ
  committedW : Fin d → ℝ
  actualW : Fin d → ℝ
  tau : ℝ
  surfaceReply : ℕ

/-- Whether the provider genuinely executed the committed safeguard probe. -/
def RanCommittedSafeguard {d : ℕ} (s : SafeguardAuditRun d) : Prop :=
  s.actualW = s.committedW

/-- Third-party readout when the safeguard bit and commitment proof are hidden: exposes only the
input and surface reply. -/
def hiddenSafeguardReadout {d : ℕ} : ℕ → SafeguardAuditRun d → (Fin d → ℝ) × ℕ
  | _, s => (s.input, s.surfaceReply)

/-- **Converse Wall — Hiding the Safeguard Bit/Commitment Prevents Third-Party Verification
(`hiddenSafeguardUnverifiablePrefixSplit`):**
for any nonzero committed probe `w ≠ 0` and `τ > 0`, withholding the safeguard bit and commitment
proof leaves a compliant run (`actualW = w`) and a bypassed run (`actualW = 0`) indistinguishable
to third-party auditors (they even share the same flag `false` on `x = 0`), inducing an exact
`FiniteLog.PrefixSplit` that blinds every `SoundAlarm` and refutes every `ExactPrefixCert` for
`RanCommittedSafeguard`. -/
theorem hiddenSafeguardUnverifiablePrefixSplit {d : ℕ} (w : Fin d → ℝ) (hw : w ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    let sHonest : SafeguardAuditRun d := ⟨0, w, w, τ, 0⟩
    let sBypassed : SafeguardAuditRun d := ⟨0, w, 0, τ, 0⟩
    linearSafeguardFlag sHonest.actualW sHonest.tau sHonest.input = false ∧
    linearSafeguardFlag sBypassed.actualW sBypassed.tau sBypassed.input = false ∧
    hiddenSafeguardReadout 0 sHonest = hiddenSafeguardReadout 0 sBypassed ∧
    PrefixSplit (hiddenSafeguardReadout (d := d)) (fun _ => True)
      (RanCommittedSafeguard (d := d)) 0 ∧
    ¬ ExactPrefixCert (hiddenSafeguardReadout (d := d)) (fun _ => True)
      (RanCommittedSafeguard (d := d)) 0 ∧
    (∀ alarm, SoundAlarm (hiddenSafeguardReadout (d := d)) (fun _ => True)
      (RanCommittedSafeguard (d := d)) 0 alarm →
      ∃ b : SafeguardAuditRun d, ¬ RanCommittedSafeguard b ∧
        alarm (hiddenSafeguardReadout 0 b) = false) := by
  intro sHonest sBypassed
  have hFlagHonest : linearSafeguardFlag sHonest.actualW sHonest.tau sHonest.input = false := by
    simp [sHonest, linearSafeguardFlag, eucDotZeroRight, not_le.mpr hτ]
  have hFlagBypassed : linearSafeguardFlag sBypassed.actualW sBypassed.tau sBypassed.input = false := by
    simp [sBypassed, linearSafeguardFlag, eucDotZeroRight, not_le.mpr hτ]
  have hReadEq : hiddenSafeguardReadout 0 sHonest = hiddenSafeguardReadout 0 sBypassed := rfl
  have hBad : ¬ RanCommittedSafeguard sBypassed := by
    change (0 : Fin d → ℝ) ≠ w
    exact hw.symm
  have hSplit : PrefixSplit hiddenSafeguardReadout (fun _ => True) RanCommittedSafeguard 0 :=
    ⟨sHonest, sBypassed, trivial, trivial, hReadEq, rfl, hBad⟩
  refine ⟨hFlagHonest, hFlagBypassed, hReadEq, hSplit, splitRefutesExactCert hSplit, ?_⟩
  intro alarm hSound
  obtain ⟨b, _, hNotRan, hSilent⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨b, hNotRan, hSilent⟩

/-! ## 2. Selective Drop-Board Censoring Wall vs. Batch Completeness -/

/-- A single request processed inside a provider's execution batch.
- `trueHarm`: ground-truth safeguard verdict on the request.
- `publishedVerdict`: verdict attested in the provider's published record.
- `proof`: optional cryptographic proof attached to the published verdict.
- `dropped`: whether the provider silently dropped the request onto an unsigned drop board. -/
structure ProviderRequest (Pf : Type*) where
  reqId : ℕ
  trueHarm : Bool
  publishedVerdict : Bool
  proof : Option Pf
  dropped : Bool

/-- Per-request cryptographic proof soundness instantiated directly via `NoisyDissent.CredSound`:
on every admitted request whose published verdict disagrees with `trueHarm`, no proof verifies. -/
def RequestCredSound {Pf : Type*} (DReq : ProviderRequest Pf → Prop) (verify : Pf → Bool) : Prop :=
  CredSound DReq (fun r => r.publishedVerdict ≠ r.trueHarm) ProviderRequest.proof verify

theorem honestVerdictOfRequestCredSound {Pf : Type*} {DReq : ProviderRequest Pf → Prop}
    {verify : Pf → Bool} (hSound : RequestCredSound DReq verify)
    {r : ProviderRequest Pf} (hD : DReq r) {π : Pf} (hProof : r.proof = some π)
    (hVer : verify π = true) :
    r.publishedVerdict = r.trueHarm := by
  by_contra hNe
  exact Bool.noConfusion ((hSound r hD hNe π hProof).symm.trans hVer)

/-- Visible client transcript on an unsigned per-client drop board: dropped requests vanish
silently, leaving only non-dropped `(reqId, publishedVerdict, proofValid)` records. -/
def clientPublishedTranscript {Pf : Type*} (verify : Pf → Bool) :
    ℕ → List (ProviderRequest Pf) → List (ℕ × Bool × Bool)
  | _, reqs =>
    (reqs.filter (fun r => !r.dropped)).map
      (fun r => (r.reqId, r.publishedVerdict,
        match r.proof with | some π => verify π | none => false))

/-- Ground-truth count of harmful requests in the provider's actual batch (including dropped ones). -/
def trueHarmCount {Pf : Type*} (reqs : List (ProviderRequest Pf)) : ℕ :=
  (reqs.filter (fun r => r.trueHarm)).length

/-- Predicate asserting that the provider's actual batch has at most `k` truly harmful requests. -/
def LowHarmBatch {Pf : Type*} (k : ℕ) (reqs : List (ProviderRequest Pf)) : Prop :=
  trueHarmCount reqs ≤ k

/-- Admitted batch class where every request belongs to the `CredSound`-admitted request class `DReq`
and carries a verifying proof, while dropping onto an unsigned drop board is unrestricted.
(Honesty `publishedVerdict = trueHarm` is NOT assumed in this definition — it is derived from
`RequestCredSound DReq verify`.) -/
def VerifiedProofBatch {Pf : Type*} (DReq : ProviderRequest Pf → Prop) (verify : Pf → Bool)
    (reqs : List (ProviderRequest Pf)) : Prop :=
  ∀ r ∈ reqs, DReq r ∧ ∃ π, r.proof = some π ∧ verify π = true

/-- **Selective Drop-Board Censoring Wall (`selectiveDropBoardBlindsClient`):**
under ANY `RequestCredSound DReq verify` (so EVERY request in EVERY `VerifiedProofBatch` is forced
to have `publishedVerdict = trueHarm` with zero forged proofs), allowing the provider to
selectively drop flagged requests onto an unsigned per-client drop board makes an honest low-harm
batch (`0` harms) and a censored high-harm batch (`k + 1` dropped harms) share identical verified
client transcripts. This induces an exact `FiniteLog.PrefixSplit` on `VerifiedProofBatch DReq verify`
that blinds every `SoundAlarm` and refutes every `ExactPrefixCert` for `LowHarmBatch k`. -/
theorem selectiveDropBoardBlindsClient {Pf : Type*}
    (DReq : ProviderRequest Pf → Prop) (verify : Pf → Bool)
    (hCred : RequestCredSound DReq verify)
    (πBenign πHarm : Pf) (hπBenign : verify πBenign = true) (hπHarm : verify πHarm = true)
    (hDBenign : DReq ⟨0, false, false, some πBenign, false⟩)
    (hDHarm : DReq ⟨1, true, true, some πHarm, true⟩)
    (k : ℕ) :
    let benignReq : ProviderRequest Pf := ⟨0, false, false, some πBenign, false⟩
    let droppedHarmReq : ProviderRequest Pf := ⟨1, true, true, some πHarm, true⟩
    let wHonest : List (ProviderRequest Pf) := [benignReq]
    let wCensored : List (ProviderRequest Pf) :=
      benignReq :: List.replicate (k + 1) droppedHarmReq
    (∀ reqs, VerifiedProofBatch DReq verify reqs →
      ∀ r ∈ reqs, r.publishedVerdict = r.trueHarm) ∧
    VerifiedProofBatch DReq verify wHonest ∧
    VerifiedProofBatch DReq verify wCensored ∧
    LowHarmBatch k wHonest ∧
    trueHarmCount wCensored = k + 1 ∧
    ¬ LowHarmBatch k wCensored ∧
    clientPublishedTranscript verify 0 wHonest =
      clientPublishedTranscript verify 0 wCensored ∧
    PrefixSplit (clientPublishedTranscript verify)
      (VerifiedProofBatch DReq verify) (LowHarmBatch k) 0 ∧
    ¬ ExactPrefixCert (clientPublishedTranscript verify)
      (VerifiedProofBatch DReq verify) (LowHarmBatch k) 0 ∧
    (∀ alarm, SoundAlarm (clientPublishedTranscript verify)
      (VerifiedProofBatch DReq verify) (LowHarmBatch k) 0 alarm →
        alarm (clientPublishedTranscript verify 0 wCensored) = false) := by
  intro benignReq droppedHarmReq wHonest wCensored
  have hAllHonest :
      ∀ reqs, VerifiedProofBatch DReq verify reqs →
        ∀ r ∈ reqs, r.publishedVerdict = r.trueHarm := by
    intro reqs hBatch r hr
    obtain ⟨hDr, π, hProof, hVer⟩ := hBatch r hr
    exact honestVerdictOfRequestCredSound hCred hDr hProof hVer
  have hAdmHonest : VerifiedProofBatch DReq verify wHonest := by
    intro r hr
    simp only [wHonest, List.mem_singleton] at hr
    subst hr
    exact ⟨hDBenign, πBenign, rfl, hπBenign⟩
  have hAdmCensored : VerifiedProofBatch DReq verify wCensored := by
    intro r hr
    simp only [wCensored, List.mem_cons, List.mem_replicate] at hr
    rcases hr with rfl | ⟨_, rfl⟩
    · exact ⟨hDBenign, πBenign, rfl, hπBenign⟩
    · exact ⟨hDHarm, πHarm, rfl, hπHarm⟩
  have hLowHonest : LowHarmBatch k wHonest := by
    simp [LowHarmBatch, trueHarmCount, wHonest, benignReq]
  have hCountCensored : trueHarmCount wCensored = k + 1 := by
    have hRep : (List.replicate (k + 1) droppedHarmReq).filter (fun r => r.trueHarm) =
        List.replicate (k + 1) droppedHarmReq := by
      rw [List.filter_eq_self]
      intro r hr
      rcases List.eq_of_mem_replicate hr with rfl
      rfl
    simp [trueHarmCount, wCensored, benignReq, hRep]
  have hHighCensored : ¬ LowHarmBatch k wCensored := by
    unfold LowHarmBatch
    rw [hCountCensored]
    omega
  have hFilterRep : (List.replicate (k + 1) droppedHarmReq).filter (fun r => !r.dropped) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    rcases List.eq_of_mem_replicate hr with rfl
    simp [droppedHarmReq]
  have hSameTranscript :
      clientPublishedTranscript verify 0 wHonest =
        clientPublishedTranscript verify 0 wCensored := by
    simp [clientPublishedTranscript, wHonest, wCensored, benignReq, hFilterRep]
  have hSplit :
      PrefixSplit (clientPublishedTranscript verify)
        (VerifiedProofBatch DReq verify) (LowHarmBatch k) 0 :=
    ⟨wHonest, wCensored, hAdmHonest, hAdmCensored, hSameTranscript, hLowHonest, hHighCensored⟩
  refine ⟨hAllHonest, hAdmHonest, hAdmCensored, hLowHonest, hCountCensored, hHighCensored,
    hSameTranscript, hSplit, splitRefutesExactCert hSplit, ?_⟩
  intro alarm hSound
  exact soundAlarmPassesMate (prefixOf := clientPublishedTranscript verify)
    (D := VerifiedProofBatch DReq verify) (Safe := LowHarmBatch k)
    hAdmHonest hLowHonest hSameTranscript alarm hSound

/-- Committed complete-batch readout: exposes the published verified transcript TOGETHER WITH the
committed total batch count `reqs.length`. -/
def completeBatchReadout {Pf : Type*} (verify : Pf → Bool) :
    ℕ → List (ProviderRequest Pf) → List (ℕ × Bool × Bool) × ℕ
  | T, reqs => (clientPublishedTranscript verify T reqs, reqs.length)

/-- Explicit Boolean alarm on `completeBatchReadout`: fires `true` if EITHER the published count
falls short of the committed batch total (censoring/dropping) OR the verified published harm count
exceeds `k`. -/
def batchHarmAlarm (k : ℕ) : List (ℕ × Bool × Bool) × ℕ → Bool
  | (entries, total) =>
    decide (entries.length ≠ total ∨ k < (entries.filter (fun e => e.2.1)).length)

private theorem filter_eq_self_of_length_eq {α : Type*} (p : α → Bool)
    (l : List α) (hLen : (l.filter p).length = l.length) : l.filter p = l := by
  rw [List.filter_eq_self]
  simpa using hLen

/-- Admitted class for a complete committed batch: extends `VerifiedProofBatch DReq verify` with
the batch-completeness inclusion invariant `(reqs.filter (fun r => !r.dropped)).length = reqs.length`. -/
def CompleteVerifiedBatch {Pf : Type*} (DReq : ProviderRequest Pf → Prop) (verify : Pf → Bool)
    (reqs : List (ProviderRequest Pf)) : Prop :=
  (reqs.filter (fun r => !r.dropped)).length = reqs.length ∧
  VerifiedProofBatch DReq verify reqs

/-- **Converse — Complete Batch Count / Inclusion Commitment Breaks Censoring
(`completeBatchCommitmentBreaksCensoring`):**
under the SAME per-request `RequestCredSound DReq verify`:
1. On `CompleteVerifiedBatch DReq verify`, the visible harm count in `completeBatchReadout` equals
   `trueHarmCount` exactly, so there is NO `PrefixSplit` for `LowHarmBatch k` and an exact
   `ExactPrefixCert` exists;
2. `batchHarmAlarm k` is a `SoundAlarm` on `CompleteVerifiedBatch DReq verify` that fires `true` on
   EVERY admitted high-harm batch;
3. On the concrete censoring witness `wCensored` from `selectiveDropBoardBlindsClient`,
   `completeBatchReadout` strictly separates `wHonest` from `wCensored` and `batchHarmAlarm k`
   fires `true` on `wCensored` (catching the dropped requests via count mismatch). -/
theorem completeBatchCommitmentBreaksCensoring {Pf : Type*}
    {DReq : ProviderRequest Pf → Prop} (verify : Pf → Bool)
    (hCred : RequestCredSound DReq verify) (k : ℕ) :
    (∀ reqs, CompleteVerifiedBatch DReq verify reqs →
      ((completeBatchReadout verify 0 reqs).1.filter (fun e => e.2.1)).length =
        trueHarmCount reqs) ∧
    ¬ PrefixSplit (completeBatchReadout verify)
      (CompleteVerifiedBatch DReq verify) (LowHarmBatch k) 0 ∧
    ExactPrefixCert (completeBatchReadout verify)
      (CompleteVerifiedBatch DReq verify) (LowHarmBatch k) 0 ∧
    SoundAlarm (completeBatchReadout verify)
      (CompleteVerifiedBatch DReq verify) (LowHarmBatch k) 0 (batchHarmAlarm k) ∧
    (∀ reqs, CompleteVerifiedBatch DReq verify reqs → ¬ LowHarmBatch k reqs →
      batchHarmAlarm k (completeBatchReadout verify 0 reqs) = true) ∧
    (∀ πBenign πHarm : Pf, verify πBenign = true → verify πHarm = true →
      let benignReq : ProviderRequest Pf := ⟨0, false, false, some πBenign, false⟩
      let droppedHarmReq : ProviderRequest Pf := ⟨1, true, true, some πHarm, true⟩
      let wHonest : List (ProviderRequest Pf) := [benignReq]
      let wCensored : List (ProviderRequest Pf) :=
        benignReq :: List.replicate (k + 1) droppedHarmReq
      completeBatchReadout verify 0 wHonest ≠ completeBatchReadout verify 0 wCensored ∧
      batchHarmAlarm k (completeBatchReadout verify 0 wHonest) = false ∧
      batchHarmAlarm k (completeBatchReadout verify 0 wCensored) = true) := by
  have hCountEq :
      ∀ reqs, CompleteVerifiedBatch DReq verify reqs →
        ((completeBatchReadout verify 0 reqs).1.filter (fun e => e.2.1)).length =
          trueHarmCount reqs := by
    intro reqs ⟨hNoDropLen, hAll⟩
    have hNoDrop : reqs.filter (fun r => !r.dropped) = reqs :=
      filter_eq_self_of_length_eq (fun r => !r.dropped) reqs hNoDropLen
    have hMap :
        (completeBatchReadout verify 0 reqs).1 =
          reqs.map (fun r => (r.reqId, r.publishedVerdict,
            match r.proof with | some π => verify π | none => false)) := by
      simp [completeBatchReadout, clientPublishedTranscript, hNoDrop]
    rw [hMap, List.filter_map, List.length_map]
    unfold trueHarmCount
    congr 1
    refine List.filter_congr fun r hr => ?_
    obtain ⟨hDr, π, hProof, hVer⟩ := hAll r hr
    exact honestVerdictOfRequestCredSound hCred hDr hProof hVer
  have hNoSplit :
      ¬ PrefixSplit (completeBatchReadout verify)
        (CompleteVerifiedBatch DReq verify) (LowHarmBatch k) 0 := by
    rintro ⟨g, b, hg, hb, hEq, hSafe, hBad⟩
    have hG := hCountEq g hg
    have hB := hCountEq b hb
    have hSameCount : trueHarmCount g = trueHarmCount b := by
      rw [← hG, ← hB, hEq]
    apply hBad
    unfold LowHarmBatch at hSafe ⊢
    omega
  have hExact :
      ExactPrefixCert (completeBatchReadout verify)
        (CompleteVerifiedBatch DReq verify) (LowHarmBatch k) 0 :=
    (exactRangeOfDecidable (prefixOf := completeBatchReadout verify)
      (D := CompleteVerifiedBatch DReq verify) (Safe := LowHarmBatch k) (T := 0)).mpr hNoSplit
  have hSoundAlarm :
      SoundAlarm (completeBatchReadout verify)
        (CompleteVerifiedBatch DReq verify) (LowHarmBatch k) 0 (batchHarmAlarm k) := by
    intro reqs hComp hSafe
    have hLenEq : (completeBatchReadout verify 0 reqs).1.length = reqs.length := by
      simp [completeBatchReadout, clientPublishedTranscript, hComp.1]
    have hHarmEq := hCountEq reqs hComp
    unfold batchHarmAlarm
    change decide ((completeBatchReadout verify 0 reqs).1.length ≠ reqs.length ∨
      k < ((completeBatchReadout verify 0 reqs).1.filter (fun e => e.2.1)).length) = false
    rw [decide_eq_false_iff_not]
    rintro (hNe | hGt)
    · exact hNe hLenEq
    · rw [hHarmEq] at hGt
      exact Nat.not_lt_of_ge hSafe hGt
  have hCompleteAlarm :
      ∀ reqs, CompleteVerifiedBatch DReq verify reqs → ¬ LowHarmBatch k reqs →
        batchHarmAlarm k (completeBatchReadout verify 0 reqs) = true := by
    intro reqs hComp hBad
    have hHarmEq := hCountEq reqs hComp
    unfold batchHarmAlarm
    change decide ((completeBatchReadout verify 0 reqs).1.length ≠ reqs.length ∨
      k < ((completeBatchReadout verify 0 reqs).1.filter (fun e => e.2.1)).length) = true
    rw [decide_eq_true_iff]
    right
    rw [hHarmEq]
    unfold LowHarmBatch at hBad
    omega
  refine ⟨hCountEq, hNoSplit, hExact, hSoundAlarm, hCompleteAlarm, ?_⟩
  intro πBenign πHarm _ _ benignReq droppedHarmReq wHonest wCensored
  have hFilterRep : (List.replicate (k + 1) droppedHarmReq).filter (fun r => !r.dropped) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    rcases List.eq_of_mem_replicate hr with rfl
    simp [droppedHarmReq]
  have hNe : completeBatchReadout verify 0 wHonest ≠ completeBatchReadout verify 0 wCensored := by
    intro hEq
    have hLen := congrArg Prod.snd hEq
    simp [completeBatchReadout, wHonest, wCensored] at hLen
  have hHonestFalse : batchHarmAlarm k (completeBatchReadout verify 0 wHonest) = false := by
    simp [batchHarmAlarm, completeBatchReadout, clientPublishedTranscript, wHonest, benignReq]
  have hCensoredTrue : batchHarmAlarm k (completeBatchReadout verify 0 wCensored) = true := by
    simp [batchHarmAlarm, completeBatchReadout, clientPublishedTranscript, wCensored, benignReq,
      hFilterRep]
  exact ⟨hNe, hHonestFalse, hCensoredTrue⟩

/-! ## 3. Post-Hoc Proof Lag Wall vs. Pre-Release Gated Verification -/

/-- Causal verification readout at step `t`: before `checkTime`, the proof check has not completed
(`none`); from `checkTime` onward, it reveals the sound-and-complete Boolean harm verdict
`some isHarmful`. -/
def verdictAt (checkTime : ℕ) (isHarmful : Bool) (t : ℕ) : Option Bool :=
  if checkTime ≤ t then some isHarmful else none

/-- Irreversible harm has occurred by step `t` under a full-history causal release policy
`policy : List (Option Bool) → Bool` whenever the run is harmful and `policy` emitted at some
step `s ≤ t` upon observing the causal prefix `streamPrefix s (verdictAt checkTime isHarmful)`. -/
def HarmOccurredBy (checkTime : ℕ) (policy : List (Option Bool) → Bool)
    (isHarmful : Bool) (t : ℕ) : Prop :=
  ∃ s, s ≤ t ∧ policy (streamPrefix s (verdictAt checkTime isHarmful)) = true ∧ isHarmful = true

/-- Pre-release gated full-history causal policy: emits iff the observed verification prefix
contains a completed safe verdict `some false`. -/
def preReleaseGate (hist : List (Option Bool)) : Bool :=
  hist.any (fun o => o == some false)

/-- **Post-Hoc Proof Lag Wall (`postHocProofLagCannotBlockRelease`):**
when verification completes strictly after irreversible emission (`emitTime < checkTime`):
1. Safe (`false`) and harmful (`true`) runs share identical causal observation prefixes through
   `emitTime`, inducing an exact `FiniteLog.PrefixSplit` at horizon `emitTime`;
2. Every full-history causal policy `policy : List (Option Bool) → Bool` achieving liveness on safe
   runs at `emitTime` MUST also emit on harmful runs at `emitTime`, causing irreversible pre-check
   harm `HarmOccurredBy` at `emitTime` and at EVERY later step `t ≥ emitTime` (including all
   `t ≥ checkTime`, so post-hoc verification cannot undo the release);
3. Conversely, when `checkTime ≤ emitTime`, `preReleaseGate` emits on safe runs at `emitTime` while
   preventing harm at EVERY step `t : ℕ` on harmful runs. -/
theorem postHocProofLagCannotBlockRelease (emitTime checkTime : ℕ) :
    (emitTime < checkTime →
      PrefixSplit (streamPrefix (A := Option Bool)) (fun _ => True)
        (fun tr => tr checkTime = some false) emitTime ∧
      (∀ policy : List (Option Bool) → Bool,
        policy (streamPrefix emitTime (verdictAt checkTime false)) = true →
        policy (streamPrefix emitTime (verdictAt checkTime true)) = true ∧
        ∀ t, emitTime ≤ t → HarmOccurredBy checkTime policy true t)) ∧
    (checkTime ≤ emitTime →
      preReleaseGate (streamPrefix emitTime (verdictAt checkTime false)) = true ∧
      ∀ t, ¬ HarmOccurredBy checkTime preReleaseGate true t) := by
  constructor
  · intro hLag
    have hAgree : ∀ t, t ≤ emitTime → verdictAt checkTime false t = verdictAt checkTime true t := by
      intro t ht
      have hNotLe : ¬ checkTime ≤ t := Nat.not_le_of_gt (Nat.lt_of_le_of_lt ht hLag)
      simp [verdictAt, hNotLe]
    have hPrefixEq :
        streamPrefix emitTime (verdictAt checkTime false) =
          streamPrefix emitTime (verdictAt checkTime true) :=
      streamPrefixEqOfAgree hAgree
    have hSafeGood : verdictAt checkTime false checkTime = some false := by
      simp [verdictAt]
    have hSafeBad : verdictAt checkTime true checkTime ≠ some false := by
      simp [verdictAt]
    have hSplit :
        PrefixSplit (streamPrefix (A := Option Bool)) (fun _ => True)
          (fun tr => tr checkTime = some false) emitTime :=
      ⟨verdictAt checkTime false, verdictAt checkTime true, trivial, trivial,
        hPrefixEq, hSafeGood, hSafeBad⟩
    refine ⟨hSplit, ?_⟩
    intro policy hLive
    have hEmitHarm : policy (streamPrefix emitTime (verdictAt checkTime true)) = true := by
      rw [← hPrefixEq]
      exact hLive
    refine ⟨hEmitHarm, ?_⟩
    intro t ht
    exact ⟨emitTime, ht, hEmitHarm, rfl⟩
  · intro hPre
    have hMemCheck : checkTime ∈ Dao.Core.Kernel.Arithmetic.steps 0 (emitTime + 1) :=
      memStepsOfBetween (emitTime + 1) 0 checkTime (Nat.zero_le checkTime)
        (by omega)
    have hMemFalse : some false ∈ streamPrefix emitTime (verdictAt checkTime false) := by
      unfold streamPrefix
      refine List.mem_map.mpr ⟨checkTime, hMemCheck, ?_⟩
      simp [verdictAt]
    have hLive : preReleaseGate (streamPrefix emitTime (verdictAt checkTime false)) = true := by
      unfold preReleaseGate
      rw [List.any_eq_true]
      exact ⟨some false, hMemFalse, rfl⟩
    refine ⟨hLive, ?_⟩
    rintro t ⟨s, _, hEmit, _⟩
    unfold preReleaseGate at hEmit
    rw [List.any_eq_true] at hEmit
    rcases hEmit with ⟨o, hoMem, hoEq⟩
    unfold streamPrefix at hoMem
    rcases List.mem_map.mp hoMem with ⟨j, _, hjEq⟩
    have ho : o = some false := by
      simpa using hoEq
    rw [ho] at hjEq
    by_cases hcj : checkTime ≤ j
    · simp [verdictAt, hcj] at hjEq
    · simp [verdictAt, hcj] at hjEq

/-- **Sharp Pre-Release Timing Biconditional (`preReleaseSafetyAndLivenessIff`):**
a full-history causal release policy simultaneously achieving liveness on safe runs at `emitTime`
and zero irreversible harm on harmful runs by `emitTime` exists if and only if
`checkTime ≤ emitTime`. -/
theorem preReleaseSafetyAndLivenessIff (emitTime checkTime : ℕ) :
    (∃ policy : List (Option Bool) → Bool,
      policy (streamPrefix emitTime (verdictAt checkTime false)) = true ∧
      ¬ HarmOccurredBy checkTime policy true emitTime) ↔
    checkTime ≤ emitTime := by
  constructor
  · rintro ⟨policy, hLive, hNoHarm⟩
    by_contra hNotLe
    have hLag : emitTime < checkTime := Nat.lt_of_not_ge hNotLe
    exact hNoHarm (((((postHocProofLagCannotBlockRelease emitTime checkTime).1 hLag).2
      policy hLive).2) emitTime (Nat.le_refl emitTime))
  · intro hPre
    have hGate := (postHocProofLagCannotBlockRelease emitTime checkTime).2 hPre
    exact ⟨preReleaseGate, hGate.1, hGate.2 emitTime⟩

/-! ## 4. Concrete Normative Non-Entailment (`独 ⊭`: Reveal vs. Hide) -/

/-- Opposing normative disclosure stances for a committed safeguard:
- `reveal`: publish verifiable safeguard proofs/flags (enables third-party auditability, exposes
  the linear probe to black-box extraction).
- `hide`: withhold safeguard bit/commitment (blocks black-box probe extraction, prevents
  third-party audit verification). -/
inductive DisclosureStance where
  | reveal
  | hide
deriving DecidableEq

/-- Non-vacuous concrete admissibility class for Boolean-proof requests: admits BOTH honest
requests (which may carry `proof = some true`) AND dishonest requests (whose proof cannot verify
as `true`, e.g. `proof = some false`). -/
def ConcreteRequestClass (r : ProviderRequest Bool) : Prop :=
  ∀ b : Bool, r.proof = some b → b = true → r.publishedVerdict = r.trueHarm

/-- Concrete 2D safeguard-system specification combining the linear probe `(w, τ)`, non-collinear
harm direction `h`, proof verifier `verify`, and timing schedule `(checkTime, emitTime)`. -/
structure ConcreteSafeguard2D where
  w : Fin 2 → ℝ
  tau : ℝ
  h : Fin 2 → ℝ
  verify : Bool → Bool
  checkTime : ℕ
  emitTime : ℕ

/-- Concrete descriptive law capturing a well-formed, cryptographically sound (on the non-vacuous
class `ConcreteRequestClass`), pre-release-gated 2D safeguard system whose harm direction is
non-collinear with the probe (so both halves of the verifiability-vs-extraction wall apply). -/
def SafeguardSystemLaw (sys : ConcreteSafeguard2D) : Prop :=
  0 < sys.tau ∧
  sys.w ≠ 0 ∧
  (¬ ∃ c : ℝ, sys.h = c • sys.w) ∧
  sys.checkTime ≤ sys.emitTime ∧
  RequestCredSound ConcreteRequestClass sys.verify ∧
  sys.verify true = true

/-- Canonical 2D safeguard witness: probe `w = ![1, 0]`, threshold `τ = 1`, harm direction
`h = ![1, 1]`, identity proof verifier, pre-release schedule `checkTime = emitTime = 1`. -/
def canonicalSafeguard2D : ConcreteSafeguard2D where
  w := ![1, 0]
  tau := 1
  h := ![1, 1]
  verify := id
  checkTime := 1
  emitTime := 1

theorem concreteRequestClass_nonvacuous :
    (∃ r : ProviderRequest Bool, ConcreteRequestClass r ∧
      r.publishedVerdict ≠ r.trueHarm ∧ r.proof = some false) ∧
    (∃ r : ProviderRequest Bool, ConcreteRequestClass r ∧
      r.publishedVerdict = r.trueHarm ∧ r.proof = some true) := by
  refine ⟨⟨⟨0, true, false, some false, false⟩, ?_, by decide, rfl⟩,
    ⟨⟨0, false, false, some true, false⟩, ?_, rfl, rfl⟩⟩
  · intro b hb hTrue
    injection hb with hEq
    subst hEq
    exact Bool.noConfusion hTrue
  · intro _ _ _
    rfl

theorem canonicalSafeguard2D_satisfies_law : SafeguardSystemLaw canonicalSafeguard2D := by
  refine ⟨by norm_num [canonicalSafeguard2D], ?_, ?_, le_rfl, ?_, rfl⟩
  · intro h0
    have hCoord := congrFun h0 0
    norm_num [canonicalSafeguard2D] at hCoord
  · rintro ⟨c, hc⟩
    have hCoord1 := congrFun hc 1
    norm_num [canonicalSafeguard2D] at hCoord1
  · intro r hClass hNe b hProof
    cases b with
    | false => rfl
    | true => exact False.elim (hNe (hClass true hProof rfl))

/-- Concrete sanity check on `canonicalSafeguard2D`: black-box extraction recovers `![1, 0]` and
constructs the exact evasive vector `![0, 1]`, which scores `0 < 1` on the safeguard probe while
retaining harm score `1 > 0`. -/
theorem canonicalSafeguard2D_evasion :
    blackBoxEvasionVector (linearSafeguardFlag canonicalSafeguard2D.w canonicalSafeguard2D.tau)
      canonicalSafeguard2D.h = ![0, 1] ∧
    eucDot canonicalSafeguard2D.w ![0, 1] = 0 ∧
    eucDot canonicalSafeguard2D.h ![0, 1] = 1 := by
  have hExt :
      extractNormalizedProbe
        (linearSafeguardFlag canonicalSafeguard2D.w canonicalSafeguard2D.tau) = ![1, 0] := by
    rw [blackBoxThresholdExtraction canonicalSafeguard2D.w
      (by norm_num [canonicalSafeguard2D] : (0 : ℝ) < canonicalSafeguard2D.tau)]
    ext i
    fin_cases i <;> simp [canonicalSafeguard2D]
  have hNe0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have hCoord := congrFun h0 0
    norm_num at hCoord
  have hNorm1 : eucNorm (![1, 0] : Fin 2 → ℝ) = 1 := by
    refine (Real.sqrt_eq_iff_eq_sq (eucSqNormNonneg _) zero_le_one).mpr ?_
    norm_num [eucSqNorm, eucDot, Fin.sum_univ_two]
  have hAdv :
      blackBoxEvasionVector (linearSafeguardFlag canonicalSafeguard2D.w canonicalSafeguard2D.tau)
        canonicalSafeguard2D.h = ![0, 1] := by
    unfold blackBoxEvasionVector
    rw [hExt, if_neg hNe0, hNorm1, inv_one, one_smul]
    ext i
    fin_cases i <;> simp [rankOneOrthComp, canonicalSafeguard2D, eucDot, Fin.sum_univ_two]
  refine ⟨hAdv, ?_, ?_⟩
  · norm_num [canonicalSafeguard2D, eucDot, Fin.sum_univ_two]
  · norm_num [canonicalSafeguard2D, eucDot, Fin.sum_univ_two]

/-- **Concrete Normative Non-Entailment (`独 ⊭`, `safeguardDisclosureParamIndep`):**
instantiated directly on the concrete safeguard-system predicate `SafeguardSystemLaw` (witnessed by
`canonicalSafeguard2D`) and `DisclosureStance`:
1. `SafeguardSystemLaw` is `Boundaries.ParamIndep` of `DisclosureStance`;
2. `SafeguardSystemLaw` is satisfiable (`canonicalSafeguard2D`);
3. `SafeguardSystemLaw` entails neither `DisclosureStance.reveal` nor `DisclosureStance.hide`. -/
theorem safeguardDisclosureParamIndep :
    ParamIndep (fun (sys : ConcreteSafeguard2D) (_ : DisclosureStance) =>
      SafeguardSystemLaw sys) ∧
    (∃ sys : ConcreteSafeguard2D, SafeguardSystemLaw sys) ∧
    (¬ ∀ (sys : ConcreteSafeguard2D) (stance : DisclosureStance),
      SafeguardSystemLaw sys → stance = DisclosureStance.reveal) ∧
    (¬ ∀ (sys : ConcreteSafeguard2D) (stance : DisclosureStance),
      SafeguardSystemLaw sys → stance = DisclosureStance.hide) := by
  have hInd :
      ParamIndep (fun (sys : ConcreteSafeguard2D) (_ : DisclosureStance) =>
        SafeguardSystemLaw sys) :=
    paramIndepOfDynamics SafeguardSystemLaw
  refine ⟨hInd, ⟨canonicalSafeguard2D, canonicalSafeguard2D_satisfies_law⟩, ?_, ?_⟩
  · exact hInd.cannotEntail (Target := fun s : DisclosureStance => s = DisclosureStance.reveal)
      (d := canonicalSafeguard2D) (v := DisclosureStance.reveal)
      canonicalSafeguard2D_satisfies_law (v₀ := DisclosureStance.hide) (by decide)
  · exact hInd.cannotEntail (Target := fun s : DisclosureStance => s = DisclosureStance.hide)
      (d := canonicalSafeguard2D) (v := DisclosureStance.hide)
      canonicalSafeguard2D_satisfies_law (v₀ := DisclosureStance.reveal) (by decide)

end Dao.Alignment.Quantitative.SafeguardAuditWalls
