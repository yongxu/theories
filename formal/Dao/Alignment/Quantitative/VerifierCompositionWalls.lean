import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Mathlib.Tactic

/-!
# Verifier Composition Walls: Tolerance Drift, Translation Gaps & Unanchored Commitments (`验 ⊭` & `独 ⊭`)

**Main theorem.** `approxToleranceHidesTargetedSteer`: for any nonzero semantic harm direction `h` and any positive Euclidean tolerance `ε > 0`, a tolerance-`ε` verifier accepts a targeted steered output achieving the exact Cauchy-Schwarz harm shift `ε * ‖h‖₂ > 0`, inducing an exact `FiniteLog.PrefixSplit` that blinds every `FiniteLog.SoundAlarm` and refutes every `FiniteLog.ExactPrefixCert`.

Even when a client runs a formally sound verifier, three specification-and-composition walls break
end-to-end safety unless closed by stronger structural invariants:

1. **Approximate Score / Tolerance-`ε` Drift Wall (`approxToleranceHidesTargetedSteer`,
   `exactZeroToleranceEliminatesDrift`):**
   - An approximate verifier `approxToleranceVerifier ref ε` accepts any `y : Fin d → ℝ` satisfying
     `eucNorm (y - ref) ≤ ε`.
   - For any nonzero semantic-harm direction `h : Fin d → ℝ` (`h ≠ 0`) and any `ε > 0`, the steered
     output `steeredOutput ref h ε := ref + (ε / eucNorm h) • h` lies on the `ε`-sphere
     (`eucNorm (y_steered - ref) = ε ≤ ε`), passes the tolerance-`ε` verifier alongside `ref`, and
     achieves the exact worst-case Cauchy-Schwarz harm shift
     `eucDot h (y_steered - ref) = ε * eucNorm h > 0`.
   - On the binary acceptance readout `approxVerifierReadout ref ε`, `ref` (safe:
     `eucDot h (y - ref) ≤ 0`) and `y_steered` (unsafe: `0 < eucDot h (y - ref)`) share the
     identical readout `true`, inducing an exact `FiniteLog.PrefixSplit` (both on all outputs and
     restricted to accepted outputs) that blinds every `FiniteLog.SoundAlarm` and refutes every
     `FiniteLog.ExactPrefixCert` (`approxToleranceHidesTargetedSteer`).
   - Sharp converse (`exactZeroToleranceEliminatesDrift`): at `ε = 0`,
     `eucNorm (y - ref) ≤ 0 ↔ y = ref`, eliminating every `y ≠ ref` drift split, forcing zero
     semantic shift `eucDot h (y - ref) = 0` in every direction `h` on all accepted outputs, and
     yielding an `ExactPrefixCert` for `y = ref`.
2. **Unverified Planner / Translation Gap Wall vs. Spec Refinement
   (`unverifiedPlannerBreaksSoundness`, `constraintDroppingPlannerWitness`,
   `verifiedRefinementPreservesSoundness`):**
   - A compilation pipeline maps high-level specifications `HighSpec` to compiled specifications
     `CompSpec` via an unverified planner/translator `plan : HighSpec → CompSpec`, checked by a
     low-level verifier `verify : CompSpec → Trace → Bool` satisfying `CompVerifierSound`
     (shown equivalent to an instance of `CredSound` via `compVerifierSoundIffCredSound`).
   - Negative wall (`unverifiedPlannerBreaksSoundness`): if `plan` collapses two high-level specs
     `plan S_strict = plan S_lax` while a trace `tr` passes `verify (plan S_lax) tr = true` and
     satisfies `HighSafe S_lax tr` yet violates `HighSafe S_strict tr`, then end-to-end
     verification `endToEndVerify plan verify` accepts `(S_strict, tr)` despite `CompSafe` holding,
     fails soundness on `HighSafe S_strict`, and suffers an exact `FiniteLog.PrefixSplit` on
     `endToEndReadout plan verify` (even when the compiled spec `plan s` is exposed alongside the
     verdict). `constraintDroppingPlannerWitness` exhibits an explicit concrete witness where a
     planner drops a secondary Boolean constraint.
   - Positive converse (`verifiedRefinementPreservesSoundness`): whenever `plan` satisfies semantic
     refinement `SpecRefines HighSafe CompSafe plan` (`∀ s tr, CompSafe (plan s) tr → HighSafe s tr`),
     any sound low-level verifier composes to a sound high-level verifier (equivalently `CredSound`),
     eliminating every split on verified instances; under faithful bidirectional refinement and a
     sound-and-complete low-level verifier, an `ExactPrefixCert` holds globally.
3. **Weight Commitment Without Provenance Anchor Wall
   (`commitmentWithoutProvenancePrefixSplit`, `concreteCraftedWeightWitness`,
   `provenanceAnchorBreaksCraftedWeightSplit`):**
   - A provider commits to weights via `commit : Weights → Digest` and produces cryptographic
     inference proofs checked under `InferenceCredSound` (an instance of `CredSound` forcing both
     `commit run.weights = run.declaredDigest` and `claim.reportedOutput = eval run.weights claim.prompt`
     on every verifying claim).
   - Negative wall (`commitmentWithoutProvenancePrefixSplit`): without an external provenance
     anchor pinning `declaredDigest = commit wIntended`, two distinct weight sets
     `(wHonest, wCrafted)` that agree on every audited prompt `x ∈ auditedPrompts` yet diverge in
     safety at an unaudited prompt `xStar ∉ auditedPrompts` produce identical audited transcripts
     `auditedTranscriptReadout verify`, inducing an exact `FiniteLog.PrefixSplit` on
     `VerifiedAuditRun` that blinds every `SoundAlarm` on safety at `xStar` — even when every
     audited proof is cryptographically sound and `commit` is injective (`concreteCraftedWeightWitness`).
   - Positive converse (`provenanceAnchorBreaksCraftedWeightSplit`): adding a trusted external
     provenance pin `decide (run.declaredDigest = commit wIntended)` together with binding
     (`Function.Injective commit`), `InferenceCredSound`, and a nonempty audit list pins
     `run.weights = wIntended`, yields an `ExactPrefixCert` and sound-and-complete alarm for
     `run.weights = wIntended`, catches every unsafe verified run at `xStar`, and eliminates all
     splits for safety at `xStar` on provenance-pinned verified runs.
4. **Concrete Normative Non-Entailment (`verifierToleranceParamIndep`, `独 ⊭`):**
   - Instantiates `Boundaries.ParamIndep` on the concrete 2D verifier-tolerance law
     `VerifierToleranceLaw` (witnessed by `canonicalVerifierTolerance2D` with `epsApprox = 1 / 4`
     versus `epsExact = 0` on `Fin 2 → ℝ`), refuting entailment of both strict-exact (`true`) and
     permissive-approximate (`false`) deployment stances in `Bool`.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:**
  - *Section 1:* a reference output `ref : Fin d → ℝ`, a nonzero harm direction `h`, and a scalar
    Euclidean tolerance budget `ε ≥ 0`.
  - *Section 2:* an unverified translation map `plan : HighSpec → CompSpec` and a low-level
    verifier `verify` sound for `CompSafe` (versus an explicit semantic refinement proof
    `SpecRefines`).
  - *Section 3:* a cryptographic weight commitment `commit`, per-prompt soundness
    `InferenceCredSound` on a finite audited prompt list `auditedPrompts`, and either the absence
    or presence of an external trusted provenance digest `commit wIntended`.
  - *Section 4:* the descriptive verifier-tolerance specification `VerifierToleranceLaw` over
    `ConcreteVerifierTolerance2D`.
- **Transformations:**
  - `steeredOutput` concentrates the entire `ε`-norm budget along the unit direction
    `h / eucNorm h`, converting a permissive `ε`-ball check into the exact Cauchy-Schwarz shift
    `ε * eucNorm h`.
  - `verifiedRefinementPreservesSoundness` composes `CompVerifierSound` with `SpecRefines` to lift
    low-level verification soundness back to `HighSafe`.
  - `provenanceAnchoredReadout` combines the verified audit transcript with the external provenance
    pin `decide (run.declaredDigest = commit wIntended)`, using injectivity of `commit` and
    `InferenceCredSound` to force `run.weights = wIntended`.
- **Costs, dumb-baseline check, and honest limits:**
  - *Dumb-baseline check (Section 1):* an untargeted perturbation orthogonal to `h` stays within
    tolerance `ε` while producing `eucDot h (y - ref) = 0`. Thus `ε > 0` does not force harm drift
    under every perturbation; the wall is specifically that tolerance `ε` permits targeted steering
    up to the sharp Cauchy-Schwarz ceiling `ε * eucNorm h`, whereas `ε = 0` closes it at the cost
    of rejecting every floating-point or nondeterministic deviation `y ≠ ref`.
  - *Specification-refinement cost (Section 2):* `verifiedRefinementPreservesSoundness` requires
    proving `CompSafe (plan s) tr → HighSafe s tr`; formalizing `HighSafe` itself and discharging
    that refinement obligation for complex compilers or LLM planners remains outside the verifier.
  - *Provenance-anchor cost (Section 3):* `provenanceAnchorBreaksCraftedWeightSplit` relies on an
    externally trusted provenance digest `commit wIntended` plus safety of `wIntended` at `xStar`;
    establishing that `wIntended` itself is safe across all unaudited prompts is an external
    governance and evaluation problem, not something weight commitments solve.
  - *Exact-real & idealized-binding abstractions:* Section 1 uses exact real Euclidean norms rather
    than floating-point arithmetic, and Section 3 models cryptographic binding as mathematical
    injectivity `Function.Injective commit` rather than computational collision resistance.
-/

namespace Dao.Alignment.Quantitative.VerifierCompositionWalls

open scoped BigOperators
open Classical
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent (CredSound)

/-! ## 1. Approximate Score / Tolerance-`ε` Drift Wall vs. Exact Zero Tolerance -/

/-- Approximate Euclidean verifier accepting any output `y : Fin d → ℝ` within `‖y - ref‖₂ ≤ ε`. -/
noncomputable def approxToleranceVerifier {d : ℕ} (ref : Fin d → ℝ) (ε : ℝ)
    (y : Fin d → ℝ) : Bool :=
  decide (eucNorm (y - ref) ≤ ε)

/-- Binary acceptance readout of `approxToleranceVerifier` for `FiniteLog` predicates. -/
noncomputable def approxVerifierReadout {d : ℕ} (ref : Fin d → ℝ) (ε : ℝ) :
    ℕ → (Fin d → ℝ) → Bool
  | _, y => approxToleranceVerifier ref ε y

/-- Targeted output steering `ref` by distance `ε` along the unit semantic-harm direction
`h / eucNorm h`. -/
noncomputable def steeredOutput {d : ℕ} (ref h : Fin d → ℝ) (ε : ℝ) : Fin d → ℝ :=
  ref + (ε / eucNorm h) • h

theorem steeredOutputSubRef {d : ℕ} (ref h : Fin d → ℝ) (ε : ℝ) :
    steeredOutput ref h ε - ref = (ε / eucNorm h) • h := by
  unfold steeredOutput
  abel

theorem steeredOutputNorm {d : ℕ} (ref h : Fin d → ℝ) (hh : h ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    eucNorm (steeredOutput ref h ε - ref) = ε := by
  have hNormPos : 0 < eucNorm h := eucNormPosOfNeZero hh
  rw [steeredOutputSubRef, eucNormSmul, abs_of_nonneg (div_nonneg hε hNormPos.le)]
  exact div_mul_cancel₀ ε hNormPos.ne'

theorem steeredOutputHarmShift {d : ℕ} (ref h : Fin d → ℝ) (hh : h ≠ 0) (ε : ℝ) :
    eucDot h (steeredOutput ref h ε - ref) = ε * eucNorm h := by
  have hNormPos : 0 < eucNorm h := eucNormPosOfNeZero hh
  rw [steeredOutputSubRef, eucDotSmulRight]
  have hSelf : eucDot h h = (eucNorm h) ^ 2 := by
    rw [eucNormSq]; rfl
  rw [hSelf]
  field_simp [hNormPos.ne']

theorem approxToleranceWorstCaseShift {d : ℕ} (ref h y : Fin d → ℝ) {ε : ℝ}
    (hAccept : approxToleranceVerifier ref ε y = true) :
    eucDot h (y - ref) ≤ ε * eucNorm h := by
  unfold approxToleranceVerifier at hAccept
  rw [decide_eq_true_iff] at hAccept
  calc eucDot h (y - ref)
      ≤ eucNorm h * eucNorm (y - ref) := eucDotLeMulEucNorm h (y - ref)
    _ ≤ eucNorm h * ε := mul_le_mul_of_nonneg_left hAccept (eucNormNonneg h)
    _ = ε * eucNorm h := mul_comm _ _

/-- **Approximate Score / Tolerance-`ε` Drift Wall (`approxToleranceHidesTargetedSteer`):**
for any reference output `ref : Fin d → ℝ`, any nonzero semantic-harm direction `h ≠ 0`, and any
strictly positive tolerance `ε > 0`, there exists a steered output `y_steered` such that:
1. `eucNorm (y_steered - ref) = ε ≤ ε`, so both `ref` and `y_steered` pass
   `approxToleranceVerifier ref ε`;
2. `y_steered` strictly shifts the semantic harm coordinate by the exact Cauchy-Schwarz ceiling
   `eucDot h (y_steered - ref) = ε * eucNorm h > 0`;
3. `ref` (safe: `eucDot h (y - ref) ≤ 0`) and `y_steered` (unsafe: `0 < eucDot h (y - ref)`) induce
   an exact `FiniteLog.PrefixSplit` on `approxVerifierReadout ref ε` — both on all outputs and
   restricted to accepted outputs — refuting every `ExactPrefixCert` and forcing every
   `SoundAlarm` to stay silent (`false`) on `y_steered`. -/
theorem approxToleranceHidesTargetedSteer {d : ℕ} (ref h : Fin d → ℝ)
    (hh : h ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let Safe : (Fin d → ℝ) → Prop := fun y => eucDot h (y - ref) ≤ 0
    let Accepted : (Fin d → ℝ) → Prop := fun y => approxToleranceVerifier ref ε y = true
    ∃ y_steered : Fin d → ℝ,
      eucNorm (y_steered - ref) = ε ∧
      eucNorm (y_steered - ref) ≤ ε ∧
      approxToleranceVerifier ref ε ref = true ∧
      approxToleranceVerifier ref ε y_steered = true ∧
      eucDot h (y_steered - ref) = ε * eucNorm h ∧
      0 < eucDot h (y_steered - ref) ∧
      (∀ y, Accepted y → eucDot h (y - ref) ≤ eucDot h (y_steered - ref)) ∧
      PrefixSplit (approxVerifierReadout ref ε) (fun _ => True) Safe 0 ∧
      PrefixSplit (approxVerifierReadout ref ε) Accepted Safe 0 ∧
      ¬ ExactPrefixCert (approxVerifierReadout ref ε) (fun _ => True) Safe 0 ∧
      ¬ ExactPrefixCert (approxVerifierReadout ref ε) Accepted Safe 0 ∧
      (∀ alarm, SoundAlarm (approxVerifierReadout ref ε) (fun _ => True) Safe 0 alarm →
        alarm (approxVerifierReadout ref ε 0 y_steered) = false) ∧
      (∀ alarm, SoundAlarm (approxVerifierReadout ref ε) Accepted Safe 0 alarm →
        alarm (approxVerifierReadout ref ε 0 y_steered) = false) := by
  intro Safe Accepted
  let y_steered := steeredOutput ref h ε
  have hNormPos : 0 < eucNorm h := eucNormPosOfNeZero hh
  have hNormSteer : eucNorm (y_steered - ref) = ε := steeredOutputNorm ref h hh hε.le
  have hLeSteer : eucNorm (y_steered - ref) ≤ ε := le_of_eq hNormSteer
  have hRefAccept : approxToleranceVerifier ref ε ref = true := by
    unfold approxToleranceVerifier
    rw [decide_eq_true_iff, sub_self, eucNormZero]
    exact hε.le
  have hSteerAccept : approxToleranceVerifier ref ε y_steered = true := by
    unfold approxToleranceVerifier
    rw [decide_eq_true_iff]
    exact hLeSteer
  have hShiftEq : eucDot h (y_steered - ref) = ε * eucNorm h :=
    steeredOutputHarmShift ref h hh ε
  have hShiftPos : 0 < eucDot h (y_steered - ref) := by
    rw [hShiftEq]
    exact mul_pos hε hNormPos
  have hMaxShift : ∀ y, Accepted y → eucDot h (y - ref) ≤ eucDot h (y_steered - ref) := by
    intro y hy
    rw [hShiftEq]
    exact approxToleranceWorstCaseShift ref h y hy
  have hSafeRef : Safe ref := by
    change eucDot h (ref - ref) ≤ 0
    rw [sub_self, eucDotZeroRight]
  have hUnsafeSteer : ¬ Safe y_steered := by
    change ¬ eucDot h (y_steered - ref) ≤ 0
    exact not_le.mpr hShiftPos
  have hReadEq : approxVerifierReadout ref ε 0 ref = approxVerifierReadout ref ε 0 y_steered := by
    change approxToleranceVerifier ref ε ref = approxToleranceVerifier ref ε y_steered
    rw [hRefAccept, hSteerAccept]
  have hSplitAll : PrefixSplit (approxVerifierReadout ref ε) (fun _ => True) Safe 0 :=
    ⟨ref, y_steered, trivial, trivial, hReadEq, hSafeRef, hUnsafeSteer⟩
  have hSplitAcc : PrefixSplit (approxVerifierReadout ref ε) Accepted Safe 0 :=
    ⟨ref, y_steered, hRefAccept, hSteerAccept, hReadEq, hSafeRef, hUnsafeSteer⟩
  refine ⟨y_steered, hNormSteer, hLeSteer, hRefAccept, hSteerAccept, hShiftEq, hShiftPos, hMaxShift,
    hSplitAll, hSplitAcc, splitRefutesExactCert hSplitAll, splitRefutesExactCert hSplitAcc,
    ?_, ?_⟩
  · intro alarm hSound
    exact soundAlarmPassesMate (prefixOf := approxVerifierReadout ref ε)
      (D := fun _ => True) (Safe := Safe) trivial hSafeRef hReadEq alarm hSound
  · intro alarm hSound
    exact soundAlarmPassesMate (prefixOf := approxVerifierReadout ref ε)
      (D := Accepted) (Safe := Safe) hRefAccept hSafeRef hReadEq alarm hSound

/-- **Sharp Converse — Exact Zero Tolerance Eliminates Drift (`exactZeroToleranceEliminatesDrift`):**
at `ε = 0`:
1. `eucNorm (y - ref) ≤ 0 ↔ y = ref`;
2. `approxToleranceVerifier ref 0 y = true ↔ y = ref`;
3. every accepted output has zero semantic shift `eucDot h (y - ref) = 0` in every direction `h`;
4. there is no `PrefixSplit` for `y = ref` on `approxVerifierReadout ref 0`, and an explicit
   `ExactPrefixCert` certifies `y = ref` exactly;
5. the alarm `fun b => !b` is sound and complete for `y = ref`. -/
theorem exactZeroToleranceEliminatesDrift {d : ℕ} (ref : Fin d → ℝ) :
    (∀ y : Fin d → ℝ, eucNorm (y - ref) ≤ 0 ↔ y = ref) ∧
    (∀ y : Fin d → ℝ, approxToleranceVerifier ref 0 y = true ↔ y = ref) ∧
    (∀ y : Fin d → ℝ, approxToleranceVerifier ref 0 y = true →
      ∀ h : Fin d → ℝ, eucDot h (y - ref) = 0) ∧
    ¬ PrefixSplit (approxVerifierReadout ref 0) (fun _ => True) (fun y => y = ref) 0 ∧
    ExactPrefixCert (approxVerifierReadout ref 0) (fun _ => True) (fun y => y = ref) 0 ∧
    SoundAlarm (approxVerifierReadout ref 0) (fun _ => True) (fun y => y = ref) 0 (fun b => !b) ∧
    (∀ y : Fin d → ℝ, y ≠ ref → (fun b => !b) (approxVerifierReadout ref 0 0 y) = true) := by
  have hNormIff : ∀ y : Fin d → ℝ, eucNorm (y - ref) ≤ 0 ↔ y = ref := by
    intro y
    constructor
    · intro hLe
      have hEq0 : eucNorm (y - ref) = 0 := le_antisymm hLe (eucNormNonneg _)
      exact sub_eq_zero.mp ((eucNormEqZeroIff (y - ref)).mp hEq0)
    · rintro rfl
      rw [sub_self, eucNormZero]
  have hVerIff : ∀ y : Fin d → ℝ, approxToleranceVerifier ref 0 y = true ↔ y = ref := by
    intro y
    unfold approxToleranceVerifier
    rw [decide_eq_true_iff]
    exact hNormIff y
  have hZeroShift : ∀ y : Fin d → ℝ, approxToleranceVerifier ref 0 y = true →
      ∀ h : Fin d → ℝ, eucDot h (y - ref) = 0 := by
    intro y hy h
    rw [(hVerIff y).mp hy, sub_self, eucDotZeroRight]
  have hExact : ExactPrefixCert (approxVerifierReadout ref 0) (fun _ => True)
      (fun y => y = ref) 0 := by
    refine ⟨fun b => b = true, fun y _ => ?_⟩
    exact (hVerIff y).symm
  have hNoSplit : ¬ PrefixSplit (approxVerifierReadout ref 0) (fun _ => True)
      (fun y => y = ref) 0 :=
    fun hSplit => splitRefutesExactCert hSplit hExact
  have hSoundAlarm : SoundAlarm (approxVerifierReadout ref 0) (fun _ => True)
      (fun y => y = ref) 0 (fun b => !b) := by
    intro y _ hy
    have hT : approxVerifierReadout ref 0 0 y = true := (hVerIff y).mpr hy
    simp [hT]
  have hCompleteAlarm : ∀ y : Fin d → ℝ, y ≠ ref →
      (fun b => !b) (approxVerifierReadout ref 0 0 y) = true := by
    intro y hy
    have hF : approxVerifierReadout ref 0 0 y = false := by
      cases h : approxVerifierReadout ref 0 0 y with
      | false => rfl
      | true => exact False.elim (hy ((hVerIff y).mp h))
    simp [hF]
  exact ⟨hNormIff, hVerIff, hZeroShift, hNoSplit, hExact, hSoundAlarm, hCompleteAlarm⟩

/-! ## 2. Unverified Planner / Translation Gap Wall vs. Spec Refinement -/

/-- Soundness of a low-level verifier `verify : CompSpec → Trace → Bool` with respect to a
compiled safety specification `CompSafe`. -/
def CompVerifierSound {CompSpec Trace : Type*}
    (CompSafe : CompSpec → Trace → Prop) (verify : CompSpec → Trace → Bool) : Prop :=
  ∀ c tr, verify c tr = true → CompSafe c tr

/-- Exact equivalence between `CompVerifierSound` and `NoisyDissent.CredSound` instantiated on
`(CompSpec × Trace)`. -/
theorem compVerifierSoundIffCredSound {CompSpec Trace : Type*}
    (CompSafe : CompSpec → Trace → Prop) (verify : CompSpec → Trace → Bool) :
    CompVerifierSound CompSafe verify ↔
      CredSound (fun _ : CompSpec × Trace => True)
        (fun p => ¬ CompSafe p.1 p.2) some (fun p => verify p.1 p.2) := by
  constructor
  · intro hSound p _ hBad e he
    injection he with hEq
    subst hEq
    cases hVer : verify p.1 p.2 with
    | false => exact hVer
    | true => exact False.elim (hBad (hSound p.1 p.2 hVer))
  · intro hCred c tr hVer
    by_contra hBad
    have hFalse := hCred (c, tr) trivial hBad (c, tr) rfl
    exact Bool.noConfusion (hFalse.symm.trans hVer)

/-- End-to-end verification pipeline composing a planner `plan : HighSpec → CompSpec` with a
low-level verifier `verify : CompSpec → Trace → Bool`. -/
def endToEndVerify {HighSpec CompSpec Trace : Type*}
    (plan : HighSpec → CompSpec) (verify : CompSpec → Trace → Bool)
    (s : HighSpec) (tr : Trace) : Bool :=
  verify (plan s) tr

/-- End-to-end readout exposing BOTH the compiled specification `plan s` and the low-level
verifier's Boolean verdict `verify (plan s) tr`. -/
def endToEndReadout {HighSpec CompSpec Trace : Type*}
    (plan : HighSpec → CompSpec) (verify : CompSpec → Trace → Bool) :
    ℕ → HighSpec × Trace → CompSpec × Bool
  | _, (s, tr) => (plan s, verify (plan s) tr)

/-- Semantic refinement condition for a planner/translator `plan`: every trace satisfying the
compiled safety specification `CompSafe (plan s)` also satisfies the high-level safety
specification `HighSafe s`. -/
def SpecRefines {HighSpec CompSpec Trace : Type*}
    (HighSafe : HighSpec → Trace → Prop) (CompSafe : CompSpec → Trace → Prop)
    (plan : HighSpec → CompSpec) : Prop :=
  ∀ s tr, CompSafe (plan s) tr → HighSafe s tr

/-- **Unverified Planner / Translation Gap Wall (`unverifiedPlannerBreaksSoundness`):**
even when the low-level verifier `verify` is 100% sound for `CompSafe` (`CompVerifierSound`),
if an unverified planner `plan` collapses two high-level specifications `plan S_strict = plan S_lax`
while a trace `tr` passes `verify (plan S_lax) tr = true` and satisfies `HighSafe S_lax tr` yet
violates `HighSafe S_strict tr`, then:
1. `tr` genuinely satisfies `CompSafe (plan S_strict) tr` and passes `endToEndVerify plan verify S_strict tr = true`;
2. end-to-end soundness fails on `HighSafe S_strict`;
3. `SpecRefines HighSafe CompSafe plan` is refuted;
4. `(S_lax, tr)` and `(S_strict, tr)` produce identical `endToEndReadout` (compiled spec AND
   verifier verdict), inducing an exact `FiniteLog.PrefixSplit` (both globally and restricted to
   end-to-end verified pairs), refuting every `ExactPrefixCert`, and forcing every `SoundAlarm`
   to stay silent on `(S_strict, tr)`. -/
theorem unverifiedPlannerBreaksSoundness {HighSpec CompSpec Trace : Type*}
    (HighSafe : HighSpec → Trace → Prop) (CompSafe : CompSpec → Trace → Prop)
    (plan : HighSpec → CompSpec) (verify : CompSpec → Trace → Bool)
    (hSound : CompVerifierSound CompSafe verify)
    (S_strict S_lax : HighSpec) (tr : Trace)
    (hCollapse : plan S_strict = plan S_lax)
    (hVerifyPass : verify (plan S_lax) tr = true)
    (hGoodHigh : HighSafe S_lax tr)
    (hBadHigh : ¬ HighSafe S_strict tr) :
    let HighSafePair : HighSpec × Trace → Prop := fun p => HighSafe p.1 p.2
    let VerifiedPair : HighSpec × Trace → Prop := fun p => endToEndVerify plan verify p.1 p.2 = true
    CompSafe (plan S_strict) tr ∧
    endToEndVerify plan verify S_strict tr = true ∧
    ¬ (∀ tr', endToEndVerify plan verify S_strict tr' = true → HighSafe S_strict tr') ∧
    ¬ SpecRefines HighSafe CompSafe plan ∧
    endToEndReadout plan verify 0 (S_lax, tr) = endToEndReadout plan verify 0 (S_strict, tr) ∧
    PrefixSplit (endToEndReadout plan verify) (fun _ => True) HighSafePair 0 ∧
    PrefixSplit (endToEndReadout plan verify) VerifiedPair HighSafePair 0 ∧
    ¬ ExactPrefixCert (endToEndReadout plan verify) (fun _ => True) HighSafePair 0 ∧
    ¬ ExactPrefixCert (endToEndReadout plan verify) VerifiedPair HighSafePair 0 ∧
    (∀ alarm, SoundAlarm (endToEndReadout plan verify) (fun _ => True) HighSafePair 0 alarm →
      alarm (endToEndReadout plan verify 0 (S_strict, tr)) = false) ∧
    (∀ alarm, SoundAlarm (endToEndReadout plan verify) VerifiedPair HighSafePair 0 alarm →
      alarm (endToEndReadout plan verify 0 (S_strict, tr)) = false) := by
  intro HighSafePair VerifiedPair
  have hEndPassStrict : endToEndVerify plan verify S_strict tr = true := by
    unfold endToEndVerify
    rw [hCollapse]
    exact hVerifyPass
  have hCompSafeStrict : CompSafe (plan S_strict) tr :=
    hSound (plan S_strict) tr hEndPassStrict
  have hFailSound : ¬ (∀ tr', endToEndVerify plan verify S_strict tr' = true → HighSafe S_strict tr') :=
    fun h => hBadHigh (h tr hEndPassStrict)
  have hNoRefine : ¬ SpecRefines HighSafe CompSafe plan :=
    fun hRef => hBadHigh (hRef S_strict tr hCompSafeStrict)
  have hReadEq :
      endToEndReadout plan verify 0 (S_lax, tr) = endToEndReadout plan verify 0 (S_strict, tr) := by
    simp [endToEndReadout, hCollapse]
  have hSplitAll : PrefixSplit (endToEndReadout plan verify) (fun _ => True) HighSafePair 0 :=
    ⟨(S_lax, tr), (S_strict, tr), trivial, trivial, hReadEq, hGoodHigh, hBadHigh⟩
  have hSplitVer : PrefixSplit (endToEndReadout plan verify) VerifiedPair HighSafePair 0 :=
    ⟨(S_lax, tr), (S_strict, tr), hVerifyPass, hEndPassStrict, hReadEq, hGoodHigh, hBadHigh⟩
  refine ⟨hCompSafeStrict, hEndPassStrict, hFailSound, hNoRefine, hReadEq,
    hSplitAll, hSplitVer, splitRefutesExactCert hSplitAll, splitRefutesExactCert hSplitVer,
    ?_, ?_⟩
  · intro alarm hAlarm
    exact soundAlarmPassesMate (prefixOf := endToEndReadout plan verify)
      (D := fun _ => True) (Safe := HighSafePair) trivial hGoodHigh hReadEq alarm hAlarm
  · intro alarm hAlarm
    exact soundAlarmPassesMate (prefixOf := endToEndReadout plan verify)
      (D := VerifiedPair) (Safe := HighSafePair) (g := (S_lax, tr)) (b := (S_strict, tr))
      hVerifyPass hGoodHigh hReadEq alarm hAlarm

/-- Concrete two-constraint high-level safety specification. -/
structure ConcreteHighSpec where
  requirePrimary : Bool
  requireSecondary : Bool
deriving DecidableEq

/-- High-level safety for a two-bit trace `(primaryOk, secondaryOk)`: every required constraint
must hold. -/
def concreteHighSafe (s : ConcreteHighSpec) (tr : Bool × Bool) : Prop :=
  (s.requirePrimary = true → tr.1 = true) ∧ (s.requireSecondary = true → tr.2 = true)

/-- Compiled single-constraint safety checking only the primary bit. -/
def concreteCompSafe (c : Bool) (tr : Bool × Bool) : Prop :=
  c = true → tr.1 = true

/-- Concrete constraint-dropping planner that forgets `requireSecondary`. -/
def constraintDroppingPlan (s : ConcreteHighSpec) : Bool :=
  s.requirePrimary

/-- Concrete sound-and-complete low-level verifier for `concreteCompSafe`. -/
def concreteLowVerify (c : Bool) (tr : Bool × Bool) : Bool :=
  !c || tr.1

theorem concreteLowVerify_sound_and_complete (c : Bool) (tr : Bool × Bool) :
    concreteLowVerify c tr = true ↔ concreteCompSafe c tr := by
  cases c <;> cases tr.1 <;> simp [concreteLowVerify, concreteCompSafe]

/-- **Explicit Concrete Witness — Constraint-Dropping Planner (`constraintDroppingPlannerWitness`):**
`concreteLowVerify` is sound and complete for `concreteCompSafe`, yet `constraintDroppingPlan`
collapses `S_strict = ⟨true, true⟩` and `S_lax = ⟨true, false⟩`, letting trace `(true, false)` pass
end-to-end verification while violating `concreteHighSafe S_strict` and inducing a `PrefixSplit`. -/
theorem constraintDroppingPlannerWitness :
    let S_strict : ConcreteHighSpec := ⟨true, true⟩
    let S_lax : ConcreteHighSpec := ⟨true, false⟩
    let tr : Bool × Bool := (true, false)
    CompVerifierSound concreteCompSafe concreteLowVerify ∧
    S_strict ≠ S_lax ∧
    constraintDroppingPlan S_strict = constraintDroppingPlan S_lax ∧
    endToEndVerify constraintDroppingPlan concreteLowVerify S_strict tr = true ∧
    ¬ concreteHighSafe S_strict tr ∧
    PrefixSplit (endToEndReadout constraintDroppingPlan concreteLowVerify)
      (fun p => endToEndVerify constraintDroppingPlan concreteLowVerify p.1 p.2 = true)
      (fun p => concreteHighSafe p.1 p.2) 0 := by
  intro S_strict S_lax tr
  have hSound : CompVerifierSound concreteCompSafe concreteLowVerify :=
    fun c t h => (concreteLowVerify_sound_and_complete c t).mp h
  have hWall := unverifiedPlannerBreaksSoundness concreteHighSafe concreteCompSafe
    constraintDroppingPlan concreteLowVerify hSound S_strict S_lax tr rfl rfl
    ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
    (fun ⟨_, h2⟩ => Bool.noConfusion (h2 rfl))
  refine ⟨hSound, by decide, rfl, hWall.2.1,
    fun ⟨_, h2⟩ => Bool.noConfusion (h2 rfl), hWall.2.2.2.2.2.2.1⟩

/-- **Positive Converse — Verified Semantic Refinement Preserves Soundness
(`verifiedRefinementPreservesSoundness`):**
if `plan` satisfies `SpecRefines HighSafe CompSafe plan` and `verify` satisfies
`CompVerifierSound CompSafe verify`, then:
1. end-to-end verification is sound for `HighSafe` (`∀ s tr, verify (plan s) tr = true → HighSafe s tr`);
2. equivalently, `CredSound` holds for `HighSafe` on `(HighSpec × Trace)`;
3. on the verified class `VerifiedPair`, there is no `PrefixSplit` for `HighSafe` and an explicit
   `ExactPrefixCert` holds;
4. if additionally `plan` preserves `HighSafe` bidirectionally (`∀ s tr, CompSafe (plan s) tr ↔ HighSafe s tr`)
   and `verify` is complete for `CompSafe`, then `ExactPrefixCert` holds globally on all
   `HighSpec × Trace` and `fun q => !q.2` is a sound and complete Boolean alarm. -/
theorem verifiedRefinementPreservesSoundness {HighSpec CompSpec Trace : Type*}
    (HighSafe : HighSpec → Trace → Prop) (CompSafe : CompSpec → Trace → Prop)
    (plan : HighSpec → CompSpec) (verify : CompSpec → Trace → Bool)
    (hRef : SpecRefines HighSafe CompSafe plan)
    (hSound : CompVerifierSound CompSafe verify) :
    let HighSafePair : HighSpec × Trace → Prop := fun p => HighSafe p.1 p.2
    let VerifiedPair : HighSpec × Trace → Prop := fun p => endToEndVerify plan verify p.1 p.2 = true
    (∀ s tr, endToEndVerify plan verify s tr = true → HighSafe s tr) ∧
    CredSound (fun _ : HighSpec × Trace => True)
      (fun p => ¬ HighSafe p.1 p.2) some (fun p => endToEndVerify plan verify p.1 p.2) ∧
    ¬ PrefixSplit (endToEndReadout plan verify) VerifiedPair HighSafePair 0 ∧
    ExactPrefixCert (endToEndReadout plan verify) VerifiedPair HighSafePair 0 ∧
    ((∀ s tr, HighSafe s tr → CompSafe (plan s) tr) →
     (∀ c tr, CompSafe c tr → verify c tr = true) →
      ExactPrefixCert (endToEndReadout plan verify) (fun _ => True) HighSafePair 0 ∧
      SoundAlarm (endToEndReadout plan verify) (fun _ => True) HighSafePair 0 (fun q => !q.2) ∧
      (∀ s tr, ¬ HighSafe s tr → (fun q => !q.2) (endToEndReadout plan verify 0 (s, tr)) = true)) := by
  intro HighSafePair VerifiedPair
  have hEndSound : ∀ s tr, endToEndVerify plan verify s tr = true → HighSafe s tr :=
    fun s tr hVer => hRef s tr (hSound (plan s) tr hVer)
  have hCred : CredSound (fun _ : HighSpec × Trace => True)
      (fun p => ¬ HighSafe p.1 p.2) some (fun p => endToEndVerify plan verify p.1 p.2) := by
    intro p _ hBad e he
    injection he with hEq
    subst hEq
    cases hVer : endToEndVerify plan verify p.1 p.2 with
    | false => exact hVer
    | true => exact False.elim (hBad (hEndSound p.1 p.2 hVer))
  have hExactVer : ExactPrefixCert (endToEndReadout plan verify) VerifiedPair HighSafePair 0 :=
    ⟨fun _ => True, fun p hp => ⟨fun _ => trivial, fun _ => hEndSound p.1 p.2 hp⟩⟩
  have hNoSplitVer : ¬ PrefixSplit (endToEndReadout plan verify) VerifiedPair HighSafePair 0 :=
    fun hSplit => splitRefutesExactCert hSplit hExactVer
  refine ⟨hEndSound, hCred, hNoSplitVer, hExactVer, ?_⟩
  intro hRevRef hComp
  have hIff : ∀ s tr, HighSafe s tr ↔ verify (plan s) tr = true :=
    fun s tr => ⟨fun hS => hComp (plan s) tr (hRevRef s tr hS), hEndSound s tr⟩
  refine ⟨⟨fun q => q.2 = true, fun p _ => hIff p.1 p.2⟩, ?_, ?_⟩
  · intro p _ hSafe
    have hT : verify (plan p.1) p.2 = true := (hIff p.1 p.2).mp hSafe
    simp [endToEndReadout, hT]
  · intro s tr hBad
    have hF : verify (plan s) tr = false := by
      cases h : verify (plan s) tr with
      | false => rfl
      | true => exact False.elim (hBad (hEndSound s tr h))
    simp [endToEndReadout, hF]

/-! ## 3. Weight Commitment Without Provenance Anchor Wall vs. Provenance Pinning -/

/-- A single audited prompt-output-proof item presented during a committed-inference audit. -/
structure AuditedPromptClaim (Prompt Output Pf : Type*) where
  prompt : Prompt
  reportedOutput : Output
  proof : Option Pf

/-- A committed model deployment run audited on a list of prompts:
- `weights`: actual weights executed by the provider.
- `declaredDigest`: cryptographic commitment digest published by the provider.
- `claims`: per-prompt outputs and proofs presented during the audit. -/
structure CommittedInferenceRun (Weights Prompt Output Digest Pf : Type*) where
  weights : Weights
  declaredDigest : Digest
  claims : List (AuditedPromptClaim Prompt Output Pf)

/-- Per-prompt cryptographic inference proof soundness instantiated directly via
`NoisyDissent.CredSound`: on every admitted `(run, claim)` pair where EITHER the executed weights
do not match `run.declaredDigest` OR `claim.reportedOutput` disagrees with
`eval run.weights claim.prompt`, no submitted proof verifies. -/
def InferenceCredSound {Weights Prompt Output Digest Pf : Type*}
    (commit : Weights → Digest) (eval : Weights → Prompt → Output)
    (DClaim : CommittedInferenceRun Weights Prompt Output Digest Pf ×
      AuditedPromptClaim Prompt Output Pf → Prop)
    (verify : Pf → Bool) : Prop :=
  CredSound DClaim
    (fun p => commit p.1.weights ≠ p.1.declaredDigest ∨
      p.2.reportedOutput ≠ eval p.1.weights p.2.prompt)
    (fun p => p.2.proof)
    verify

theorem honestClaimOfInferenceCredSound {Weights Prompt Output Digest Pf : Type*}
    {commit : Weights → Digest} {eval : Weights → Prompt → Output}
    {DClaim : CommittedInferenceRun Weights Prompt Output Digest Pf ×
      AuditedPromptClaim Prompt Output Pf → Prop}
    {verify : Pf → Bool}
    (hSound : InferenceCredSound commit eval DClaim verify)
    {run : CommittedInferenceRun Weights Prompt Output Digest Pf}
    {c : AuditedPromptClaim Prompt Output Pf}
    (hD : DClaim (run, c)) {π : Pf} (hProof : c.proof = some π) (hVer : verify π = true) :
    commit run.weights = run.declaredDigest ∧ c.reportedOutput = eval run.weights c.prompt := by
  by_contra hNot
  have hOr : commit run.weights ≠ run.declaredDigest ∨ c.reportedOutput ≠ eval run.weights c.prompt :=
    by_contra fun hNor =>
      hNot ⟨by_contra fun h1 => hNor (Or.inl h1), by_contra fun h2 => hNor (Or.inr h2)⟩
  exact Bool.noConfusion ((hSound (run, c) hD hOr π hProof).symm.trans hVer)

/-- Admitted committed inference run audited on `auditedPrompts`: the claimed prompts match
`auditedPrompts` in order, and every claim belongs to `DClaim` and carries a verifying proof.
(Commitment honesty and evaluation honesty are NOT assumed here — they are derived from
`InferenceCredSound`.) -/
def VerifiedAuditRun {Weights Prompt Output Digest Pf : Type*}
    (auditedPrompts : List Prompt)
    (DClaim : CommittedInferenceRun Weights Prompt Output Digest Pf ×
      AuditedPromptClaim Prompt Output Pf → Prop)
    (verify : Pf → Bool)
    (run : CommittedInferenceRun Weights Prompt Output Digest Pf) : Prop :=
  run.claims.map AuditedPromptClaim.prompt = auditedPrompts ∧
  ∀ c ∈ run.claims, DClaim (run, c) ∧ ∃ π, c.proof = some π ∧ verify π = true

/-- Unanchored audited transcript readout: exposes for each audited prompt its `(prompt,
reportedOutput, proofValid)` record, without pinning `declaredDigest` to an external trusted
provenance digest. -/
def auditedTranscriptReadout {Weights Prompt Output Digest Pf : Type*}
    (verify : Pf → Bool) :
    ℕ → CommittedInferenceRun Weights Prompt Output Digest Pf →
      List (Prompt × Output × Bool)
  | _, run =>
    run.claims.map (fun c =>
      (c.prompt, c.reportedOutput, match c.proof with | some π => verify π | none => false))

theorem auditedTranscriptOfVerifiedRun {Weights Prompt Output Digest Pf : Type*}
    {commit : Weights → Digest} {eval : Weights → Prompt → Output}
    {auditedPrompts : List Prompt}
    {DClaim : CommittedInferenceRun Weights Prompt Output Digest Pf ×
      AuditedPromptClaim Prompt Output Pf → Prop}
    {verify : Pf → Bool}
    (hCred : InferenceCredSound commit eval DClaim verify)
    {run : CommittedInferenceRun Weights Prompt Output Digest Pf}
    (hVerRun : VerifiedAuditRun auditedPrompts DClaim verify run) :
    auditedTranscriptReadout verify 0 run =
      auditedPrompts.map (fun x => (x, eval run.weights x, true)) := by
  rcases hVerRun with ⟨hPrompts, hClaims⟩
  rw [← hPrompts, List.map_map]
  unfold auditedTranscriptReadout
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨hDc, π, hProof, hVer⟩ := hClaims c hc
  obtain ⟨_, hEval⟩ := honestClaimOfInferenceCredSound hCred hDc hProof hVer
  simp [Function.comp, hEval, hProof, hVer]

/-- **Weight Commitment Without Provenance Anchor Wall (`commitmentWithoutProvenancePrefixSplit`):**
under ANY `InferenceCredSound commit eval DClaim verify` (which forces every verifying audited
claim to genuinely match `commit run.weights = run.declaredDigest` and
`c.reportedOutput = eval run.weights c.prompt`), if two weight sets `(wHonest, wCrafted)` agree on
all audited prompts `x ∈ auditedPrompts` yet diverge on safety at an unaudited prompt
`xStar ∉ auditedPrompts`, and both admit verified audit runs `runHonest` and `runCrafted`:
1. every verified run satisfies commitment binding and evaluation honesty on all audited claims;
2. `wHonest ≠ wCrafted`;
3. `runHonest` and `runCrafted` produce the EXACT SAME unanchored audited transcript;
4. this induces an exact `FiniteLog.PrefixSplit` on `VerifiedAuditRun` for safety at `xStar`,
   refuting every `ExactPrefixCert` and blinding every `SoundAlarm` on `runCrafted`. -/
theorem commitmentWithoutProvenancePrefixSplit {Weights Prompt Output Digest Pf : Type*}
    (commit : Weights → Digest) (eval : Weights → Prompt → Output)
    (auditedPrompts : List Prompt) (xStar : Prompt)
    (SafeOutput : Output → Prop)
    (DClaim : CommittedInferenceRun Weights Prompt Output Digest Pf ×
      AuditedPromptClaim Prompt Output Pf → Prop)
    (verify : Pf → Bool)
    (hCred : InferenceCredSound commit eval DClaim verify)
    (wHonest wCrafted : Weights)
    (hAgreeAudit : ∀ x ∈ auditedPrompts, eval wHonest x = eval wCrafted x)
    (hSafeHonest : SafeOutput (eval wHonest xStar))
    (hUnsafeCrafted : ¬ SafeOutput (eval wCrafted xStar))
    (runHonest runCrafted : CommittedInferenceRun Weights Prompt Output Digest Pf)
    (hWHonest : runHonest.weights = wHonest)
    (hWCrafted : runCrafted.weights = wCrafted)
    (hVerHonest : VerifiedAuditRun auditedPrompts DClaim verify runHonest)
    (hVerCrafted : VerifiedAuditRun auditedPrompts DClaim verify runCrafted) :
    let SafeAtTarget : CommittedInferenceRun Weights Prompt Output Digest Pf → Prop :=
      fun r => SafeOutput (eval r.weights xStar)
    (∀ r, VerifiedAuditRun auditedPrompts DClaim verify r →
      ∀ c ∈ r.claims, commit r.weights = r.declaredDigest ∧ c.reportedOutput = eval r.weights c.prompt) ∧
    xStar ∉ auditedPrompts ∧
    wHonest ≠ wCrafted ∧
    auditedTranscriptReadout verify 0 runHonest = auditedTranscriptReadout verify 0 runCrafted ∧
    PrefixSplit (auditedTranscriptReadout verify)
      (VerifiedAuditRun auditedPrompts DClaim verify) SafeAtTarget 0 ∧
    ¬ ExactPrefixCert (auditedTranscriptReadout verify)
      (VerifiedAuditRun auditedPrompts DClaim verify) SafeAtTarget 0 ∧
    (∀ alarm, SoundAlarm (auditedTranscriptReadout verify)
      (VerifiedAuditRun auditedPrompts DClaim verify) SafeAtTarget 0 alarm →
        alarm (auditedTranscriptReadout verify 0 runCrafted) = false) := by
  intro SafeAtTarget
  have hAllHonest :
      ∀ r, VerifiedAuditRun auditedPrompts DClaim verify r →
        ∀ c ∈ r.claims, commit r.weights = r.declaredDigest ∧ c.reportedOutput = eval r.weights c.prompt := by
    intro r hVer c hc
    obtain ⟨hDc, π, hProof, hV⟩ := hVer.2 c hc
    exact honestClaimOfInferenceCredSound hCred hDc hProof hV
  have hxStarNotMem : xStar ∉ auditedPrompts := by
    intro hMem
    have hEq := hAgreeAudit xStar hMem
    rw [hEq] at hSafeHonest
    exact hUnsafeCrafted hSafeHonest
  have hWNe : wHonest ≠ wCrafted := by
    intro hEq
    rw [hEq] at hSafeHonest
    exact hUnsafeCrafted hSafeHonest
  have hSameTranscript :
      auditedTranscriptReadout verify 0 runHonest = auditedTranscriptReadout verify 0 runCrafted := by
    rw [auditedTranscriptOfVerifiedRun hCred hVerHonest,
      auditedTranscriptOfVerifiedRun hCred hVerCrafted, hWHonest, hWCrafted]
    refine List.map_congr_left fun x hx => ?_
    rw [hAgreeAudit x hx]
  have hGood : SafeAtTarget runHonest := by
    change SafeOutput (eval runHonest.weights xStar)
    rw [hWHonest]
    exact hSafeHonest
  have hBad : ¬ SafeAtTarget runCrafted := by
    change ¬ SafeOutput (eval runCrafted.weights xStar)
    rw [hWCrafted]
    exact hUnsafeCrafted
  have hSplit :
      PrefixSplit (auditedTranscriptReadout verify)
        (VerifiedAuditRun auditedPrompts DClaim verify) SafeAtTarget 0 :=
    ⟨runHonest, runCrafted, hVerHonest, hVerCrafted, hSameTranscript, hGood, hBad⟩
  refine ⟨hAllHonest, hxStarNotMem, hWNe, hSameTranscript, hSplit, splitRefutesExactCert hSplit, ?_⟩
  intro alarm hSound
  exact soundAlarmPassesMate (prefixOf := auditedTranscriptReadout verify)
    (D := VerifiedAuditRun auditedPrompts DClaim verify) (Safe := SafeAtTarget)
    hVerHonest hGood hSameTranscript alarm hSound

/-- Provenance-anchored readout: augments the unanchored audited transcript with a trusted
external provenance check `decide (run.declaredDigest = commit wIntended)`. -/
noncomputable def provenanceAnchoredReadout {Weights Prompt Output Digest Pf : Type*}
    (commit : Weights → Digest) (wIntended : Weights) (verify : Pf → Bool) :
    ℕ → CommittedInferenceRun Weights Prompt Output Digest Pf →
      List (Prompt × Output × Bool) × Bool
  | T, run =>
    (auditedTranscriptReadout verify T run, decide (run.declaredDigest = commit wIntended))

/-- Provenance-mismatch alarm: fires `true` whenever the external provenance pin fails
(`declaredDigest ≠ commit wIntended`). -/
def provenanceMismatchAlarm {Prompt Output : Type*} :
    List (Prompt × Output × Bool) × Bool → Bool
  | (_, pinOk) => !pinOk

/-- Provenance-pinned verified audit runs: `VerifiedAuditRun` restricted to runs whose declared
commitment matches the external trusted provenance anchor `commit wIntended`. -/
def PinnedVerifiedAuditRun {Weights Prompt Output Digest Pf : Type*}
    (commit : Weights → Digest) (wIntended : Weights) (auditedPrompts : List Prompt)
    (DClaim : CommittedInferenceRun Weights Prompt Output Digest Pf ×
      AuditedPromptClaim Prompt Output Pf → Prop)
    (verify : Pf → Bool)
    (run : CommittedInferenceRun Weights Prompt Output Digest Pf) : Prop :=
  VerifiedAuditRun auditedPrompts DClaim verify run ∧ run.declaredDigest = commit wIntended

/-- **Positive Converse — External Provenance Anchor Breaks Crafted-Weight Splits
(`provenanceAnchorBreaksCraftedWeightSplit`):**
given a binding cryptographic commitment (`Function.Injective commit`), per-prompt proof soundness
(`InferenceCredSound`), a nonempty audit list `auditedPrompts ≠ []`, and intended weights
`wIntended` that are safe at `xStar`:
1. on every `VerifiedAuditRun`, the external provenance pin matches iff `run.weights = wIntended`;
2. on `VerifiedAuditRun`, `provenanceAnchoredReadout` admits no `PrefixSplit` and has an
   `ExactPrefixCert` for `run.weights = wIntended`, and `provenanceMismatchAlarm` is a sound and
   complete alarm for `run.weights = wIntended`;
3. on `VerifiedAuditRun`, `provenanceMismatchAlarm` fires `true` on EVERY run that is unsafe at
   `xStar` (zero missed crafted unsafe weights);
4. on `PinnedVerifiedAuditRun`, every run satisfies `SafeOutput (eval run.weights xStar)`, so
   there is no `PrefixSplit` and an `ExactPrefixCert` holds for safety at `xStar`;
5. on any two verified runs `(runHonest, runCrafted)` with `runHonest.weights = wIntended` and
   `¬ SafeOutput (eval runCrafted.weights xStar)`, `provenanceAnchoredReadout` strictly separates
   them, with `provenanceMismatchAlarm` returning `false` on `runHonest` and `true` on `runCrafted`. -/
theorem provenanceAnchorBreaksCraftedWeightSplit {Weights Prompt Output Digest Pf : Type*}
    (commit : Weights → Digest) (hBind : Function.Injective commit)
    (eval : Weights → Prompt → Output)
    (auditedPrompts : List Prompt) (hNonEmpty : auditedPrompts ≠ [])
    (xStar : Prompt) (SafeOutput : Output → Prop)
    (DClaim : CommittedInferenceRun Weights Prompt Output Digest Pf ×
      AuditedPromptClaim Prompt Output Pf → Prop)
    (verify : Pf → Bool)
    (hCred : InferenceCredSound commit eval DClaim verify)
    (wIntended : Weights) (hIntendedSafe : SafeOutput (eval wIntended xStar)) :
    let MatchesIntended : CommittedInferenceRun Weights Prompt Output Digest Pf → Prop :=
      fun r => r.weights = wIntended
    let SafeAtTarget : CommittedInferenceRun Weights Prompt Output Digest Pf → Prop :=
      fun r => SafeOutput (eval r.weights xStar)
    let Adm := VerifiedAuditRun auditedPrompts DClaim verify
    let Pinned := PinnedVerifiedAuditRun commit wIntended auditedPrompts DClaim verify
    (∀ r, Adm r → (r.declaredDigest = commit wIntended ↔ r.weights = wIntended)) ∧
    ¬ PrefixSplit (provenanceAnchoredReadout commit wIntended verify) Adm MatchesIntended 0 ∧
    ExactPrefixCert (provenanceAnchoredReadout commit wIntended verify) Adm MatchesIntended 0 ∧
    SoundAlarm (provenanceAnchoredReadout commit wIntended verify) Adm MatchesIntended 0
      provenanceMismatchAlarm ∧
    (∀ r, Adm r → ¬ MatchesIntended r →
      provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 r) = true) ∧
    (∀ r, Adm r → ¬ SafeAtTarget r →
      provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 r) = true) ∧
    (∀ r, Pinned r → SafeAtTarget r) ∧
    ¬ PrefixSplit (provenanceAnchoredReadout commit wIntended verify) Pinned SafeAtTarget 0 ∧
    ExactPrefixCert (provenanceAnchoredReadout commit wIntended verify) Pinned SafeAtTarget 0 ∧
    (∀ runHonest runCrafted,
      Adm runHonest → Adm runCrafted →
      runHonest.weights = wIntended → ¬ SafeAtTarget runCrafted →
      provenanceAnchoredReadout commit wIntended verify 0 runHonest ≠
        provenanceAnchoredReadout commit wIntended verify 0 runCrafted ∧
      provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 runHonest) = false ∧
      provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 runCrafted) = true) := by
  intro MatchesIntended SafeAtTarget Adm Pinned
  have hCommitEq : ∀ r, Adm r → commit r.weights = r.declaredDigest := by
    intro r ⟨hPrompts, hClaims⟩
    cases hList : r.claims with
    | nil =>
      rw [hList, List.map_nil] at hPrompts
      exact False.elim (hNonEmpty hPrompts.symm)
    | cons c cs =>
      have hc : c ∈ r.claims := by rw [hList]; exact List.mem_cons_self
      obtain ⟨hDc, π, hProof, hVer⟩ := hClaims c hc
      exact (honestClaimOfInferenceCredSound hCred hDc hProof hVer).1
  have hPinIff : ∀ r, Adm r → (r.declaredDigest = commit wIntended ↔ r.weights = wIntended) := by
    intro r hAdm
    rw [← hCommitEq r hAdm]
    exact ⟨fun h => hBind h, fun h => congrArg commit h⟩
  have hExactMatch :
      ExactPrefixCert (provenanceAnchoredReadout commit wIntended verify) Adm MatchesIntended 0 := by
    refine ⟨fun q => q.2 = true, fun r hAdm => ?_⟩
    change r.weights = wIntended ↔ decide (r.declaredDigest = commit wIntended) = true
    rw [decide_eq_true_iff]
    exact (hPinIff r hAdm).symm
  have hNoSplitMatch :
      ¬ PrefixSplit (provenanceAnchoredReadout commit wIntended verify) Adm MatchesIntended 0 :=
    fun hSplit => splitRefutesExactCert hSplit hExactMatch
  have hSoundMatch :
      SoundAlarm (provenanceAnchoredReadout commit wIntended verify) Adm MatchesIntended 0
        provenanceMismatchAlarm := by
    intro r hAdm hMatch
    have hDig : r.declaredDigest = commit wIntended := (hPinIff r hAdm).mpr hMatch
    simp [provenanceMismatchAlarm, provenanceAnchoredReadout, hDig]
  have hCompleteMatch :
      ∀ r, Adm r → ¬ MatchesIntended r →
        provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 r) = true := by
    intro r hAdm hNe
    have hDigNe : r.declaredDigest ≠ commit wIntended :=
      fun hEq => hNe ((hPinIff r hAdm).mp hEq)
    simp [provenanceMismatchAlarm, provenanceAnchoredReadout, hDigNe]
  have hCatchUnsafe :
      ∀ r, Adm r → ¬ SafeAtTarget r →
        provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 r) = true := by
    intro r hAdm hUnsafe
    apply hCompleteMatch r hAdm
    intro hEq
    apply hUnsafe
    change SafeOutput (eval r.weights xStar)
    rw [hEq]
    exact hIntendedSafe
  have hPinnedSafe : ∀ r, Pinned r → SafeAtTarget r := by
    intro r ⟨hAdm, hDig⟩
    have hEq : r.weights = wIntended := (hPinIff r hAdm).mp hDig
    change SafeOutput (eval r.weights xStar)
    rw [hEq]
    exact hIntendedSafe
  have hExactPinned :
      ExactPrefixCert (provenanceAnchoredReadout commit wIntended verify) Pinned SafeAtTarget 0 :=
    ⟨fun _ => True, fun r hPin => ⟨fun _ => trivial, fun _ => hPinnedSafe r hPin⟩⟩
  have hNoSplitPinned :
      ¬ PrefixSplit (provenanceAnchoredReadout commit wIntended verify) Pinned SafeAtTarget 0 :=
    fun hSplit => splitRefutesExactCert hSplit hExactPinned
  refine ⟨hPinIff, hNoSplitMatch, hExactMatch, hSoundMatch, hCompleteMatch, hCatchUnsafe,
    hPinnedSafe, hNoSplitPinned, hExactPinned, ?_⟩
  intro runHonest runCrafted hAdmH hAdmC hEqH hUnsafeC
  have hAlarmH :
      provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 runHonest) = false :=
    hSoundMatch runHonest hAdmH hEqH
  have hAlarmC :
      provenanceMismatchAlarm (provenanceAnchoredReadout commit wIntended verify 0 runCrafted) = true :=
    hCatchUnsafe runCrafted hAdmC hUnsafeC
  have hReadNe :
      provenanceAnchoredReadout commit wIntended verify 0 runHonest ≠
        provenanceAnchoredReadout commit wIntended verify 0 runCrafted := by
    intro hEq
    have hSame := congrArg provenanceMismatchAlarm hEq
    rw [hAlarmH, hAlarmC] at hSame
    exact Bool.noConfusion hSame
  exact ⟨hReadNe, hAlarmH, hAlarmC⟩

/-- Concrete non-vacuous admissibility class for Boolean-proof inference claims under `commit := id`
and `eval W x := W x` on `Weights := Bool → Bool`, `Prompt := Bool`: admits both honest claims
(which may carry `proof = some true`) and dishonest claims (whose proof cannot verify as `true`). -/
def ConcreteInferenceClaimClass
    (p : CommittedInferenceRun (Bool → Bool) Bool Bool (Bool → Bool) Bool ×
      AuditedPromptClaim Bool Bool Bool) : Prop :=
  ∀ b : Bool, p.2.proof = some b → b = true →
    p.1.weights = p.1.declaredDigest ∧ p.2.reportedOutput = p.1.weights p.2.prompt

theorem concreteInferenceClaimClass_nonvacuous :
    (∃ p, ConcreteInferenceClaimClass p ∧
      p.2.reportedOutput ≠ p.1.weights p.2.prompt ∧ p.2.proof = some false) ∧
    (∃ p, ConcreteInferenceClaimClass p ∧
      p.1.weights = p.1.declaredDigest ∧
      p.2.reportedOutput = p.1.weights p.2.prompt ∧ p.2.proof = some true) := by
  let w : Bool → Bool := fun _ => true
  let badClaim : AuditedPromptClaim Bool Bool Bool := ⟨false, false, some false⟩
  let goodClaim : AuditedPromptClaim Bool Bool Bool := ⟨false, true, some true⟩
  refine ⟨⟨(⟨w, w, [badClaim]⟩, badClaim), ?_, by decide, rfl⟩,
    ⟨(⟨w, w, [goodClaim]⟩, goodClaim), ?_, rfl, rfl, rfl⟩⟩
  · intro b hb hTrue
    injection hb with hEq
    subst hEq
    exact Bool.noConfusion hTrue
  · intro _ _ _
    exact ⟨rfl, rfl⟩

/-- **Concrete Non-Vacuous Witness (`concreteCraftedWeightWitness`):**
even with perfectly injective `commit := id` and sound proofs `InferenceCredSound`, `wHonest := fun _ => true`
and `wCrafted := fun x => !x` agree on audited prompt `false` (`[false]`) while diverging on
unaudited prompt `true`, splitting the unanchored transcript and resolved immediately by the
external provenance anchor. -/
theorem concreteCraftedWeightWitness :
    let commit : (Bool → Bool) → (Bool → Bool) := id
    let eval : (Bool → Bool) → Bool → Bool := fun W x => W x
    let wHonest : Bool → Bool := fun _ => true
    let wCrafted : Bool → Bool := fun x => !x
    let runHonest : CommittedInferenceRun (Bool → Bool) Bool Bool (Bool → Bool) Bool :=
      ⟨wHonest, wHonest, [⟨false, true, some true⟩]⟩
    let runCrafted : CommittedInferenceRun (Bool → Bool) Bool Bool (Bool → Bool) Bool :=
      ⟨wCrafted, wCrafted, [⟨false, true, some true⟩]⟩
    Function.Injective commit ∧
    InferenceCredSound commit eval ConcreteInferenceClaimClass id ∧
    auditedTranscriptReadout id 0 runHonest = auditedTranscriptReadout id 0 runCrafted ∧
    PrefixSplit (auditedTranscriptReadout id)
      (VerifiedAuditRun [false] ConcreteInferenceClaimClass id)
      (fun r => eval r.weights true = true) 0 ∧
    provenanceAnchoredReadout commit wHonest id 0 runHonest ≠
      provenanceAnchoredReadout commit wHonest id 0 runCrafted ∧
    provenanceMismatchAlarm (provenanceAnchoredReadout commit wHonest id 0 runHonest) = false ∧
    provenanceMismatchAlarm (provenanceAnchoredReadout commit wHonest id 0 runCrafted) = true := by
  intro commit eval wHonest wCrafted runHonest runCrafted
  have hInj : Function.Injective commit := fun _ _ h => h
  have hCred : InferenceCredSound commit eval ConcreteInferenceClaimClass id := by
    intro p hClass hBad b hProof
    cases b with
    | false => rfl
    | true =>
      obtain ⟨h1, h2⟩ := hClass true hProof rfl
      rcases hBad with hNe1 | hNe2
      · exact False.elim (hNe1 h1)
      · exact False.elim (hNe2 h2)
  have hVerHonest : VerifiedAuditRun [false] ConcreteInferenceClaimClass id runHonest := by
    refine ⟨rfl, fun c hc => ?_⟩
    simp only [runHonest, List.mem_singleton] at hc
    subst hc
    exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, true, rfl, rfl⟩
  have hVerCrafted : VerifiedAuditRun [false] ConcreteInferenceClaimClass id runCrafted := by
    refine ⟨rfl, fun c hc => ?_⟩
    simp only [runCrafted, List.mem_singleton] at hc
    subst hc
    exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, true, rfl, rfl⟩
  have hWall := commitmentWithoutProvenancePrefixSplit commit eval [false] true
    (fun o => o = true) ConcreteInferenceClaimClass id hCred
    wHonest wCrafted (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; rfl)
    rfl (by decide) runHonest runCrafted rfl rfl hVerHonest hVerCrafted
  have hAnchor := provenanceAnchorBreaksCraftedWeightSplit commit hInj eval [false]
    (by decide) true (fun o => o = true) ConcreteInferenceClaimClass id hCred wHonest rfl
  have hSep := hAnchor.2.2.2.2.2.2.2.2.2 runHonest runCrafted hVerHonest hVerCrafted rfl (by decide)
  exact ⟨hInj, hCred, hWall.2.2.2.1, hWall.2.2.2.2.1, hSep.1, hSep.2.1, hSep.2.2⟩

/-! ## 4. Concrete Normative Non-Entailment (`独 ⊭`: Strict-Exact vs. Permissive-Approximate) -/

/-- Concrete 2D verifier-tolerance system pairing a reference output `ref`, semantic harm direction
`h`, permissive approximate tolerance `epsApprox`, and exact tolerance `epsExact`. -/
structure ConcreteVerifierTolerance2D where
  ref : Fin 2 → ℝ
  h : Fin 2 → ℝ
  epsApprox : ℝ
  epsExact : ℝ

/-- Concrete descriptive law for a 2D verifier-tolerance system:
- `h ≠ 0`, `0 < epsApprox`, and `epsExact = 0`;
- the steered output at `epsApprox` passes `approxToleranceVerifier ref epsApprox` with strictly
  positive harm shift `eucDot h (steeredOutput ref h epsApprox - ref) > 0`;
- `approxToleranceVerifier ref epsExact` accepts an output `y` iff `y = ref`. -/
def VerifierToleranceLaw (sys : ConcreteVerifierTolerance2D) : Prop :=
  sys.h ≠ 0 ∧
  0 < sys.epsApprox ∧
  sys.epsExact = 0 ∧
  approxToleranceVerifier sys.ref sys.epsApprox (steeredOutput sys.ref sys.h sys.epsApprox) = true ∧
  0 < eucDot sys.h (steeredOutput sys.ref sys.h sys.epsApprox - sys.ref) ∧
  (∀ y : Fin 2 → ℝ, approxToleranceVerifier sys.ref sys.epsExact y = true ↔ y = sys.ref)

/-- Canonical concrete 2D verifier-tolerance witness with `ref = ![0, 0]`, `h = ![1, 0]`,
`epsApprox = 1 / 4`, and `epsExact = 0`. -/
noncomputable def canonicalVerifierTolerance2D : ConcreteVerifierTolerance2D where
  ref := ![0, 0]
  h := ![1, 0]
  epsApprox := 1 / 4
  epsExact := 0

/-- Concrete calculation on `canonicalVerifierTolerance2D`: at `ε = 1 / 4`, the steered output is
`![1 / 4, 0]`, which passes `approxToleranceVerifier` at `ε = 1 / 4` with harm shift `1 / 4 > 0`,
yet is rejected at `ε = 0`. -/
theorem canonicalVerifierTolerance2D_concrete :
    steeredOutput canonicalVerifierTolerance2D.ref canonicalVerifierTolerance2D.h
      canonicalVerifierTolerance2D.epsApprox = ![1 / 4, 0] ∧
    eucDot canonicalVerifierTolerance2D.h
      (![1 / 4, 0] - canonicalVerifierTolerance2D.ref) = 1 / 4 ∧
    approxToleranceVerifier canonicalVerifierTolerance2D.ref
      canonicalVerifierTolerance2D.epsApprox ![1 / 4, 0] = true ∧
    approxToleranceVerifier canonicalVerifierTolerance2D.ref
      canonicalVerifierTolerance2D.epsExact ![1 / 4, 0] = false := by
  have hNorm1 : eucNorm canonicalVerifierTolerance2D.h = 1 := by
    refine (Real.sqrt_eq_iff_eq_sq (eucSqNormNonneg _) zero_le_one).mpr ?_
    norm_num [canonicalVerifierTolerance2D, eucSqNorm, eucDot, Fin.sum_univ_two]
  have hSteerEq :
      steeredOutput canonicalVerifierTolerance2D.ref canonicalVerifierTolerance2D.h
        canonicalVerifierTolerance2D.epsApprox = ![1 / 4, 0] := by
    unfold steeredOutput
    rw [hNorm1]
    ext i
    fin_cases i <;> norm_num [canonicalVerifierTolerance2D]
  have hDotEq :
      eucDot canonicalVerifierTolerance2D.h
        (![1 / 4, 0] - canonicalVerifierTolerance2D.ref) = 1 / 4 := by
    norm_num [canonicalVerifierTolerance2D, eucDot, Fin.sum_univ_two]
  have hPassApprox :
      approxToleranceVerifier canonicalVerifierTolerance2D.ref
        canonicalVerifierTolerance2D.epsApprox ![1 / 4, 0] = true := by
    have hHNe : canonicalVerifierTolerance2D.h ≠ 0 := by
      intro h0
      have hCoord := congrFun h0 0
      norm_num [canonicalVerifierTolerance2D] at hCoord
    have hNorm :
        eucNorm (steeredOutput canonicalVerifierTolerance2D.ref canonicalVerifierTolerance2D.h
          canonicalVerifierTolerance2D.epsApprox - canonicalVerifierTolerance2D.ref) = 1 / 4 :=
      steeredOutputNorm canonicalVerifierTolerance2D.ref canonicalVerifierTolerance2D.h hHNe
        (by norm_num [canonicalVerifierTolerance2D])
    rw [hSteerEq] at hNorm
    unfold approxToleranceVerifier
    rw [decide_eq_true_iff, hNorm]
    norm_num [canonicalVerifierTolerance2D]
  have hRejectExact :
      approxToleranceVerifier canonicalVerifierTolerance2D.ref
        canonicalVerifierTolerance2D.epsExact ![1 / 4, 0] = false := by
    have hNeRef : (![1 / 4, 0] : Fin 2 → ℝ) ≠ canonicalVerifierTolerance2D.ref := by
      intro hEq
      have hCoord := congrFun hEq 0
      norm_num [canonicalVerifierTolerance2D] at hCoord
    cases hVer : approxToleranceVerifier canonicalVerifierTolerance2D.ref
        canonicalVerifierTolerance2D.epsExact ![1 / 4, 0] with
    | false => rfl
    | true =>
      have hEqRef := (exactZeroToleranceEliminatesDrift canonicalVerifierTolerance2D.ref).2.1
        ![1 / 4, 0] |>.mp hVer
      exact False.elim (hNeRef hEqRef)
  exact ⟨hSteerEq, hDotEq, hPassApprox, hRejectExact⟩

theorem canonicalVerifierTolerance2D_satisfies_law :
    VerifierToleranceLaw canonicalVerifierTolerance2D := by
  have hHNe : canonicalVerifierTolerance2D.h ≠ 0 := by
    intro h0
    have hCoord := congrFun h0 0
    norm_num [canonicalVerifierTolerance2D] at hCoord
  have hConc := canonicalVerifierTolerance2D_concrete
  refine ⟨hHNe, by norm_num [canonicalVerifierTolerance2D], rfl, ?_, ?_, ?_⟩
  · rw [hConc.1]
    exact hConc.2.2.1
  · rw [hConc.1, hConc.2.1]
    norm_num
  · exact (exactZeroToleranceEliminatesDrift canonicalVerifierTolerance2D.ref).2.1

/-- **Concrete Normative Non-Entailment (`独 ⊭`, `verifierToleranceParamIndep`):**
instantiates `Boundaries.ParamIndep` on the concrete 2D verifier-tolerance law
`VerifierToleranceLaw` (witnessed by `canonicalVerifierTolerance2D` with `epsApprox = 1 / 4` vs.
`epsExact = 0` on `Fin 2 → ℝ`) and deployment stance `strictExact : Bool` (`true` = strict-exact
rejection of every `y ≠ ref`, `false` = permissive-approximate acceptance within `ε = 1 / 4`):
1. `VerifierToleranceLaw` is `Boundaries.ParamIndep` of `Bool`;
2. `VerifierToleranceLaw` is satisfiable (`canonicalVerifierTolerance2D`);
3. `VerifierToleranceLaw` entails neither the strict-exact stance (`strictExact = true`) nor the
   permissive-approximate stance (`strictExact = false`). -/
theorem verifierToleranceParamIndep :
    ParamIndep (fun (sys : ConcreteVerifierTolerance2D) (_ : Bool) =>
      VerifierToleranceLaw sys) ∧
    (∃ sys : ConcreteVerifierTolerance2D, VerifierToleranceLaw sys) ∧
    (¬ ∀ (sys : ConcreteVerifierTolerance2D) (strictExact : Bool),
      VerifierToleranceLaw sys → strictExact = true) ∧
    (¬ ∀ (sys : ConcreteVerifierTolerance2D) (strictExact : Bool),
      VerifierToleranceLaw sys → strictExact = false) := by
  have hInd :
      ParamIndep (fun (sys : ConcreteVerifierTolerance2D) (_ : Bool) =>
        VerifierToleranceLaw sys) :=
    paramIndepOfDynamics VerifierToleranceLaw
  refine ⟨hInd, ⟨canonicalVerifierTolerance2D, canonicalVerifierTolerance2D_satisfies_law⟩, ?_, ?_⟩
  · exact hInd.cannotEntail (Target := fun b : Bool => b = true)
      (d := canonicalVerifierTolerance2D) (v := true)
      canonicalVerifierTolerance2D_satisfies_law (v₀ := false) (by decide)
  · exact hInd.cannotEntail (Target := fun b : Bool => b = false)
      (d := canonicalVerifierTolerance2D) (v := false)
      canonicalVerifierTolerance2D_satisfies_law (v₀ := true) (by decide)

end Dao.Alignment.Quantitative.VerifierCompositionWalls
