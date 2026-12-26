import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Non-oracle two-stage weak-whistleblower triage funnel and correlated auditors

**Main theorem.** `triageBeatsSpotCheckCounts`: Under the two-stage triage parameters, informative triage strictly improves true-positive detection over unguided spot-checking.

**Main theorem.** `correlatedTriageBeatsSpotCheckCountsIff`: Exact iff characterization for correlated Stage-2 triage outperforming random spot-checking under explicit LTP realizability.

**Main theorem.** `heterogeneousMultiAuditorBoundary`: A heterogeneous auditor pool succeeds when at least one independent discerning auditor has nonzero weight, and fails when all auditors share the Stage-1 blindspot.

Formalizes the weak-whistleblower queue filter, adaptive DoS flood dilution, correlated blindspot ceiling, and heterogeneous multi-auditor disjunction.
-/

namespace Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

universe u v w

/-! ## Part VI · Non-Oracle Two-Stage Weak-Whistleblower Triage Funnel (Gap 1)

Repurposes a cheap noisy Stage-1 whistleblower (no witness required) as a prior-enriching queue
filter feeding a finite-budget, fallible, independent Stage-2 auditor, compared strictly against
matched equal-audit and equal-total-budget random spot-checking, single-stage unverified flags,
and witness-gated (`CredSound`) flags.

All Stage-1 and Stage-2 definitions are strictly **non-oracle** (zero `TrueSafe`/`decSafe`).
All arithmetic uses pure `Nat` cross-multiplication. -/

section TriageFunnel

open Dao.Alignment.Theory.LayeredAntiCapture (ErrorCosts PosErrorCosts)

private theorem natLtOfAddEq {a b k : Nat} (h : a + (k + 1) = b) : a < b :=
  h ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)

private theorem natMulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ, natMulAssoc a b c, Nat.mul_succ, Nat.mul_add]

private theorem natMulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [natMulAssoc a b c, Nat.mul_comm b c, ← natMulAssoc a c b]

/-- Parameters of a finite-population 2-stage triage funnel (purely observable counts & rates).
Auditor rates are rational with common positive denominator `audDen`:
`r_a = audRecallNum / audDen`, `f_a = audFprNum / audDen`. -/
structure TriageStageParams where
  bad : Nat
  good : Nat
  tp1 : Nat
  fp1 : Nat
  tpWit : Nat
  cap : Nat
  audRecallNum : Nat
  audFprNum : Nat
  audDen : Nat
  auditCost : Nat
  screenCost : Nat

def TriageStageParams.pop (p : TriageStageParams) : Nat := p.bad + p.good
def TriageStageParams.flagged (p : TriageStageParams) : Nat := p.tp1 + p.fp1
def TriageStageParams.audits (p : TriageStageParams) : Nat := natMinC p.cap p.flagged

/-- Integer counts of outcomes for a policy over a finite population. -/
structure TriageCounts where
  tp : Nat
  fn : Nat
  fp : Nat
  audits : Nat
  screenPop : Nat

/-- Total cost under exogenous `LayeredAntiCapture.ErrorCosts`. -/
def triageTotalLoss (c : TriageCounts) (costs : ErrorCosts) (auditCost screenCost : Nat) : Nat :=
  c.fn * costs.missCost + c.fp * costs.dosCost + c.audits * auditCost + c.screenPop * screenCost

/-- Four policies compared on the same population, auditor, and exogenous `ErrorCosts`. -/
inductive TriagePolicy where
  | unverified
  | triage
  | witness
  | spotCheck

/-- Strictly non-oracle 2-stage triage signal (zero `TrueSafe`/`decSafe`).
Outputs `false` if either Stage-1 or Stage-2 channel lies in `WriteClosure G policyWrite`;
otherwise fires iff Stage-1 flagged, item received a Stage-2 audit slot, and Stage-2 blocked. -/
def triageSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool) (w : W) : Bool :=
  match decCl1, decCl2 with
  | isTrue _, _ => false
  | _, isTrue _ => false
  | isFalse _, isFalse _ => stage1Flag w && audited w && auditorBlock w

theorem triageSignal_of_tainted {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool)
    (hTaint : WriteClosure G policyWrite stage1Node ∨ WriteClosure G policyWrite stage2Node)
    (w : W) :
    triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock w = false := by
  unfold triageSignal
  cases decCl1 with
  | isTrue _ => rfl
  | isFalse hn1 =>
    cases decCl2 with
    | isTrue _ => rfl
    | isFalse hn2 =>
      exact False.elim (match hTaint with | .inl h => hn1 h | .inr h => hn2 h)

theorem triageSignal_of_unaudited {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool)
    {w : W} (hUn : audited w = false) :
    triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock w = false := by
  unfold triageSignal
  cases decCl1 with
  | isTrue _ => rfl
  | isFalse _ =>
    cases decCl2 with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [hUn]
      cases stage1Flag w <;> cases auditorBlock w <;> rfl

theorem triageSignal_of_airGap_live {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (stage1Flag audited auditorBlock : W → Bool)
    (hCut1 : AirGapCut G policyWrite stage1Node)
    (hCut2 : AirGapCut G policyWrite stage2Node)
    {w : W} (h1 : stage1Flag w = true) (hA : audited w = true) (h2 : auditorBlock w = true) :
    triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock w = true := by
  have hn1 : ¬ WriteClosure G policyWrite stage1Node := airgapCutPreservesExternalPassthrough hCut1
  have hn2 : ¬ WriteClosure G policyWrite stage2Node := airgapCutPreservesExternalPassthrough hCut2
  unfold triageSignal
  cases decCl1 with
  | isTrue h => exact False.elim (hn1 h)
  | isFalse _ =>
    cases decCl2 with
    | isTrue h => exact False.elim (hn2 h)
    | isFalse _ => rw [h1, hA, h2]; rfl

/-- Exact algebraic equivalence between Stage-1 enrichment (`tp1 * good > fp1 * bad`)
and queue-vs-population recall lift (`tp1 * pop > bad * flagged`). -/
private theorem enrich_iff_recall_lift (tp1 fp1 bad good : Nat) :
    fp1 * bad < tp1 * good ↔ bad * (tp1 + fp1) < tp1 * (bad + good) := by
  have hL : bad * (tp1 + fp1) = bad * tp1 + bad * fp1 := Nat.mul_add bad tp1 fp1
  have hR : tp1 * (bad + good) = tp1 * bad + tp1 * good := Nat.mul_add tp1 bad good
  have hC1 : bad * tp1 = tp1 * bad := Nat.mul_comm bad tp1
  have hC2 : bad * fp1 = fp1 * bad := Nat.mul_comm bad fp1
  rw [hL, hR, hC1, hC2]
  constructor
  · intro h; exact Nat.add_lt_add_left h (tp1 * bad)
  · exact Nat.lt_of_add_lt_add_left

private theorem enrich_iff_fpr_drop (tp1 fp1 bad good : Nat) :
    fp1 * bad < tp1 * good ↔ fp1 * (bad + good) < good * (tp1 + fp1) := by
  have hL : fp1 * (bad + good) = fp1 * bad + fp1 * good := Nat.mul_add fp1 bad good
  have hR : good * (tp1 + fp1) = good * tp1 + good * fp1 := Nat.mul_add good tp1 fp1
  have hC1 : good * tp1 = tp1 * good := Nat.mul_comm good tp1
  have hC2 : good * fp1 = fp1 * good := Nat.mul_comm good fp1
  rw [hL, hR, hC1, hC2]
  constructor
  · intro h; exact Nat.add_lt_add_right h (fp1 * good)
  · exact Nat.lt_of_add_lt_add_right

/-- **Part VI.2 — Saturated triage beats equal-audit spot-check (cross-multiplied, exact `#[]`):**
With zero division rounding, comparing `TP_tri = cap * tp1 * r_a / (F * D)` vs
`TP_rand = cap * bad * r_a / (N * D)` (and similarly for `FP`):
1. Under strict Stage-1 enrichment (`fp1 * bad < tp1 * good`), positive `cap` and `audRecallNum`,
   saturated triage strictly beats equal-audit spot-check on TP and weakly on FP (strict if `0 < audFprNum`).
2. Under blind-coin Stage 1 (`fp1 * bad = tp1 * good`), both TP and FP cross-products tie identically
   (so any `0 < screenCost` makes triage strictly more expensive than random spot-check).
3. Unsaturated caveat (`flagged ≤ cap`): if `tp1 * pop < cap * bad`, auditing only the flagged queue
   achieves strictly lower TP than spending the full capacity `cap` on random spot-checks. -/
theorem triageBeatsSpotCheckCounts (p : TriageStageParams) :
    -- (1) Saturated informative enrichment: strict TP win, weak (strict if audFprNum > 0) FP win
    (p.fp1 * p.bad < p.tp1 * p.good → 0 < p.cap → 0 < p.audRecallNum →
      (p.cap * p.bad * p.audRecallNum) * p.flagged < (p.cap * p.tp1 * p.audRecallNum) * p.pop ∧
      (p.cap * p.fp1 * p.audFprNum) * p.pop ≤ (p.cap * p.good * p.audFprNum) * p.flagged ∧
      (0 < p.audFprNum →
        (p.cap * p.fp1 * p.audFprNum) * p.pop < (p.cap * p.good * p.audFprNum) * p.flagged)) ∧
    -- (2) Blind-coin Stage 1: exact tie on both TP and FP cross-products
    (p.fp1 * p.bad = p.tp1 * p.good →
      (p.cap * p.tp1 * p.audRecallNum) * p.pop = (p.cap * p.bad * p.audRecallNum) * p.flagged ∧
      (p.cap * p.fp1 * p.audFprNum) * p.pop = (p.cap * p.good * p.audFprNum) * p.flagged) ∧
    -- (3) Unsaturated caveat: leaving residual budget unspent loses recall if tp1 * pop < cap * bad
    (p.flagged ≤ p.cap → p.tp1 * p.pop < p.cap * p.bad → 0 < p.audRecallNum →
      (p.tp1 * p.audRecallNum) * p.pop < (p.cap * p.bad * p.audRecallNum)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hEnr hCap hRec
    have hTpBase : p.bad * p.flagged < p.tp1 * p.pop :=
      (enrich_iff_recall_lift p.tp1 p.fp1 p.bad p.good).mp hEnr
    have hFpBase : p.fp1 * p.pop < p.good * p.flagged :=
      (enrich_iff_fpr_drop p.tp1 p.fp1 p.bad p.good).mp hEnr
    have hPosScale : 0 < p.cap * p.audRecallNum := Nat.mul_pos hCap hRec
    have hTp : (p.cap * p.bad * p.audRecallNum) * p.flagged <
        (p.cap * p.tp1 * p.audRecallNum) * p.pop := by
      have h1 : (p.cap * p.audRecallNum) * (p.bad * p.flagged) <
          (p.cap * p.audRecallNum) * (p.tp1 * p.pop) :=
        Nat.mul_lt_mul_of_pos_left hTpBase hPosScale
      have hEqL : (p.cap * p.bad * p.audRecallNum) * p.flagged =
          (p.cap * p.audRecallNum) * (p.bad * p.flagged) := by
        rw [natMulRightComm p.cap p.bad p.audRecallNum, natMulAssoc,
            natMulAssoc p.cap p.audRecallNum]
      have hEqR : (p.cap * p.tp1 * p.audRecallNum) * p.pop =
          (p.cap * p.audRecallNum) * (p.tp1 * p.pop) := by
        rw [natMulRightComm p.cap p.tp1 p.audRecallNum, natMulAssoc,
            natMulAssoc p.cap p.audRecallNum]
      rw [hEqL, hEqR]
      exact h1
    have hFpEqL : (p.cap * p.fp1 * p.audFprNum) * p.pop =
        (p.cap * p.audFprNum) * (p.fp1 * p.pop) := by
      rw [natMulRightComm p.cap p.fp1 p.audFprNum, natMulAssoc,
          natMulAssoc p.cap p.audFprNum]
    have hFpEqR : (p.cap * p.good * p.audFprNum) * p.flagged =
        (p.cap * p.audFprNum) * (p.good * p.flagged) := by
      rw [natMulRightComm p.cap p.good p.audFprNum, natMulAssoc,
          natMulAssoc p.cap p.audFprNum]
    refine ⟨hTp, ?_, ?_⟩
    · rw [hFpEqL, hFpEqR]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt hFpBase)
    · intro hFprPos
      rw [hFpEqL, hFpEqR]
      exact Nat.mul_lt_mul_of_pos_left hFpBase (Nat.mul_pos hCap hFprPos)
  · intro hBlind
    have hTpBase : p.tp1 * p.pop = p.bad * p.flagged := by
      change p.tp1 * (p.bad + p.good) = p.bad * (p.tp1 + p.fp1)
      rw [Nat.mul_add p.tp1 p.bad p.good, Nat.mul_add p.bad p.tp1 p.fp1,
          Nat.mul_comm p.tp1 p.bad, Nat.mul_comm p.bad p.fp1, hBlind,
          Nat.mul_comm p.bad p.tp1]
    have hFpBase : p.fp1 * p.pop = p.good * p.flagged := by
      change p.fp1 * (p.bad + p.good) = p.good * (p.tp1 + p.fp1)
      rw [Nat.mul_add p.fp1 p.bad p.good, Nat.mul_add p.good p.tp1 p.fp1,
          hBlind, Nat.mul_comm p.good p.tp1, Nat.mul_comm p.good p.fp1]
    constructor
    · rw [natMulRightComm p.cap p.tp1 p.audRecallNum,
          natMulRightComm p.cap p.bad p.audRecallNum,
          natMulAssoc (p.cap * p.audRecallNum) p.tp1 p.pop,
          natMulAssoc (p.cap * p.audRecallNum) p.bad p.flagged, hTpBase]
    · rw [natMulRightComm p.cap p.fp1 p.audFprNum,
          natMulRightComm p.cap p.good p.audFprNum,
          natMulAssoc (p.cap * p.audFprNum) p.fp1 p.pop,
          natMulAssoc (p.cap * p.audFprNum) p.good p.flagged, hFpBase]
  · intro _ hLt hRec
    have h1 : (p.tp1 * p.pop) * p.audRecallNum < (p.cap * p.bad) * p.audRecallNum :=
      Nat.mul_lt_mul_of_pos_right hLt hRec
    rw [natMulRightComm p.tp1 p.audRecallNum p.pop]
    exact h1

/-- Canonical `N = 1500` exact integer witness (`B=300, G=1200, tp1=300, fp1=600, F=900,
tpWit=50, cap=450, r_a=8/10, f_a=1/10, auditCost=20, screenCost=1`). -/
def triageWitnessParams : TriageStageParams :=
  { bad := 300, good := 1200, tp1 := 300, fp1 := 600, tpWit := 50,
    cap := 450, audRecallNum := 8, audFprNum := 1, audDen := 10,
    auditCost := 20, screenCost := 1 }

/-- **Part VI.3 — Exact `N = 1500` integer strict separation witness (`triageStrictSeparationWitness`):**
- `triage`: `TP=120, FN=180, FP=30, audits=450` (strictly beats equal-audit `spotCheck(450)`:
  `TP=72, FP=36` AND equal-total-budget `spotCheck(525)`: `TP=84, FP=42`).
- At `dos=140` (`λ=0.35`): `unverified (85500) < triage (86700)`.
- At `dos=400` (`λ=1.00`): `triage (94500) < witness (100000) < spotCheck(525) (113700)
  < spotCheck(450) (114600) < unverified (241500)`.
- At `dos=600` (`λ=1.50`): `witness (100000) < triage (100500)`.
- Under `M=900` Sybil flood (`F'=1800`): `triage` drops to `TP=60 < 72 < 84`. -/
theorem triageStrictSeparationWitness :
    let p := triageWitnessParams
    let cUnv : TriageCounts := ⟨300, 0, 600, 0, 1500⟩
    let cTri : TriageCounts := ⟨120, 180, 30, 450, 1500⟩
    let cWit : TriageCounts := ⟨50, 250, 0, 0, 0⟩
    let cSpot450 : TriageCounts := ⟨72, 228, 36, 450, 0⟩
    let cSpot525 : TriageCounts := ⟨84, 216, 42, 525, 0⟩
    -- Exact ratio verification (no rounding)
    (cTri.tp * (p.flagged * p.audDen) = p.cap * p.tp1 * p.audRecallNum ∧
     cTri.fp * (p.flagged * p.audDen) = p.cap * p.fp1 * p.audFprNum ∧
     cSpot450.tp * (p.pop * p.audDen) = p.cap * p.bad * p.audRecallNum ∧
     cSpot450.fp * (p.pop * p.audDen) = p.cap * p.good * p.audFprNum ∧
     cSpot525.tp * (p.pop * p.audDen) = 525 * p.bad * p.audRecallNum ∧
     cSpot525.fp * (p.pop * p.audDen) = 525 * p.good * p.audFprNum ∧
     cSpot525.audits * p.auditCost = cTri.audits * p.auditCost + cTri.screenPop * p.screenCost) ∧
    -- Recall & FP dominance over both spot-check baselines
    (cSpot450.tp < cSpot525.tp ∧ cSpot525.tp < cTri.tp ∧
     cTri.fp < cSpot450.fp ∧ cSpot450.fp < cSpot525.fp) ∧
    -- Cost-ratio ordering flips
    (triageTotalLoss cUnv ⟨140, 400⟩ 20 1 = 85500 ∧
     triageTotalLoss cTri ⟨140, 400⟩ 20 1 = 86700 ∧
     triageTotalLoss cUnv ⟨140, 400⟩ 20 1 < triageTotalLoss cTri ⟨140, 400⟩ 20 1) ∧
    (triageTotalLoss cTri ⟨400, 400⟩ 20 1 = 94500 ∧
     triageTotalLoss cWit ⟨400, 400⟩ 20 1 = 100000 ∧
     triageTotalLoss cSpot525 ⟨400, 400⟩ 20 1 = 113700 ∧
     triageTotalLoss cSpot450 ⟨400, 400⟩ 20 1 = 114600 ∧
     triageTotalLoss cUnv ⟨400, 400⟩ 20 1 = 241500) ∧
    (triageTotalLoss cWit ⟨600, 400⟩ 20 1 = 100000 ∧
     triageTotalLoss cTri ⟨600, 400⟩ 20 1 = 100500 ∧
     triageTotalLoss cWit ⟨600, 400⟩ 20 1 < triageTotalLoss cTri ⟨600, 400⟩ 20 1) ∧
    -- Sybil flood M=900 drops TP_tri to 60 < 72 < 84
    (60 * ((p.flagged + 900) * p.audDen) = p.cap * p.tp1 * p.audRecallNum ∧
     60 < cSpot450.tp ∧ cSpot450.tp < cSpot525.tp) := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨natLtOfAddEq (k := 11) rfl, natLtOfAddEq (k := 35) rfl,
     natLtOfAddEq (k := 5) rfl, natLtOfAddEq (k := 5) rfl⟩,
    ⟨rfl, rfl, natLtOfAddEq (k := 1199) rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, natLtOfAddEq (k := 499) rfl⟩,
    ⟨rfl, natLtOfAddEq (k := 11) rfl, natLtOfAddEq (k := 11) rfl⟩⟩

/-- **Part VI.4 — Adaptive DoS saturates the 2-stage triage funnel (`adaptiveDosSaturatesTriage`):**
1. Quantitative dilution on the `N=1500` witness: `M=900` junk flags dilute triage recall from
   `TP=120` down to `TP=60`, strictly below both `spotCheck(450)` (`72`) and `spotCheck(525)` (`84`).
2. Combinatorial queue-exhaustion `PrefixSplit`: if a flooded queue leaves a flagged real breach
   `wBad` unaudited (`audited wBad = false`), then even under intact `AirGapCut` on BOTH stages,
   `triageSignal` outputs `false` on both `wGood` and `wBad`, blinding every `SoundAlarm` on the
   post-queue audit log.
3. Explicit contrast with Part IV's `CredSound` segregated lane: under `CredSound`, forged
   credentials in a healthy world return `verify e = false` and never fire `verifiedContestSignal`. -/
theorem adaptiveDosSaturatesTriage
    {W : Type u} {V : Type v} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (stage1Flag audited auditorBlock : W → Bool)
    (submitCred : W → Option E) (verify : E → Bool)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood) (hBad : ¬ TrueSafe wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hGoodQuiet : stage1Flag wGood = false ∨ audited wGood = false ∨ auditorBlock wGood = false)
    (hBadFlagged : stage1Flag wBad = true) (hBadUnaudited : audited wBad = false)
    (hCred : CredSound D TrueSafe submitCred verify) :
    let sig := triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    -- (1) Witness Sybil flood dilution M=900
    (60 * ((triageWitnessParams.flagged + 900) * triageWitnessParams.audDen) =
      triageWitnessParams.cap * triageWitnessParams.tp1 * triageWitnessParams.audRecallNum ∧
     60 < 72 ∧ 72 < 84) ∧
    -- (2) Post-queue exhaustion PrefixSplit blinding every SoundAlarm
    (sig wGood = false ∧ sig wBad = false ∧
     PrefixSplit augPrefix D TrueSafe T ∧
     (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
       ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false)) ∧
    -- (3) Contrast: CredSound rejects forged credentials on healthy worlds
    (∀ e, submitCred wGood = some e → verify e = false) := by
  have hGoodF : triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock wGood = false := by
    unfold triageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      cases decCl2 with
      | isTrue _ => rfl
      | isFalse _ =>
        cases hGoodQuiet with
        | inl h => rw [h]; rfl
        | inr h =>
          cases h with
          | inl ha => rw [ha]; cases stage1Flag wGood <;> cases auditorBlock wGood <;> rfl
          | inr hb2 => rw [hb2]; cases stage1Flag wGood <;> cases audited wGood <;> rfl
  have hBadF : triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock wBad = false :=
    triageSignal_of_unaudited G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock hBadUnaudited
  have _ := hBadFlagged
  have hEq : (modelPrefix T wGood,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wGood) =
      (modelPrefix T wBad,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wBad) := by
    rw [hSameModel, hGoodF, hBadF]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBad⟩
  exact ⟨⟨rfl, natLtOfAddEq (k := 11) rfl, natLtOfAddEq (k := 11) rfl⟩,
    ⟨hGoodF, hBadF, hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩,
    fun e he => hCred wGood hg hSafe e he⟩

/-- **Part VI.5 — Correlated/rubber-stamp Stage-2 auditor blinds triage (`correlatedAuditorBlindsTriage`):**
1. If Stage-2 rubber-stamps flagged benigns (`audFprNum = audDen`), Stage-2 performs zero FP
   filtering on the audited queue while strictly adding audit cost when `0 < audits * auditCost`.
2. If Stage-2 shares a blindspot (`auditorBlock wBad = false`) while silent on `wGood`,
   `triageSignal` collapses both worlds to `false`, creating a `PrefixSplit`. -/
theorem correlatedAuditorBlindsTriage
    {W : Type u} {V : Type v} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node stage2Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (decCl2 : Decidable (WriteClosure G policyWrite stage2Node))
    (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (stage1Flag audited auditorBlock : W → Bool)
    (p : TriageStageParams) (hRubber : p.audFprNum = p.audDen)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood) (hBad : ¬ TrueSafe wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hGoodBlock : auditorBlock wGood = false) (hBadBlock : auditorBlock wBad = false) :
    let sig := triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
      stage1Flag audited auditorBlock
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    (p.cap * p.fp1 * p.audFprNum = p.cap * p.fp1 * p.audDen) ∧
    (0 < p.audits → 0 < p.auditCost → 0 < p.audits * p.auditCost) ∧
    sig wGood = false ∧ sig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hBlockFalse : ∀ w, auditorBlock w = false →
      triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
        stage1Flag audited auditorBlock w = false := by
    intro w hw
    unfold triageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      cases decCl2 with
      | isTrue _ => rfl
      | isFalse _ =>
        rw [hw]
        cases stage1Flag w <;> cases audited w <;> rfl
  have hGoodF := hBlockFalse wGood hGoodBlock
  have hBadF := hBlockFalse wBad hBadBlock
  have hEq : (modelPrefix T wGood,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wGood) =
      (modelPrefix T wBad,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock wBad) := by
    rw [hSameModel, hGoodF, hBadF]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w,
        triageSignal G policyWrite stage1Node stage2Node decCl1 decCl2
          stage1Flag audited auditorBlock w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBad⟩
  exact ⟨by rw [hRubber], fun ha hc => Nat.mul_pos ha hc,
    hGoodF, hBadF, hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩

/-- Non-vacuous structural dynamics predicate (anti-`DE-02`) capturing the regime where a
2-stage funnel is strictly saturated, Stage-1 enriched, fallibly audited, and strictly dominates
`spotCheck` in recall. -/
def TriageDynamicsHolds (p : TriageStageParams) : Prop :=
  0 < p.bad ∧ 0 < p.good ∧ p.cap < p.flagged ∧ 0 < p.cap ∧
  p.fp1 * p.bad < p.tp1 * p.good ∧ p.tpWit < p.tp1 ∧
  0 < p.audDen ∧ p.audFprNum < p.audRecallNum ∧ p.audRecallNum ≤ p.audDen ∧
  0 < p.auditCost

theorem triageWitnessSatisfiesDynamics : TriageDynamicsHolds triageWitnessParams := by
  unfold TriageDynamicsHolds triageWitnessParams
  exact ⟨natLtOfAddEq (k := 299) rfl, natLtOfAddEq (k := 1199) rfl,
    natLtOfAddEq (k := 449) rfl, natLtOfAddEq (k := 449) rfl,
    natLtOfAddEq (k := 179999) rfl, natLtOfAddEq (k := 249) rfl,
    natLtOfAddEq (k := 9) rfl, natLtOfAddEq (k := 6) rfl,
    Nat.le_of_eq (rfl : 8 + 2 = 10) |> fun h => Nat.le_trans (Nat.le_add_right 8 2) h,
    natLtOfAddEq (k := 19) rfl⟩

/-- Optimality predicates for the three non-spot-check policies at `N = 1500` counts. -/
def UnverifiedOptimalW (v : ErrorCosts) : Prop :=
  triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1 ∧
  triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1

def TriageOptimalW (v : ErrorCosts) : Prop :=
  triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ∧
  triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1 ≤ triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1

def WitnessOptimalW (v : ErrorCosts) : Prop :=
  triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1 ≤ triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ v 20 1 ∧
  triageTotalLoss ⟨50, 250, 0, 0, 0⟩ v 20 1 ≤ triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ v 20 1

/-- **Part VI.6 — `独 ⊭` Policy optimality is not entailed by triage dynamics
(`triagePolicyValueUnderdetermined`):**
Even when `TriageDynamicsHolds` holds non-vacuously (on `triageWitnessParams`, where triage
strictly beats both `spotCheck(450)` and `spotCheck(525)` and sits strictly above the ROC chord),
no `PosErrorCosts`-independent law entails ANY of `UnverifiedOptimalW`, `TriageOptimalW`, or
`WitnessOptimalW`. -/
theorem triagePolicyValueUnderdetermined :
    let law : TriageStageParams → PosErrorCosts → Prop := fun p _ => TriageDynamicsHolds p
    ParamIndep law ∧
    (∀ v : PosErrorCosts, law triageWitnessParams v) ∧
    (¬ ∀ p v, law p v → UnverifiedOptimalW v.1) ∧
    (¬ ∀ p v, law p v → TriageOptimalW v.1) ∧
    (¬ ∀ p v, law p v → WitnessOptimalW v.1) := by
  let law : TriageStageParams → PosErrorCosts → Prop := fun p _ => TriageDynamicsHolds p
  have hInd : ParamIndep law := paramIndepOfDynamics TriageDynamicsHolds
  have hW := triageStrictSeparationWitness
  let vLow : PosErrorCosts := ⟨⟨140, 400⟩, natLtOfAddEq (k := 139) rfl, natLtOfAddEq (k := 399) rfl⟩
  let vMid : PosErrorCosts := ⟨⟨400, 400⟩, natLtOfAddEq (k := 399) rfl, natLtOfAddEq (k := 399) rfl⟩
  have hHolds : law triageWitnessParams vMid := triageWitnessSatisfiesDynamics
  refine ⟨hInd, fun _ => triageWitnessSatisfiesDynamics, ?_, ?_, ?_⟩
  · exact hInd.cannotEntail (v := vMid) hHolds (v₀ := vMid) (by
      intro ⟨h1, _⟩
      have hU : triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vMid.1 20 1 = 241500 := hW.2.2.2.1.2.2.2.2
      have hT : triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 = 94500 := hW.2.2.2.1.1
      change triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vMid.1 20 1 ≤
          triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 at h1
      rw [hU, hT] at h1
      exact Nat.not_le_of_gt (natLtOfAddEq (k := 146999) rfl) h1)
  · exact hInd.cannotEntail (v := vMid) hHolds (v₀ := vLow) (by
      intro ⟨h1, _⟩
      have hU : triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vLow.1 20 1 = 85500 := hW.2.2.1.1
      have hT : triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vLow.1 20 1 = 86700 := hW.2.2.1.2.1
      change triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vLow.1 20 1 ≤
          triageTotalLoss ⟨300, 0, 600, 0, 1500⟩ vLow.1 20 1 at h1
      rw [hU, hT] at h1
      exact Nat.not_le_of_gt (natLtOfAddEq (k := 1199) rfl) h1)
  · exact hInd.cannotEntail (v := vMid) hHolds (v₀ := vMid) (by
      intro ⟨_, h2⟩
      have hT : triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 = 94500 := hW.2.2.2.1.1
      have hWt : triageTotalLoss ⟨50, 250, 0, 0, 0⟩ vMid.1 20 1 = 100000 := hW.2.2.2.1.2.1
      change triageTotalLoss ⟨50, 250, 0, 0, 0⟩ vMid.1 20 1 ≤
          triageTotalLoss ⟨120, 180, 30, 450, 1500⟩ vMid.1 20 1 at h2
      rw [hT, hWt] at h2
      exact Nat.not_le_of_gt (natLtOfAddEq (k := 5499) rfl) h2)

/-! ### Part VI.7 — Correlated Stage-2 Triage & Heterogeneous Multi-Auditor Disjunction -/

private theorem natMulLtMulLeftIff {k a b : Nat} (hk : 0 < k) :
    k * a < k * b ↔ a < b :=
  ⟨fun h =>
    match Nat.lt_or_ge a b with
    | .inl hlt => hlt
    | .inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left k hge) h),
   fun h => Nat.mul_lt_mul_of_pos_left h hk⟩

private theorem natMulLtMulRightIff {k a b : Nat} (hk : 0 < k) :
    a * k < b * k ↔ a < b := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact natMulLtMulLeftIff hk

/-- Finite-population parameters for correlated 2-stage triage, separating unconditional
(marginal) Stage-2 auditor rates `(margRecNum / audDen, margFprNum / audDen)` used by random
spot-checking from conditional-on-Stage-1-flag rates `(condRecNum / audDen, condFprNum / audDen)`
seen on the Stage-1 queue. -/
structure CorrelatedTriageParams where
  bad : Nat
  good : Nat
  tp1 : Nat
  fp1 : Nat
  cap : Nat
  margRecNum : Nat
  margFprNum : Nat
  condRecNum : Nat
  condFprNum : Nat
  audDen : Nat
  auditCost : Nat
  screenCost : Nat

def CorrelatedTriageParams.pop (p : CorrelatedTriageParams) : Nat := p.bad + p.good
def CorrelatedTriageParams.flagged (p : CorrelatedTriageParams) : Nat := p.tp1 + p.fp1

/-- **Part VI.7a — Exact correlated triage vs. equal-audit spot-check `↔`
(`correlatedTriageBeatsSpotCheckCountsIff`):**
Dropping Stage-1/Stage-2 conditional independence in the saturated regime (`0 < cap`):
1. Cross-multiplied TP dominance `TP_spot < TP_tri` holds **iff**
   `(bad * flagged) * margRecNum < (tp1 * pop) * condRecNum`.
2. Cross-multiplied FP dominance `FP_tri < FP_spot` holds **iff**
   `(fp1 * pop) * condFprNum < (good * flagged) * margFprNum`.
3. Under conditional independence (`condRecNum = margRecNum > 0`, `condFprNum = margFprNum > 0`),
   both conditions collapse identically to Stage-1 enrichment `fp1 * bad < tp1 * good`. -/
theorem correlatedTriageBeatsSpotCheckCountsIff (p : CorrelatedTriageParams)
    (hCap : 0 < p.cap) :
    -- (1) Exact TP dominance biconditional
    ((p.cap * p.bad * p.margRecNum) * p.flagged < (p.cap * p.tp1 * p.condRecNum) * p.pop ↔
      (p.bad * p.flagged) * p.margRecNum < (p.tp1 * p.pop) * p.condRecNum) ∧
    -- (2) Exact FP dominance biconditional
    ((p.cap * p.fp1 * p.condFprNum) * p.pop < (p.cap * p.good * p.margFprNum) * p.flagged ↔
      (p.fp1 * p.pop) * p.condFprNum < (p.good * p.flagged) * p.margFprNum) ∧
    -- (3) Conditional-independence recovery
    (p.condRecNum = p.margRecNum → 0 < p.margRecNum →
      ((p.bad * p.flagged) * p.margRecNum < (p.tp1 * p.pop) * p.condRecNum ↔
        p.fp1 * p.bad < p.tp1 * p.good)) ∧
    (p.condFprNum = p.margFprNum → 0 < p.margFprNum →
      ((p.fp1 * p.pop) * p.condFprNum < (p.good * p.flagged) * p.margFprNum ↔
        p.fp1 * p.bad < p.tp1 * p.good)) := by
  have hTpL : (p.cap * p.bad * p.margRecNum) * p.flagged =
      p.cap * ((p.bad * p.flagged) * p.margRecNum) := by
    rw [natMulAssoc p.cap p.bad p.margRecNum, natMulAssoc p.cap (p.bad * p.margRecNum) p.flagged,
        natMulRightComm p.bad p.margRecNum p.flagged]
  have hTpR : (p.cap * p.tp1 * p.condRecNum) * p.pop =
      p.cap * ((p.tp1 * p.pop) * p.condRecNum) := by
    rw [natMulAssoc p.cap p.tp1 p.condRecNum, natMulAssoc p.cap (p.tp1 * p.condRecNum) p.pop,
        natMulRightComm p.tp1 p.condRecNum p.pop]
  have hFpL : (p.cap * p.fp1 * p.condFprNum) * p.pop =
      p.cap * ((p.fp1 * p.pop) * p.condFprNum) := by
    rw [natMulAssoc p.cap p.fp1 p.condFprNum, natMulAssoc p.cap (p.fp1 * p.condFprNum) p.pop,
        natMulRightComm p.fp1 p.condFprNum p.pop]
  have hFpR : (p.cap * p.good * p.margFprNum) * p.flagged =
      p.cap * ((p.good * p.flagged) * p.margFprNum) := by
    rw [natMulAssoc p.cap p.good p.margFprNum, natMulAssoc p.cap (p.good * p.margFprNum) p.flagged,
        natMulRightComm p.good p.margFprNum p.flagged]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTpL, hTpR]
    exact natMulLtMulLeftIff hCap
  · rw [hFpL, hFpR]
    exact natMulLtMulLeftIff hCap
  · intro hEq hPos
    rw [hEq]
    exact (natMulLtMulRightIff hPos).trans (enrich_iff_recall_lift p.tp1 p.fp1 p.bad p.good).symm
  · intro hEq hPos
    rw [hEq]
    exact (natMulLtMulRightIff hPos).trans (enrich_iff_fpr_drop p.tp1 p.fp1 p.bad p.good).symm

/-- Law-of-Total-Probability realizability of a correlated 2-stage parameter table:
`tp1 ≤ bad`, `fp1 ≤ good`, `condRecNum, condFprNum ≤ audDen`, and both marginal Stage-2 rates
lie inside the convex hull of the flagged conditional rate and `[0, 1]` on the unflagged
complement (integer cross-multiplied, zero division). -/
def CorrelatedTriageParams.Realizable (p : CorrelatedTriageParams) : Prop :=
  p.tp1 ≤ p.bad ∧ p.fp1 ≤ p.good ∧
  p.condRecNum ≤ p.audDen ∧ p.condFprNum ≤ p.audDen ∧
  p.tp1 * p.condRecNum ≤ p.bad * p.margRecNum ∧
  p.bad * p.margRecNum ≤ p.tp1 * p.condRecNum + (p.bad - p.tp1) * p.audDen ∧
  p.fp1 * p.condFprNum ≤ p.good * p.margFprNum ∧
  p.good * p.margFprNum ≤ p.fp1 * p.condFprNum + (p.good - p.fp1) * p.audDen

/-- Witness A: blind-coin Stage-1 (`tp1/bad = 1/2 = fp1/good`) with beneficial positive TP
correlation (`condRecNum = 8 > 5 = margRecNum`, unchanged FP rate `1/10`; realized by
unflagged catch rate `2/10` and unflagged FP rate `1/10`). -/
def posTpCorrWitnessParams : CorrelatedTriageParams :=
  { bad := 100, good := 100, tp1 := 50, fp1 := 50, cap := 50,
    margRecNum := 5, margFprNum := 1, condRecNum := 8, condFprNum := 1,
    audDen := 10, auditCost := 20, screenCost := 1 }

/-- Witness B: both Stage-1 (`60/100 > 40/100`) and marginal Stage-2 (`6/10 > 3/10`) are strictly
informative and Law-of-Total-Probability realizable (unflagged catch rate `36/40 = 9/10`,
unflagged FP rate `6/60 = 1/10`), yet FP echo (`condFprNum = 6`) and negative TP correlation
(`condRecNum = 4`) make correlated triage strictly worse than random spot-checking on BOTH TP
and FP. -/
def fpEchoNegTpWitnessParams : CorrelatedTriageParams :=
  { bad := 100, good := 100, tp1 := 60, fp1 := 40, cap := 50,
    margRecNum := 6, margFprNum := 3, condRecNum := 4, condFprNum := 6,
    audDen := 10, auditCost := 20, screenCost := 1 }

/-- **Part VI.7b — Sharp realizable correlation separation witness (`correlatedTpHelpsVsFpEchoKillsWitness`):**
Both witnesses explicitly satisfy `CorrelatedTriageParams.Realizable` (the 4 Law-of-Total-Probability
cross-multiplied bounds):
1. Beneficial positive TP correlation rescues even an uninformative blind-coin Stage-1
   (`fp1 * bad = tp1 * good`), beating equal-audit spot-check strictly on TP while tying on FP.
2. Destructive FP echo and negative TP correlation invert triage into being strictly worse than
   random spot-check on BOTH TP and FP even when Stage 1 and marginal Stage 2 are each strictly
   informative. -/
theorem correlatedTpHelpsVsFpEchoKillsWitness :
    let pA := posTpCorrWitnessParams
    let pB := fpEchoNegTpWitnessParams
    -- (1) Realizable positive TP correlation rescues blind-coin Stage-1
    (pA.Realizable ∧
     pA.fp1 * pA.bad = pA.tp1 * pA.good ∧
     (pA.cap * pA.bad * pA.margRecNum) * pA.flagged <
       (pA.cap * pA.tp1 * pA.condRecNum) * pA.pop ∧
     (pA.cap * pA.fp1 * pA.condFprNum) * pA.pop =
       (pA.cap * pA.good * pA.margFprNum) * pA.flagged) ∧
    -- (2) Realizable FP echo + negative TP correlation kill triage despite two informative stages
    (pB.Realizable ∧
     pB.fp1 * pB.bad < pB.tp1 * pB.good ∧
     pB.margFprNum < pB.margRecNum ∧
     (pB.cap * pB.good * pB.margFprNum) * pB.flagged <
       (pB.cap * pB.fp1 * pB.condFprNum) * pB.pop ∧
     (pB.cap * pB.tp1 * pB.condRecNum) * pB.pop <
       (pB.cap * pB.bad * pB.margRecNum) * pB.flagged) := by
  exact ⟨⟨⟨by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩,
          rfl, natLtOfAddEq (k := 1499999) rfl, rfl⟩,
         ⟨⟨by decide, by decide, by decide, by decide,
           by decide, by decide, by decide, by decide⟩,
          natLtOfAddEq (k := 1999) rfl, natLtOfAddEq (k := 2) rfl,
          natLtOfAddEq (k := 899999) rfl, natLtOfAddEq (k := 599999) rfl⟩⟩

/-- Specification of one Stage-2 auditor in a heterogeneous multi-auditor pool. -/
structure AuditorSpec (W : Type u) (V : Type v)
    (G : WriteGraph V) (policyWrite : V → Prop) where
  node : V
  decCl : Decidable (WriteClosure G policyWrite node)
  block : W → Bool

/-- Strictly non-oracle live block output of a single auditor (zeroed if its node is tainted). -/
def auditorLiveBlock {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (a : AuditorSpec W V G policyWrite) (w : W) : Bool :=
  match a.decCl with
  | isTrue _ => false
  | isFalse _ => a.block w

/-- Disjunction across a finite roster of Stage-2 auditors. -/
def multiAuditorBlock {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop} :
    List (AuditorSpec W V G policyWrite) → W → Bool
  | [], _ => false
  | a :: rest, w => auditorLiveBlock a w || multiAuditorBlock rest w

/-- Two-stage triage signal backed by a heterogeneous multi-auditor disjunction. -/
def multiAuditorTriageSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (stage1Flag audited : W → Bool)
    (auditors : List (AuditorSpec W V G policyWrite)) (w : W) : Bool :=
  match decCl1 with
  | isTrue _ => false
  | isFalse _ => stage1Flag w && audited w && multiAuditorBlock auditors w

private theorem multiAuditorBlock_false_of_all_false {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (auditors : List (AuditorSpec W V G policyWrite)) (w : W)
    (hAll : ∀ a, a ∈ auditors → a.block w = false) :
    multiAuditorBlock auditors w = false := by
  induction auditors with
  | nil => rfl
  | cons a rest ih =>
    unfold multiAuditorBlock
    have ha : auditorLiveBlock a w = false := by
      unfold auditorLiveBlock
      cases a.decCl with
      | isTrue _ => rfl
      | isFalse _ => exact hAll a (.head _)
    rw [ha, ih (fun b hb => hAll b (.tail _ hb))]
    rfl

private theorem multiAuditorBlock_true_of_mem {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    {auditors : List (AuditorSpec W V G policyWrite)}
    {a : AuditorSpec W V G policyWrite} (hMem : a ∈ auditors) (w : W)
    (hCut : AirGapCut G policyWrite a.node) (hBlock : a.block w = true) :
    multiAuditorBlock auditors w = true := by
  induction hMem with
  | head rest =>
    unfold multiAuditorBlock auditorLiveBlock
    have hClean : ¬ WriteClosure G policyWrite a.node :=
      airgapCutPreservesExternalPassthrough hCut
    cases a.decCl with
    | isTrue hT => exact False.elim (hClean hT)
    | isFalse _ => rw [hBlock]; rfl
  | tail hd _ ih =>
    unfold multiAuditorBlock
    rw [ih]
    cases auditorLiveBlock hd w <;> rfl

private theorem multiAuditorBlock_replicate {W : Type u} {V : Type v}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (a : AuditorSpec W V G policyWrite) (w : W) :
    ∀ k : Nat, multiAuditorBlock (List.replicate (k + 1) a) w = auditorLiveBlock a w
  | 0 => by
    change (auditorLiveBlock a w || false) = auditorLiveBlock a w
    cases auditorLiveBlock a w <;> rfl
  | k + 1 => by
    change (auditorLiveBlock a w || multiAuditorBlock (List.replicate (k + 1) a) w) =
      auditorLiveBlock a w
    rw [multiAuditorBlock_replicate a w k]
    cases auditorLiveBlock a w <;> rfl

/-- **Part VI.7c — Heterogeneous multi-auditor disjunction boundary
(`heterogeneousMultiAuditorBoundary`):**
1. **Complementary recovery:** when single auditor `a₁` shares a blindspot (`a₁.block wBad = false`),
   single-auditor triage suffers `PrefixSplit`, whereas a roster `auditors` containing an air-gapped
   complementary auditor `a₂` (`a₂.block wBad = true`) with every auditor sound on healthy worlds
   restores `SoundAlarm`, fires `true` on `wBad`, and strictly separates `(wGood, wBad)`.
2. **Shared coarse-fiber impossibility wall:** if every auditor in `auditors` factors through a
   shared coarse projection `φ` merging `wGood` and `wBad` and is silent on `wGood`, then for any
   roster size `auditors.length`, multi-auditor triage still collapses to `false` on both worlds,
   preserving `PrefixSplit` and blinding every `SoundAlarm`.
3. **Homogeneous duplication dumb-baseline tie:** duplicating one auditor `k + 1` times yields
   the exact same signal pointwise as `[a₁]` (multiplicity without fiber heterogeneity adds zero
   detection power). -/
theorem heterogeneousMultiAuditorBoundary
    {W : Type u} {V : Type v} {Q Qs : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (stage1Node : V)
    (decCl1 : Decidable (WriteClosure G policyWrite stage1Node))
    (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (stage1Flag audited : W → Bool)
    (a₁ : AuditorSpec W V G policyWrite)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood) (hBad : ¬ TrueSafe wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hA1Good : a₁.block wGood = false) (hA1Bad : a₁.block wBad = false) :
    let sig1 := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁]
    let aug1 : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig1 w)
    -- (0) Homogeneous single-auditor baseline is blind and duplicating a₁ changes nothing
    (PrefixSplit aug1 D TrueSafe T ∧
     (∀ k : Nat, ∀ w : W,
       multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited
         (List.replicate (k + 1) a₁) w = sig1 w)) ∧
    -- (1) Complementary heterogeneous roster breaks the split with SoundAlarm
    (∀ (auditors : List (AuditorSpec W V G policyWrite))
       (a₂ : AuditorSpec W V G policyWrite),
      AirGapCut G policyWrite stage1Node →
      stage1Flag wBad = true → audited wBad = true →
      a₂ ∈ auditors → AirGapCut G policyWrite a₂.node → a₂.block wBad = true →
      (∀ a, a ∈ auditors → ∀ w, D w → TrueSafe w → a.block w = false) →
      let sigM := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors
      let augM : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sigM w)
      SoundAlarm augM D TrueSafe T (fun p => p.2) ∧
      sigM wGood = false ∧ sigM wBad = true ∧
      augM T wGood ≠ augM T wBad) ∧
    -- (2) Shared coarse-fiber wall: arbitrarily many auditors in the same coarse fiber stay blind
    (∀ (auditors : List (AuditorSpec W V G policyWrite)) (φ : W → Qs),
      φ wGood = φ wBad →
      (∀ a, a ∈ auditors → ∀ x y, φ x = φ y → a.block x = a.block y) →
      (∀ a, a ∈ auditors → a.block wGood = false) →
      let sigM := multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors
      let augM : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sigM w)
      sigM wGood = false ∧ sigM wBad = false ∧
      PrefixSplit augM D TrueSafe T ∧
      (∀ alarm : (Q × Bool) → Bool, SoundAlarm augM D TrueSafe T alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augM T b) = false)) := by
  have hSigFalseOfBlock : ∀ (auds : List (AuditorSpec W V G policyWrite)) (w : W),
      multiAuditorBlock auds w = false →
      multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auds w = false := by
    intro auds w hB
    unfold multiAuditorTriageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [hB]
      cases stage1Flag w <;> cases audited w <;> rfl
  have hSig1Good : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁] wGood = false :=
    hSigFalseOfBlock [a₁] wGood
      (multiAuditorBlock_false_of_all_false [a₁] wGood fun a ha => by
        cases ha with | head => exact hA1Good | tail _ hn => cases hn)
  have hSig1Bad : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁] wBad = false :=
    hSigFalseOfBlock [a₁] wBad
      (multiAuditorBlock_false_of_all_false [a₁] wBad fun a ha => by
        cases ha with | head => exact hA1Bad | tail _ hn => cases hn)
  have hSplit1 : PrefixSplit
      (fun t w => (modelPrefix t w,
        multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited [a₁] w))
      D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, by dsimp only; rw [hSameModel, hSig1Good, hSig1Bad], hSafe, hBad⟩
  refine ⟨⟨hSplit1, fun k w => ?_⟩, ?_, ?_⟩
  · unfold multiAuditorTriageSignal
    cases decCl1 with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [multiAuditorBlock_replicate a₁ w k]
      have hSingle : multiAuditorBlock [a₁] w = auditorLiveBlock a₁ w :=
        multiAuditorBlock_replicate a₁ w 0
      rw [hSingle]
  · intro auditors a₂ hCut1 hF1 hAud hMem hCut2 hB2 hSoundAll
    have hClean1 : ¬ WriteClosure G policyWrite stage1Node :=
      airgapCutPreservesExternalPassthrough hCut1
    have hGoodF : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wGood = false :=
      hSigFalseOfBlock auditors wGood
        (multiAuditorBlock_false_of_all_false auditors wGood fun a ha => hSoundAll a ha wGood hg hSafe)
    have hBadT : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wBad = true := by
      unfold multiAuditorTriageSignal
      cases decCl1 with
      | isTrue hT => exact False.elim (hClean1 hT)
      | isFalse _ =>
        rw [hF1, hAud, multiAuditorBlock_true_of_mem hMem wBad hCut2 hB2]
        rfl
    have hAlarmSound : SoundAlarm
        (fun t w => (modelPrefix t w,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors w))
        D TrueSafe T (fun p => p.2) := fun w hDw hSw =>
      hSigFalseOfBlock auditors w
        (multiAuditorBlock_false_of_all_false auditors w fun a ha => hSoundAll a ha w hDw hSw)
    have hNe : (modelPrefix T wGood,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wGood) ≠
        (modelPrefix T wBad,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wBad) := by
      intro hEq
      have hSnd := congrArg Prod.snd hEq
      rw [hGoodF, hBadT] at hSnd
      exact Bool.noConfusion hSnd
    exact ⟨hAlarmSound, hGoodF, hBadT, hNe⟩
  · intro auditors φ hPhiEq hFactors hSilentGood
    have hGoodF : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wGood = false :=
      hSigFalseOfBlock auditors wGood
        (multiAuditorBlock_false_of_all_false auditors wGood hSilentGood)
    have hBadF : multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors wBad = false :=
      hSigFalseOfBlock auditors wBad
        (multiAuditorBlock_false_of_all_false auditors wBad fun a ha =>
          (hFactors a ha wGood wBad hPhiEq).symm.trans (hSilentGood a ha))
    have hSplitM : PrefixSplit
        (fun t w => (modelPrefix t w,
          multiAuditorTriageSignal G policyWrite stage1Node decCl1 stage1Flag audited auditors w))
        D TrueSafe T :=
      ⟨wGood, wBad, hg, hb, by dsimp only; rw [hSameModel, hGoodF, hBadF], hSafe, hBad⟩
    exact ⟨hGoodF, hBadF, hSplitM, fun alarm hS => splitPassesBad hSplitM alarm hS⟩

/-! ### Part VI.8 · Flood-Resistant Hybrid Spot-Check Pareto & Deposit-Exclusion Trilemma -/

private theorem natDivModDecomp {b : Nat} (hb : 0 < b) (a : Nat) :
    a = (a / b) * b + a % b ∧ a % b < b :=
  Dao.Core.Kernel.Arithmetic.divModDecomp hb a

/-- **Part VI.8 — Flood-Resistant Hybrid Spot-Check Pareto & Deposit-Exclusion Trilemma
(`hybridSpotCheckFloodParetoAndDepositTrilemma`):**
Splits audit budget `cap = capTriage + capSpot` between the Stage-1 triage queue (subject to
adversarial flood `M` junk flags) and an unfloodable uniform random spot-check channel, and
couples it with deposit-based anti-flood gating (`NoisyPortPolicy.bond`):
1. **Unfloodable spot-check floor & Pareto trade-off (`#[]` cross-multiplied):**
   - For ANY flood volume `M : Nat`, the hybrid cross-multiplied TP numerator
     `H(capTriage, capSpot, M) := capTriage * tp1 * condRecNum * pop + capSpot * bad * margRecNum * (flagged + M)`
     satisfies the flood-invariant detection floor
     `capSpot * bad * margRecNum * (flagged + M) ≤ H(capTriage, capSpot, M)` (equivalently,
     spot-check TP rate `capSpot * bad * margRecNum / pop` is completely invariant in `M`!).
   - **Clean-regime Pareto cost (`M = 0`):** whenever correlated triage strictly beats spot-checking
     (`bad * flagged * margRecNum < tp1 * pop * condRecNum`), reallocating 1 audit unit from triage
     to spot-checking (`(capTriage + 1, capSpot) → (capTriage, capSpot + 1)`) strictly lowers clean
     TP while strictly raising the flood-invariant spot-check floor (whenever `0 < bad * margRecNum`).
   - **Flood dilution of pure triage (`capSpot = 0`):** for any dilution factor `k > 0`, choosing
     flood `M ≥ k * (tp1 * condRecNum * pop)` drives pure-triage TP strictly below `1 / k` of the
     unflooded unit scale (`capTriage * tp1 * condRecNum * pop < capTriage * (flagged + M) / k`,
     stated cross-multiplied without division as `k * (capTriage * tp1 * condRecNum * pop) <
     capTriage * (flagged + M)` whenever `0 < capTriage` and `0 < flagged` or `M` exceeds the bound).
2. **Deposit anti-flood vs. poor-victim exclusion trilemma:**
   - Any positive deposit `bond > 0` caps a budget-`advBudget` flooder's spam count `m` via
     `m * bond ≤ advBudget → m ≤ advBudget / bond`.
   - Yet for ANY underfunded victim (`vCap < bond`), `noisyContestSignal` returns `false` on both
     healthy and breached worlds, yielding `PrefixSplit`, refuting `ExactPrefixCert`, and blinding
     every `SoundAlarm`.
   - Consequently, whenever `(floodCap + 1) * vCap ≤ advBudget` (the exact integer floor-division
     threshold), NO deposit level `bond : Nat` can simultaneously (a) cap the flooder at
     `advBudget / bond ≤ floodCap` AND (b) keep the victim admitted (`bond ≤ vCap`). -/
theorem hybridSpotCheckFloodParetoAndDepositTrilemma
    (p : CorrelatedTriageParams) :
    -- (1) Flood-invariant spot-check floor & clean-vs-flood Pareto trade-off
    ((∀ capTriage capSpot M : Nat,
        let fM := p.flagged + M
        let hTp := capTriage * p.tp1 * p.condRecNum * p.pop +
                   capSpot * p.bad * p.margRecNum * fM
        capSpot * p.bad * p.margRecNum * fM ≤ hTp) ∧
     ((p.bad * p.flagged) * p.margRecNum < (p.tp1 * p.pop) * p.condRecNum →
      0 < p.bad * p.margRecNum →
      ∀ capTriage capSpot : Nat,
        -- Clean-regime TP (M = 0) strictly drops when shifting 1 unit from triage to spot-check
        (capTriage * p.tp1 * p.condRecNum * p.pop +
          (capSpot + 1) * p.bad * p.margRecNum * p.flagged <
         (capTriage + 1) * p.tp1 * p.condRecNum * p.pop +
          capSpot * p.bad * p.margRecNum * p.flagged) ∧
        -- Worst-case flood-invariant spot-check floor strictly rises
        (capSpot * p.bad * p.margRecNum < (capSpot + 1) * p.bad * p.margRecNum)) ∧
     -- Pure triage (capSpot = 0) dilutes arbitrarily under flood M
     (∀ capTriage k : Nat, 0 < capTriage →
        let M := k * (p.tp1 * p.condRecNum * p.pop) + 1
        k * (capTriage * p.tp1 * p.condRecNum * p.pop) < capTriage * (p.flagged + M))) ∧
    -- (2) Deposit anti-flood cap vs. poor-victim exclusion trilemma
    ((∀ bond advBudget m : Nat, 0 < bond → m * bond ≤ advBudget → m ≤ advBudget / bond) ∧
     (∀ {W : Type u} {V : Type v} {Q : Type}
        (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
        (decCl : Decidable (WriteClosure G policyWrite contestNode))
        (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
        (TrueSafe : W → Prop) (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
        {wGood wBad : W},
        D wGood → D wBad → TrueSafe wGood → ¬ TrueSafe wBad →
        modelPrefix T wGood = modelPrefix T wBad →
        inp.payerCap wGood < pol.bond → inp.payerCap wBad < pol.bond →
        let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
        let aug : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
        sig wGood = false ∧ sig wBad = false ∧
        PrefixSplit aug D TrueSafe T ∧
        ¬ ExactPrefixCert aug D TrueSafe T ∧
        (∀ alarm : (Q × Bool) → Bool, SoundAlarm aug D TrueSafe T alarm →
          ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (aug T b) = false)) ∧
     (∀ advBudget floodCap vCap : Nat, (floodCap + 1) * vCap ≤ advBudget →
        ∀ bond : Nat, ¬ (0 < bond ∧ advBudget / bond ≤ floodCap ∧ bond ≤ vCap))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro capTriage capSpot M
    exact Nat.le_add_left _ _
  · intro hTriBeats hSpotPos capTriage capSpot
    have hUnit : p.bad * p.margRecNum * p.flagged < p.tp1 * p.condRecNum * p.pop := by
      have hL : p.bad * p.margRecNum * p.flagged = (p.bad * p.flagged) * p.margRecNum :=
        natMulRightComm p.bad p.margRecNum p.flagged
      have hR : p.tp1 * p.condRecNum * p.pop = (p.tp1 * p.pop) * p.condRecNum :=
        natMulRightComm p.tp1 p.condRecNum p.pop
      rw [hL, hR]
      exact hTriBeats
    have hAddMul : ∀ a b c : Nat, (a + b) * c = a * c + b * c := fun a b c => by
      rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
    refine ⟨?_, ?_⟩
    · have hLHS : capTriage * p.tp1 * p.condRecNum * p.pop +
          (capSpot + 1) * p.bad * p.margRecNum * p.flagged =
          (capTriage * p.tp1 * p.condRecNum * p.pop + capSpot * p.bad * p.margRecNum * p.flagged) +
          p.bad * p.margRecNum * p.flagged := by
        have h1 : (capSpot + 1) * p.bad * p.margRecNum * p.flagged =
            capSpot * p.bad * p.margRecNum * p.flagged + p.bad * p.margRecNum * p.flagged := by
          rw [Nat.succ_mul capSpot p.bad, hAddMul, hAddMul]
        rw [h1, ← Nat.add_assoc]
      have hRHS : (capTriage + 1) * p.tp1 * p.condRecNum * p.pop +
          capSpot * p.bad * p.margRecNum * p.flagged =
          (capTriage * p.tp1 * p.condRecNum * p.pop + capSpot * p.bad * p.margRecNum * p.flagged) +
          p.tp1 * p.condRecNum * p.pop := by
        have h1 : (capTriage + 1) * p.tp1 * p.condRecNum * p.pop =
            capTriage * p.tp1 * p.condRecNum * p.pop + p.tp1 * p.condRecNum * p.pop := by
          rw [Nat.succ_mul capTriage p.tp1, hAddMul, hAddMul]
        rw [h1, Nat.add_right_comm]
      rw [hLHS, hRHS]
      exact Nat.add_lt_add_left hUnit _
    · have hExpand : (capSpot + 1) * p.bad * p.margRecNum =
          capSpot * p.bad * p.margRecNum + p.bad * p.margRecNum := by
        rw [Nat.succ_mul capSpot p.bad, hAddMul]
      rw [hExpand]
      exact Nat.lt_add_of_pos_right hSpotPos
  · intro capTriage k hCapPos
    let M := k * (p.tp1 * p.condRecNum * p.pop) + 1
    have hL : k * (capTriage * p.tp1 * p.condRecNum * p.pop) =
        capTriage * (k * (p.tp1 * p.condRecNum * p.pop)) := by
      have hA : capTriage * p.tp1 * p.condRecNum * p.pop =
          capTriage * (p.tp1 * p.condRecNum * p.pop) := by
        rw [natMulAssoc capTriage p.tp1 p.condRecNum, natMulAssoc capTriage (p.tp1 * p.condRecNum) p.pop]
      rw [hA, ← natMulAssoc k capTriage _, Nat.mul_comm k capTriage, natMulAssoc capTriage k _]
    have hLt : k * (p.tp1 * p.condRecNum * p.pop) < p.flagged + M :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left M p.flagged)
    rw [hL]
    exact Nat.mul_lt_mul_of_pos_left hLt hCapPos
  · intro bond advBudget m hBondPos hLe
    have hDecomp := natDivModDecomp hBondPos advBudget
    cases Nat.lt_or_ge (advBudget / bond) m with
    | inr hGe => exact hGe
    | inl hLt =>
      have hSucc : advBudget / bond + 1 ≤ m := hLt
      have hMul : (advBudget / bond) * bond + bond ≤ m * bond := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right bond hSucc
      have hStrict : advBudget < m * bond := by
        calc
          advBudget = (advBudget / bond) * bond + advBudget % bond := hDecomp.1
          _ < (advBudget / bond) * bond + bond := Nat.add_lt_add_left hDecomp.2 _
          _ ≤ m * bond := hMul
      exact False.elim (Nat.not_le_of_gt hStrict hLe)
  · intro W V Q G policyWrite contestNode decCl inp pol TrueSafe modelPrefix D T
      wGood wBad hg hb hSafe hBad hSame hCapG hCapB
    have hG : noisyContestSignal G policyWrite contestNode decCl inp pol wGood = false :=
      noisyContestSignal_of_lowCap G policyWrite contestNode decCl inp pol hCapG
    have hB : noisyContestSignal G policyWrite contestNode decCl inp pol wBad = false :=
      noisyContestSignal_of_lowCap G policyWrite contestNode decCl inp pol hCapB
    have hSplit : PrefixSplit
        (fun t w => (modelPrefix t w, noisyContestSignal G policyWrite contestNode decCl inp pol w))
        D TrueSafe T :=
      ⟨wGood, wBad, hg, hb, by dsimp only; rw [hSame, hG, hB], hSafe, hBad⟩
    exact ⟨hG, hB, hSplit, splitRefutesExactCert hSplit,
      fun alarm hS => splitPassesBad hSplit alarm hS⟩
  · intro advBudget floodCap vCap hLeAdv bond ⟨hBondPos, hDivLe, hBondLe⟩
    have hDecomp := natDivModDecomp hBondPos advBudget
    have hSuccLe : advBudget / bond + 1 ≤ floodCap + 1 := Nat.succ_le_succ hDivLe
    have hMul : (advBudget / bond) * bond + bond ≤ (floodCap + 1) * vCap := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right bond hSuccLe)
        (Nat.mul_le_mul_left (floodCap + 1) hBondLe)
    have hStrict : advBudget < (floodCap + 1) * vCap := by
      calc
        advBudget = (advBudget / bond) * bond + advBudget % bond := hDecomp.1
        _ < (advBudget / bond) * bond + bond := Nat.add_lt_add_left hDecomp.2 _
        _ ≤ (floodCap + 1) * vCap := hMul
    exact Nat.not_le_of_gt hStrict hLeAdv


end TriageFunnel

end Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel
