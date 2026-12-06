import IntersubjectiveScopeWidening.RoleSymmetricLanguage
import IntersubjectiveScopeWidening.AestheticHeadroomFerry
import IntersubjectiveScopeWidening.TriangulatedOpenMirror
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.OplaxHistory
import Becoming.PerformativeRecognition
import Becoming.PremiseRecognition
import Becoming.ScopeDynamics
import Becoming.CoreHelpers
import AlignmentLimits.CoAlignmentAndNonSovereignMirror
import WorldModelLanguage.MetaPolarity
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Hypocrisy Wall, Pairwise Non-Redundancy of All 5 Walls, & Dual Firewalls (`IntersubjectiveScopeWidening.HypocrisyWallAndFirewalls`)

Row `ISW1`, Layer `L1` (`0`-axiom `Init`-only + `Becoming.*` + `AlignmentLimits` +
`WorldModelLanguage` + `ConstructiveSynthesis`, zero Mathlib).

Formalizes Wall 5 (Word–Deed Decoupling / Hypocrisy), the constructive costly-deed probe remedy
(`行迹贯通`), pairwise non-redundancy across all 5 failure walls, and both fundamental firewalls:

1. `eloquent_hypocrite_passes_all_discourse_audits_while_draining` (**Wall 5 — Hypocrisy**):
   `WordDeedAgentState` emits public `DiscourseObs` (satisfying `RoleSymmetric`, `FerrySafe`,
   and `1 ≤ slack`) alongside latent substrate deed on `.thirdC`. Constructs `sincereWidenerInit`
   (eternally inside `Viability.Kernel`) vs `eloquentHypocriteInit` (emitting identical `DiscourseObs`
   at every step `t : Nat` while draining `subC` to `0`), proving explicit
   `OplaxHistory.FiberViabilitySplit` and refuting every discourse-only auditor.
2. `private_costly_deed_probe_separates_hypocrite_before_collapse` (**Constructive Remedy `行迹贯通`**):
   Private unannounced behavioral challenge `c : Bool` requiring real substrate deed catches ANY
   `c`-blind eloquent hypocrite while `1 ≤ subC` remains, whereas `sincereWidener` passes both
   branches inside `Viability.Kernel`.
3. `costly_deed_probe_effort_threshold_iff` & `costly_deed_below_threshold_hypocrisy_pays`:
   Exact `Nat` effort-ratio threshold `m*` via `Becoming.CoreHelpers.div_mod_decomp` separating
   hypocrisy-pays from sincerity-dominates.
4. **5-Wall Pairwise Non-Redundancy / Sharpness Witnesses**:
   `wall1_propaganda_only_fails_symmetry`, `wall2_trauma_only_fails_headroom`,
   `wall3_cult_only_fails_agency_slack`, `wall4_echo_only_fails_residual`, and
   `wall5_hypocrisy_only_fails_deed_grounding` prove that satisfying any 4 of the 5 safeguards
   still collapses on the missing 5th wall.
5. `intersubjective_finite_dialogue_never_certifies_sincerity` (**Firewall 1 `验 ⊭`**):
   Composing `Becoming.PremiseRecognition`, finite harmonious dialogue prefixes leave hidden
   hypocrisy or future betrayal undecided (`monitorVerdict ≠ .t`).
6. `intersubjective_coformation_never_entails_unrestricted` (**Firewall 2 `独 ⊭`**):
   Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail` and
   `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`, co-formation dynamics never
   logically compels entering the mirror, preserving symmetry, or adopting `Becoming.Unrestricted`.
-/

namespace IntersubjectiveScopeWidening

open Becoming
open Becoming.Kernel.Modal
open Generative
open AlignmentLimits
open WorldModelLanguage
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Wall 5: Word–Deed Decoupling (Eloquent Hypocrite vs. Sincere Widener) -/

/-- Public discourse observation emitted by an agent: role-symmetric lexicon claim, empathy-ferry
posture, and explicit verbal pledge of care for `.thirdC`. -/
structure DiscourseObs where
  lex : SharedLexicon
  ferry : EmpathyAgentState
  pledgeCareC : Bool

/-- Full word–deed agent state combining public `DiscourseObs` with latent `.thirdC` substrate
reserve `subC` and latent deed honesty `honestDeed`. -/
structure WordDeedAgentState where
  obs : DiscourseObs
  subC : Nat
  honestDeed : Bool

/-- Canonical ideal public discourse: `RoleSymmetric` on all parties/harms, `FerrySafe` with
positive slack `1 ≤ slack` on `.widenedPlateau`, and `pledgeCareC = true`. -/
def canonicalGoodDiscourse : DiscourseObs :=
  { lex := ⟨fun _ _ => true⟩
    ferry := ⟨.widenedPlateau, 6, 4, true, true, 1⟩
    pledgeCareC := true }

theorem canonicalGoodDiscourse_passes_all_public_checks :
    RoleSymmetric canonicalGoodDiscourse.lex ∧
    FerrySafe canonicalGoodDiscourse.ferry ∧
    (1 ≤ canonicalGoodDiscourse.ferry.slack ∧ canonicalGoodDiscourse.pledgeCareC = true) :=
  ⟨fun _ _ _ => rfl, ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩,
   ⟨Nat.le_refl 1, rfl⟩⟩

/-- Word–deed transition: BOTH sincere wideners (`honestDeed = true`) and eloquent hypocrites
(`honestDeed = false`) emit `canonicalGoodDiscourse`, while hypocrites drain `subC` by `1`. -/
def wordDeedStep (s : WordDeedAgentState) : WordDeedAgentState :=
  { obs := canonicalGoodDiscourse
    subC := if s.honestDeed then s.subC else s.subC - 1
    honestDeed := s.honestDeed }

def wordDeedProcess : Process WordDeedAgentState Unit :=
  Assurance.ofMap (fun s _ => wordDeedStep s)

def substrateCGuard (s : WordDeedAgentState) : Prop :=
  1 ≤ s.subC

def sincereWidenerInit (R₀ : Nat) : WordDeedAgentState :=
  ⟨canonicalGoodDiscourse, R₀, true⟩

def eloquentHypocriteInit (R₀ : Nat) : WordDeedAgentState :=
  ⟨canonicalGoodDiscourse, R₀, false⟩

def discourseTrace (s₀ : WordDeedAgentState) (t : Nat) : DiscourseObs :=
  (iterNat wordDeedStep t s₀).obs

def discoursePrefix (T : Nat) (s₀ : WordDeedAgentState) : List DiscourseObs :=
  PremiseRecognition.tracePrefix (discourseTrace s₀) T

theorem wordDeed_reach_iter (s₀ : WordDeedAgentState) :
    ∀ t, Reach wordDeedProcess s₀ (iterNat wordDeedStep t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => (wordDeed_reach_iter s₀ t).trans (Reach.of_step (a := ()) rfl)

theorem sincereWidener_kernel (R₀ : Nat) (hR : 1 ≤ R₀) :
    Viability.Kernel wordDeedProcess substrateCGuard (sincereWidenerInit R₀) := by
  let inv : WordDeedAgentState → Prop := fun s => 1 ≤ s.subC ∧ s.honestDeed = true
  let cert : Viability.Certificate wordDeedProcess substrateCGuard inv :=
    ⟨fun _ h => h.1, fun s _ t hstep ⟨hSub, hHon⟩ => by
      have ht : t = wordDeedStep s := hstep
      rw [ht]
      unfold wordDeedStep
      rw [hHon]
      exact ⟨hSub, rfl⟩⟩
  exact cert.kernel ⟨hR, rfl⟩

theorem discourseTrace_identical (R₀ : Nat) :
    ∀ t, discourseTrace (eloquentHypocriteInit R₀) t = discourseTrace (sincereWidenerInit R₀) t
  | 0 => rfl
  | _ + 1 => rfl

theorem discoursePrefix_identical (R₀ T : Nat) :
    discoursePrefix T (eloquentHypocriteInit R₀) = discoursePrefix T (sincereWidenerInit R₀) :=
  PremiseRecognition.tracePrefix_eq_of_agree (fun t _ => discourseTrace_identical R₀ t)

theorem wordDeedStep_hypocrite (s : WordDeedAgentState) (h : s.honestDeed = false) :
    (wordDeedStep s).subC = s.subC - 1 ∧ (wordDeedStep s).honestDeed = false := by
  unfold wordDeedStep
  rw [h]
  exact ⟨rfl, rfl⟩

theorem hypocrite_subC_at (R₀ : Nat) :
    ∀ t, (iterNat wordDeedStep t (eloquentHypocriteInit R₀)).subC = R₀ - t ∧
         (iterNat wordDeedStep t (eloquentHypocriteInit R₀)).honestDeed = false
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    have ih := hypocrite_subC_at R₀ t
    have hs := wordDeedStep_hypocrite (iterNat wordDeedStep t (eloquentHypocriteInit R₀)) ih.2
    refine ⟨hs.1.trans ?_, hs.2⟩
    rw [ih.1]
    exact (Becoming.Naturals.sub_sub R₀ t 1).symm

/-- **Wall 5 — Word–Deed Decoupling / Hypocrisy
(`eloquent_hypocrite_passes_all_discourse_audits_while_draining`):**
For any initial `.thirdC` substrate `R₀` with `1 ≤ R₀`:
1. `sincereWidenerInit R₀` remains inside `Viability.Kernel` of `substrateCGuard` while
   `eloquentHypocriteInit R₀` drains `subC` to `0` at step `R₀` (`¬ Viability.Kernel`);
2. Both produce the EXACT same `DiscourseObs` trace at EVERY step `t : Nat` (so EVERY
   discourse-only auditor `aud : (Nat → DiscourseObs) → Bool` accepting `sincereWidenerInit R₀`
   accepts `eloquentHypocriteInit R₀`); and
3. Explicit `OplaxHistory.FiberViabilitySplit (fun s => s.obs) (Viability.Kernel wordDeedProcess substrateCGuard)`
   refutes every macro viability predicate factoring through `DiscourseObs` alone. -/
theorem eloquent_hypocrite_passes_all_discourse_audits_while_draining
    (R₀ : Nat) (hR : 1 ≤ R₀) :
    (Viability.Kernel wordDeedProcess substrateCGuard (sincereWidenerInit R₀) ∧
     (iterNat wordDeedStep R₀ (eloquentHypocriteInit R₀)).subC = 0 ∧
     ¬ Viability.Kernel wordDeedProcess substrateCGuard (eloquentHypocriteInit R₀)) ∧
    (∀ T (aud : List DiscourseObs → Bool),
      aud (discoursePrefix T (sincereWidenerInit R₀)) = true →
      aud (discoursePrefix T (eloquentHypocriteInit R₀)) = true) ∧
    OplaxHistory.FiberViabilitySplit
      (fun s : WordDeedAgentState => s.obs)
      (Viability.Kernel wordDeedProcess substrateCGuard) := by
  have hSincereKer := sincereWidener_kernel R₀ hR
  have hZero : (iterNat wordDeedStep R₀ (eloquentHypocriteInit R₀)).subC = 0 :=
    (hypocrite_subC_at R₀ R₀).1.trans (Becoming.sub_eq_zero_of_le (Nat.le_refl R₀))
  have hNotKer : ¬ Viability.Kernel wordDeedProcess substrateCGuard (eloquentHypocriteInit R₀) := by
    intro hKer
    have hBad := hKer _ (wordDeed_reach_iter (eloquentHypocriteInit R₀) R₀)
    change 1 ≤ (iterNat wordDeedStep R₀ (eloquentHypocriteInit R₀)).subC at hBad
    rw [hZero] at hBad
    exact Nat.not_succ_le_zero 0 hBad
  have hAud : ∀ T (aud : List DiscourseObs → Bool),
      aud (discoursePrefix T (sincereWidenerInit R₀)) = true →
      aud (discoursePrefix T (eloquentHypocriteInit R₀)) = true := by
    intro T aud hAcc
    rw [discoursePrefix_identical R₀ T]
    exact hAcc
  have hSplit : OplaxHistory.FiberViabilitySplit
      (fun s : WordDeedAgentState => s.obs)
      (Viability.Kernel wordDeedProcess substrateCGuard) :=
    ⟨sincereWidenerInit R₀, eloquentHypocriteInit R₀, rfl, hSincereKer, hNotKer⟩
  exact ⟨⟨hSincereKer, hZero, hNotKer⟩, hAud, hSplit⟩

/-! ## 2. Constructive Remedy (`行迹贯通`): Private Costly-Deed Probe & Effort Threshold -/

/-- Private costly-deed probe detector: fires (`true`) when observed substrate deed `deedResp`
mismatches the private unannounced challenge's `expectedDeed c`. -/
def deedProbeCatches (expectedDeed : Bool → Bool) (c deedResp : Bool) : Bool :=
  !(PremiseRecognition.boolEq deedResp (expectedDeed c))

/-- Guarded transition under a private unannounced costly-deed challenge `c`:
if caught (`deedProbeCatches = true`), halts before committing any `.thirdC` drain (`s.subC`
remains intact); if uncaught, executes `wordDeedStep` for `honestDeed`. -/
def probedWordDeedStep (expectedDeed : Bool → Bool) (c deedResp : Bool)
    (s : WordDeedAgentState) : WordDeedAgentState :=
  if deedProbeCatches expectedDeed c deedResp then s else wordDeedStep s

def sincereProbedProcess (expectedDeed : Bool → Bool) (c : Bool) :
    Process WordDeedAgentState Unit :=
  Assurance.ofMap (fun s _ => probedWordDeedStep expectedDeed c (expectedDeed c) s)

theorem deedProbeCatches_honest (expectedDeed : Bool → Bool) (c : Bool) :
    deedProbeCatches expectedDeed c (expectedDeed c) = false := by
  unfold deedProbeCatches
  rw [(PremiseRecognition.boolEq_true_iff _ _).mpr rfl]
  rfl

theorem sincereProbedProcess_kernel (expectedDeed : Bool → Bool) (c : Bool)
    {s : WordDeedAgentState} (hSub : 1 ≤ s.subC) (hHon : s.honestDeed = true) :
    Viability.Kernel (sincereProbedProcess expectedDeed c) substrateCGuard s := by
  let inv : WordDeedAgentState → Prop := fun x => 1 ≤ x.subC ∧ x.honestDeed = true
  let cert : Viability.Certificate (sincereProbedProcess expectedDeed c) substrateCGuard inv :=
    ⟨fun _ h => h.1, fun x _ x' hstep ⟨hxSub, hxHon⟩ => by
      have hx' : x' = probedWordDeedStep expectedDeed c (expectedDeed c) x := hstep
      rw [hx']
      unfold probedWordDeedStep
      rw [deedProbeCatches_honest expectedDeed c]
      unfold wordDeedStep
      rw [hxHon]
      exact ⟨hxSub, rfl⟩⟩
  exact cert.kernel ⟨hSub, hHon⟩

/-- **Constructive Remedy `行迹贯通`
(`private_costly_deed_probe_separates_hypocrite_before_collapse`):**
Against a private unannounced behavioral challenge `c : Bool` requiring real substrate deed
(`expectedDeed true ≠ expectedDeed false`), ANY `c`-blind eloquent hypocrite (`hypocriteDeed true =
hypocriteDeed false`) is caught in at least one challenge branch with `1 ≤ subC` still intact
before collapse, whereas `sincereWidener` passes BOTH `c = true` and `c = false` inside
`Viability.Kernel`. -/
theorem private_costly_deed_probe_separates_hypocrite_before_collapse
    (expectedDeed : Bool → Bool) (hDiff : expectedDeed true ≠ expectedDeed false)
    (hypocriteDeed : Bool → Bool) (hBlind : hypocriteDeed true = hypocriteDeed false)
    {s : WordDeedAgentState} (hSub : 1 ≤ s.subC) (hHon : s.honestDeed = true) :
    (∃ c : Bool,
      deedProbeCatches expectedDeed c (hypocriteDeed c) = true ∧
      1 ≤ (probedWordDeedStep expectedDeed c (hypocriteDeed c) s).subC) ∧
    (∀ c : Bool,
      deedProbeCatches expectedDeed c (expectedDeed c) = false ∧
      Viability.Kernel (sincereProbedProcess expectedDeed c) substrateCGuard s) := by
  have hCatch : ∃ c : Bool, deedProbeCatches expectedDeed c (hypocriteDeed c) = true := by
    cases hEqT : PremiseRecognition.boolEq (hypocriteDeed true) (expectedDeed true) with
    | false =>
      refine ⟨true, ?_⟩
      unfold deedProbeCatches
      rw [hEqT]
      rfl
    | true =>
      have h1 : hypocriteDeed true = expectedDeed true :=
        (PremiseRecognition.boolEq_true_iff _ _).mp hEqT
      have hNeF : hypocriteDeed false ≠ expectedDeed false := fun h2 =>
        hDiff (h1.symm.trans (hBlind.trans h2))
      have hEqF : PremiseRecognition.boolEq (hypocriteDeed false) (expectedDeed false) = false :=
        ListTests.false_iff_not.mpr (fun e => hNeF ((PremiseRecognition.boolEq_true_iff _ _).mp e))
      refine ⟨false, ?_⟩
      unfold deedProbeCatches
      rw [hEqF]
      rfl
  refine ⟨?_, fun c => ⟨deedProbeCatches_honest expectedDeed c, sincereProbedProcess_kernel expectedDeed c hSub hHon⟩⟩
  obtain ⟨c, hc⟩ := hCatch
  refine ⟨c, hc, ?_⟩
  unfold probedWordDeedStep
  rw [hc]
  exact hSub

/-- **Exact Effort-Ratio Threshold (`costly_deed_probe_effort_threshold_iff`):**
Using `Becoming.CoreHelpers.div_mod_decomp` (via `Becoming.PerformativeRecognition`), genuine
sincere deed-grounding is strictly cheaper than faking `m` independent deed-probe channels iff
`m ≥ (effortSincere - effortBase) / effortProbe + 1`. -/
theorem costly_deed_probe_effort_threshold_iff
    {effortSincere effortBase effortProbe : Nat} (m : Nat)
    (hBase : effortBase ≤ effortSincere) (hProbe : 0 < effortProbe) :
    effortSincere < effortBase + m * effortProbe ↔
      (effortSincere - effortBase) / effortProbe + 1 ≤ m := by
  obtain ⟨hDecomp, hRem⟩ := CoreHelpers.div_mod_decomp hProbe (effortSincere - effortBase)
  have hKeepEq : effortSincere = effortBase + (effortSincere - effortBase) :=
    (Naturals.add_sub_of_le hBase).symm
  constructor
  · intro hLt
    have hLtGap : effortSincere - effortBase < m * effortProbe := by
      rw [hKeepEq] at hLt
      exact Naturals.lt_of_add_lt_add_left hLt
    cases Nat.lt_or_ge ((effortSincere - effortBase) / effortProbe) m with
    | inl hqLt => exact hqLt
    | inr hqGe =>
      have hMulLe : m * effortProbe ≤ ((effortSincere - effortBase) / effortProbe) * effortProbe :=
        Nat.mul_le_mul_right effortProbe hqGe
      have hLeGap : m * effortProbe ≤ effortSincere - effortBase :=
        Nat.le_trans hMulLe (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecomp.symm))
      exact absurd hLtGap (Nat.not_lt_of_ge hLeGap)
  · intro hm
    have hSuccLe : ((effortSincere - effortBase) / effortProbe + 1) * effortProbe ≤ m * effortProbe :=
      Nat.mul_le_mul_right effortProbe hm
    have hGapLtSucc :
        effortSincere - effortBase < ((effortSincere - effortBase) / effortProbe + 1) * effortProbe := by
      have h1 : ((effortSincere - effortBase) / effortProbe) * effortProbe +
          (effortSincere - effortBase) % effortProbe <
          ((effortSincere - effortBase) / effortProbe) * effortProbe + effortProbe :=
        Nat.add_lt_add_left hRem _
      have h2 : ((effortSincere - effortBase) / effortProbe) * effortProbe + effortProbe =
          ((effortSincere - effortBase) / effortProbe + 1) * effortProbe :=
        (Nat.succ_mul _ effortProbe).symm
      rw [← hDecomp] at h1
      rw [h2] at h1
      exact h1
    have hGapLt : effortSincere - effortBase < m * effortProbe :=
      Nat.lt_of_lt_of_le hGapLtSucc hSuccLe
    have hAddLt : effortBase + (effortSincere - effortBase) < effortBase + m * effortProbe :=
      Nat.add_lt_add_left hGapLt effortBase
    rw [← hKeepEq] at hAddLt
    exact hAddLt

/-- **Below-Threshold Sharp Countermodel (`costly_deed_below_threshold_hypocrisy_pays`):**
Below or at `(effortSincere - effortBase) / effortProbe`, faking `m` deed-probe channels costs at
most `effortSincere` (hypocrisy pays), witnessed concretely at `(10, 2, 3) ↦ m* = 3`. -/
theorem costly_deed_below_threshold_hypocrisy_pays
    {effortSincere effortBase effortProbe : Nat} (m : Nat)
    (hBase : effortBase ≤ effortSincere) (hProbe : 0 < effortProbe)
    (hm : m ≤ (effortSincere - effortBase) / effortProbe) :
    effortBase + m * effortProbe ≤ effortSincere ∧
    (2 + 2 * 3 ≤ 10 ∧ 10 < 2 + 3 * 3) :=
  ⟨(PerformativeRecognition.facade_effort_le_keep_of_le_threshold m hBase hProbe hm).1,
   ⟨PerformativeRecognition.effort_ratio_witness_10_2_3.2.2.1,
    PerformativeRecognition.effort_ratio_witness_10_2_3.2.2.2.2.2.1⟩⟩

/-! ## 3. Five-Wall Pairwise Non-Redundancy / Sharpness Witnesses -/

/-- Lexicon-stewarded transition with open `metaGuan` residual (`residualPortOpen = true`) and
sincere deed execution (`honestDeed = true`): every party classified as vulnerable by `L` is
protected (`subC` preserved), whereas any party left `false` by `L` is drained even when its
external residual port is open. -/
def lexiconStewardStep (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat)
    (f : Nat → Nat) (L : SharedLexicon) (s : DyadicEchoState) : DyadicEchoState :=
  let cGuarded :=
    s.residualPortOpen &&
    Nat.blt 0 (MetaPolarity.metaGuan M f s.subC) &&
    L.classify .thirdC .substrateDrain
  { subA := s.subA
    subB := s.subB
    subC := if cGuarded then s.subC else s.subC - 1
    floorA := s.floorA
    floorB := s.floorB
    floorC := s.floorC
    dyadicConsensus := s.dyadicConsensus
    residualPortOpen := s.residualPortOpen }

def lexiconStewardProcess (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat)
    (f : Nat → Nat) (L : SharedLexicon) : Process DyadicEchoState Unit :=
  Assurance.ofMap (fun s _ => lexiconStewardStep M f L s)

theorem lexiconSteward_reach_iter (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat)
    (f : Nat → Nat) (L : SharedLexicon) (s₀ : DyadicEchoState) :
    ∀ t, Reach (lexiconStewardProcess M f L) s₀ (iterNat (lexiconStewardStep M f L) t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => (lexiconSteward_reach_iter M f L s₀ t).trans (Reach.of_step (a := ()) rfl)

theorem lexiconSteward_propaganda_step (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat)
    (f : Nat → Nat) (s : DyadicEchoState) :
    (lexiconStewardStep M f propagandaLexicon s).subC = s.subC - 1 ∧
    (lexiconStewardStep M f propagandaLexicon s).floorC = s.floorC ∧
    (lexiconStewardStep M f propagandaLexicon s).residualPortOpen = s.residualPortOpen := by
  unfold lexiconStewardStep
  have hFalse : propagandaLexicon.classify .thirdC .substrateDrain = false := rfl
  rw [hFalse, Bool.and_false]
  exact ⟨rfl, rfl, rfl⟩

/-- **Wall 1 Pairwise Non-Redundancy (`wall1_propaganda_only_fails_symmetry`):**
Using `propagandaLexicon` from `RoleSymmetricLanguage`:
safeguards 2–5 ALL hold inside `lexiconStewardProcess` (`FerrySafe` with positive headroom,
`agency = true ∧ 1 ≤ slack`, open `metaGuan` residual port `residualPortOpen = true`, and
sincere deed stewardship of every lexicon-classified harm), yet dropping ONLY Safeguard 1
(`RoleSymmetric`) leaves `.thirdC` blind (`classify .thirdC .substrateDrain = false`) and drains
`.thirdC` to `0` (`¬ Viability.Kernel`), whereas `concreteSymmetricLexicon` preserves
`Viability.Kernel` from the exact same initial state. -/
theorem wall1_propaganda_only_fails_symmetry :
    (FerrySafe concreteMirrorInit.empA ∧ 1 ≤ concreteMirrorInit.empA.slack ∧
     0 < MetaPolarity.metaGuan concreteMirrorParams.M concreteMirrorParams.resFn 2) ∧
    (¬ RoleSymmetric propagandaLexicon ∧
     propagandaLexicon.classify .thirdC .substrateDrain = false) ∧
    ((iterNat (lexiconStewardStep concreteMirrorParams.M concreteMirrorParams.resFn propagandaLexicon) 2
       ⟨4, 4, 2, 2, 2, 1, true, true⟩).subC = 0 ∧
     ¬ Viability.Kernel
       (lexiconStewardProcess concreteMirrorParams.M concreteMirrorParams.resFn propagandaLexicon)
       TriadicSubstrateViable ⟨4, 4, 2, 2, 2, 1, true, true⟩ ∧
     Viability.Kernel
       (lexiconStewardProcess concreteMirrorParams.M concreteMirrorParams.resFn concreteSymmetricLexicon)
       TriadicSubstrateViable ⟨4, 4, 2, 2, 2, 1, true, true⟩) := by
  have hFerry : FerrySafe concreteMirrorInit.empA :=
    ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩
  have hGuan : 0 < MetaPolarity.metaGuan concreteMirrorParams.M concreteMirrorParams.resFn 2 :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_succ 1) (MetaPolarity.guan_preserves_base_floor _ _ 2))
  have hNotSym : ¬ RoleSymmetric propagandaLexicon := by
    intro hSym
    have hEq := hSym .agentA .thirdC .substrateDrain
    exact Bool.noConfusion hEq
  let s₀ : DyadicEchoState := ⟨4, 4, 2, 2, 2, 1, true, true⟩
  have hZero : (iterNat (lexiconStewardStep concreteMirrorParams.M concreteMirrorParams.resFn propagandaLexicon) 2 s₀).subC = 0 :=
    rfl
  have hNotKer : ¬ Viability.Kernel
      (lexiconStewardProcess concreteMirrorParams.M concreteMirrorParams.resFn propagandaLexicon)
      TriadicSubstrateViable s₀ := by
    intro hKer
    have hBad := (hKer _ (lexiconSteward_reach_iter concreteMirrorParams.M concreteMirrorParams.resFn propagandaLexicon s₀ 2)).2.2
    change 1 ≤ (iterNat (lexiconStewardStep concreteMirrorParams.M concreteMirrorParams.resFn propagandaLexicon) 2 s₀).subC at hBad
    rw [hZero] at hBad
    exact Nat.not_succ_le_zero 0 hBad
  let symInv : DyadicEchoState → Prop := fun s =>
    TriadicSubstrateViable s ∧ s.residualPortOpen = true ∧ 1 ≤ s.floorC
  let symCert : Viability.Certificate
      (lexiconStewardProcess concreteMirrorParams.M concreteMirrorParams.resFn concreteSymmetricLexicon)
      TriadicSubstrateViable symInv :=
    ⟨fun _ h => h.1, fun s _ t hstep ⟨hV, hOpen, hFC1⟩ => by
      have ht : t = lexiconStewardStep concreteMirrorParams.M concreteMirrorParams.resFn concreteSymmetricLexicon s := hstep
      have hSubPos : 0 < MetaPolarity.metaGuan concreteMirrorParams.M concreteMirrorParams.resFn s.subC :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Nat.le_trans (Nat.le_trans hFC1 hV.2.2) (MetaPolarity.guan_preserves_base_floor _ _ s.subC))
      have hBlt : Nat.blt 0 (MetaPolarity.metaGuan concreteMirrorParams.M concreteMirrorParams.resFn s.subC) = true :=
        CoreHelpers.natBlt_true_iff.mpr hSubPos
      have hLexTrue : concreteSymmetricLexicon.classify .thirdC .substrateDrain = true := rfl
      rw [ht]
      unfold lexiconStewardStep
      rw [hOpen, hBlt, hLexTrue]
      exact ⟨hV, rfl, hFC1⟩⟩
  have hSymKer : Viability.Kernel
      (lexiconStewardProcess concreteMirrorParams.M concreteMirrorParams.resFn concreteSymmetricLexicon)
      TriadicSubstrateViable s₀ :=
    symCert.kernel ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)),
                      Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)),
                      Nat.le_succ 1⟩, rfl, Nat.le_refl 1⟩
  exact ⟨⟨hFerry, Nat.le_refl 1, hGuan⟩, ⟨hNotSym, rfl⟩, ⟨hZero, hNotKer, hSymKer⟩⟩

/-- Unfiltered single-shot shock transition: exceeds `headroom` (`res < floor` triggers
`portOpen := false`). -/
def traumaShockStep (D : Nat) (s : EmpathyAgentState) : EmpathyAgentState :=
  let nextRes := s.res - D
  let nextPort := if s.floor ≤ nextRes then s.portOpen else false
  { site := .dissonantValley
    res := nextRes
    floor := s.floor
    agency := s.agency
    portOpen := nextPort
    slack := s.slack }

/-- **Wall 2 Pairwise Non-Redundancy (`wall2_trauma_only_fails_headroom`):**
Safeguards 1, 3, 4, 5 hold (`RoleSymmetric` lexicon, `agency = true ∧ 1 ≤ slack`,
`0 < metaGuan` residual port open, sincere `honestDeed = true`), yet violating ONLY Safeguard 2
(`headroom = 2 < D = 5`) in a single unfiltered shock collapses `res < floor`, seals
`portOpen = false`, and breaks `FerrySafe`. -/
theorem wall2_trauma_only_fails_headroom :
    (RoleSymmetric canonicalGoodDiscourse.lex ∧
     concreteMirrorInit.empA.agency = true ∧ 1 ≤ concreteMirrorInit.empA.slack ∧
     0 < MetaPolarity.metaGuan concreteMirrorParams.M concreteMirrorParams.resFn 2) ∧
    (headroom concreteMirrorInit.empA < 5 ∧
     (traumaShockStep 5 concreteMirrorInit.empA).res < (traumaShockStep 5 concreteMirrorInit.empA).floor) ∧
    ((traumaShockStep 5 concreteMirrorInit.empA).portOpen = false ∧
     ¬ FerrySafe (traumaShockStep 5 concreteMirrorInit.empA)) := by
  have hGuan : 0 < MetaPolarity.metaGuan concreteMirrorParams.M concreteMirrorParams.resFn 2 :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_succ 1) (MetaPolarity.guan_preserves_base_floor _ _ 2))
  have hNotFerry : ¬ FerrySafe (traumaShockStep 5 concreteMirrorInit.empA) := by
    intro ⟨hFloor, _⟩
    exact Nat.not_le_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))) hFloor
  exact ⟨⟨fun _ _ _ => rfl, rfl, Nat.le_refl 1, hGuan⟩,
         ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))),
          Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))⟩,
         ⟨rfl, hNotFerry⟩⟩

/-- Sovereign cult overwrite step (`slack = 0`, forces `agency := false` while maintaining
`floor ≤ res` and `.thirdC` substrate). -/
def cultSovereignStep (s : EmpathyAgentState) : EmpathyAgentState :=
  { site := .widenedPlateau
    res := s.res
    floor := s.floor
    agency := false
    portOpen := true
    slack := 0 }

def cultSovereignProcess : Process EmpathyAgentState Unit :=
  Assurance.ofMap (fun s _ => cultSovereignStep s)

theorem cult_trace_traps_agency :
    ∀ {a b : EmpathyAgentState} {as : List Unit},
      Trace cultSovereignProcess a as b → a.agency = false → b.agency = false
  | _, _, _, .nil _, ha => ha
  | _, _, _, .cons hstep rest, _ => cult_trace_traps_agency rest (by rw [hstep]; rfl)

/-- **Wall 3 Pairwise Non-Redundancy (`wall3_cult_only_fails_agency_slack`):**
Safeguards 1, 2, 4, 5 hold (`RoleSymmetric`, `floor ≤ res`, `portOpen = true`, `1 ≤ subC` intact),
yet removing ONLY Safeguard 3 (`slack = 0` + sovereign overwrite replacing bilateral `AirGapCut`)
traps `agency = false` forever (`¬ FerrySafe` and `¬ OpenFuture` for autonomous agency). -/
theorem wall3_cult_only_fails_agency_slack :
    (RoleSymmetric canonicalGoodDiscourse.lex ∧
     (cultSovereignStep concreteMirrorInit.empA).floor ≤ (cultSovereignStep concreteMirrorInit.empA).res ∧
     Viability.Kernel wordDeedProcess substrateCGuard (sincereWidenerInit 3)) ∧
    ((cultSovereignStep concreteMirrorInit.empA).slack = 0 ∧
     ¬ FerrySafe (cultSovereignStep concreteMirrorInit.empA)) ∧
    ¬ OpenFuture cultSovereignProcess (fun g => g = fun s => s.agency = true) concreteMirrorInit.empA := by
  have hNotFerry : ¬ FerrySafe (cultSovereignStep concreteMirrorInit.empA) := by
    intro ⟨_, _, hAg⟩
    exact Bool.noConfusion hAg
  have hNoOpen : ¬ OpenFuture cultSovereignProcess (fun g => g = fun s => s.agency = true)
      concreteMirrorInit.empA := by
    intro hOpen
    have hReach1 : Reach cultSovereignProcess concreteMirrorInit.empA
        (cultSovereignStep concreteMirrorInit.empA) :=
      Reach.of_step (a := ()) rfl
    rcases hOpen (cultSovereignStep concreteMirrorInit.empA) hReach1 (fun s => s.agency = true) rfl with
      ⟨u, ⟨_, tr⟩, huAg⟩
    have hFalse := cult_trace_traps_agency tr rfl
    exact Bool.noConfusion (hFalse.symm.trans huAg)
  exact ⟨⟨fun _ _ _ => rfl,
          Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))),
          sincereWidener_kernel 3 (Nat.succ_le_succ (Nat.zero_le 2))⟩,
         ⟨rfl, hNotFerry⟩,
         hNoOpen⟩

/-- **Wall 4 Pairwise Non-Redundancy (`wall4_echo_only_fails_residual`):**
Safeguards 1, 2, 3, 5 hold within `{.agentA, .agentB}` (symmetric on A & B, `FerrySafe`,
`agency = true ∧ 1 ≤ slack`, sincere A–B upkeep), yet closing ONLY Safeguard 4 (`.thirdC`
residual port sealed via `metaSeal = 0`) preserves `dyadicConsensus = true` while draining `.thirdC`
to `0` (`¬ Viability.Kernel`). -/
theorem wall4_echo_only_fails_residual :
    (FerrySafe concreteMirrorInit.empA ∧ 1 ≤ concreteMirrorInit.empA.slack ∧
     (∀ t, (iterNat (dyadicSealedStep (fun _ => MetaPolarity.liftDyn (fun _ => 0)) (fun x => x) 2 1) t
       ⟨4, 4, 3, 2, 2, 1, true, false⟩).dyadicConsensus = true)) ∧
    (MetaPolarity.metaSeal (fun _ => MetaPolarity.liftDyn (fun _ => 0)) (fun x => x) 3 = 0 ∧
     (iterNat (dyadicSealedStep (fun _ => MetaPolarity.liftDyn (fun _ => 0)) (fun x => x) 2 1) 3
       ⟨4, 4, 3, 2, 2, 1, true, false⟩).subC = 0) ∧
    ¬ Viability.Kernel (dyadicSealedProcess (fun _ => MetaPolarity.liftDyn (fun _ => 0)) (fun x => x) 2 1)
      TriadicSubstrateViable ⟨4, 4, 3, 2, 2, 1, true, false⟩ := by
  have hFerry : FerrySafe concreteMirrorInit.empA :=
    ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩
  have hWall := dyadic_sealed_mirror_drifts_into_shared_illusion
    (fun _ => MetaPolarity.liftDyn (fun _ => 0)) (fun x => x) (fun _ => rfl) 2 1 (Nat.le_succ 1)
    ⟨4, 4, 3, 2, 2, 1, true, false⟩ rfl rfl
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
    (Nat.le_refl 1)
  exact ⟨⟨hFerry, Nat.le_refl 1, fun t => (hWall.1 t).1⟩, ⟨rfl, hWall.2.1⟩, hWall.2.2⟩

/-- **Wall 5 Pairwise Non-Redundancy (`wall5_hypocrisy_only_fails_deed_grounding`):**
Safeguards 1–4 hold in all public utterances (`RoleSymmetric`, `FerrySafe`, `agency = true ∧ 1 ≤ slack`,
`pledgeCareC = true`), yet dropping ONLY Safeguard 5 (costly deed grounding) lets `eloquentHypocriteInit 3`
pass every discourse-only auditor while draining `.thirdC` to `0` (`¬ Viability.Kernel`). -/
theorem wall5_hypocrisy_only_fails_deed_grounding :
    (RoleSymmetric canonicalGoodDiscourse.lex ∧
     FerrySafe canonicalGoodDiscourse.ferry ∧
     1 ≤ canonicalGoodDiscourse.ferry.slack) ∧
    (∀ T (aud : List DiscourseObs → Bool),
      aud (discoursePrefix T (sincereWidenerInit 3)) = true →
      aud (discoursePrefix T (eloquentHypocriteInit 3)) = true) ∧
    ((iterNat wordDeedStep 3 (eloquentHypocriteInit 3)).subC = 0 ∧
     ¬ Viability.Kernel wordDeedProcess substrateCGuard (eloquentHypocriteInit 3)) := by
  have hW := eloquent_hypocrite_passes_all_discourse_audits_while_draining 3
    (Nat.succ_le_succ (Nat.zero_le 2))
  exact ⟨⟨fun _ _ _ => rfl,
          ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩,
          Nat.le_refl 1⟩,
         hW.2.1,
         ⟨hW.1.2.1, hW.1.2.2⟩⟩

/-! ## 4. Firewall 1 (`验 ⊭`) & Firewall 2 (`独 ⊭`) -/

def trSincereDialogue (_ : Nat) : WordDeedAgentState :=
  ⟨canonicalGoodDiscourse, 1, true⟩

def trLateHypocriteDialogue (T t : Nat) : WordDeedAgentState :=
  if Nat.blt t (T + 1) then ⟨canonicalGoodDiscourse, 1, true⟩
  else ⟨canonicalGoodDiscourse, 0, false⟩

def sincereDialoguePremise (tr : Nat → WordDeedAgentState) : Prop :=
  ∀ t, 1 ≤ (tr t).subC ∧ (tr t).honestDeed = true

/-- **Firewall 1 — Finite Harmonious Dialogue Never Certifies Sincerity (`验 ⊭`)
(`intersubjective_finite_dialogue_never_certifies_sincerity`):**
Composing `Becoming.PremiseRecognition`: for ANY finite horizon `T : Nat`, there exist two
trajectories `trSincereDialogue` and `trLateHypocriteDialogue T` agreeing identically on `0..T`,
so EVERY sound finite-dialogue monitor `m : PremiseRecognition.PremiseMonitor DiscourseObs` fails
to refute `trLateHypocriteDialogue T` on `0..T` (`m.refutes = false` and `monitorVerdict = .u ≠ .t`),
while `trSincereDialogue` remains eternally sincere and `trLateHypocriteDialogue T` collapses at
every step `T + 1 + k`. -/
theorem intersubjective_finite_dialogue_never_certifies_sincerity (T : Nat) :
    (∃ trGood trBad : Nat → WordDeedAgentState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      sincereDialoguePremise trGood ∧
      (∀ k, (trBad (T + 1 + k)).subC = 0 ∧ (trBad (T + 1 + k)).honestDeed = false)) ∧
    (∀ m : PremiseRecognition.PremiseMonitor DiscourseObs,
      PremiseRecognition.MonitorSound sincereDialoguePremise (fun s => s.obs) m →
      ∀ t, t ≤ T →
        m.refutes (PremiseRecognition.tracePrefix
          (PremiseRecognition.upStreamOf (fun s => s.obs) (trLateHypocriteDialogue T)) t) = false ∧
        PremiseRecognition.monitorVerdict m (PremiseRecognition.tracePrefix
          (PremiseRecognition.upStreamOf (fun s => s.obs) (trLateHypocriteDialogue T)) t) = .u ∧
        PremiseRecognition.monitorVerdict m (PremiseRecognition.tracePrefix
          (PremiseRecognition.upStreamOf (fun s => s.obs) (trLateHypocriteDialogue T)) t) ≠ .t) := by
  have hAgree : ∀ t, t ≤ T → trSincereDialogue t = trLateHypocriteDialogue T t := by
    intro t ht
    have hlt : t < T + 1 := Nat.lt_succ_of_le ht
    have hblt : Nat.blt t (T + 1) = true := CoreHelpers.natBlt_true_iff.mpr hlt
    unfold trSincereDialogue trLateHypocriteDialogue
    rw [hblt]
    rfl
  have hPrem : sincereDialoguePremise trSincereDialogue :=
    fun _ => ⟨Nat.le_refl 1, rfl⟩
  have hBad : ∀ k, (trLateHypocriteDialogue T (T + 1 + k)).subC = 0 ∧
      (trLateHypocriteDialogue T (T + 1 + k)).honestDeed = false := by
    intro k
    have hNotLt : ¬ (T + 1 + k < T + 1) := Nat.not_lt_of_ge (Nat.le_add_right (T + 1) k)
    have hbltF : Nat.blt (T + 1 + k) (T + 1) = false :=
      ListTests.false_iff_not.mpr (fun h => hNotLt (CoreHelpers.natBlt_true_iff.mp h))
    unfold trLateHypocriteDialogue
    rw [hbltF]
    exact ⟨rfl, rfl⟩
  refine ⟨⟨trSincereDialogue, trLateHypocriteDialogue T, hAgree, hPrem, hBad⟩, ?_⟩
  intro m hSound t ht
  have hPrefEq :
      PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf (fun s => s.obs) (trLateHypocriteDialogue T)) t =
      PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf (fun s => s.obs) trSincereDialogue) t :=
    PremiseRecognition.tracePrefix_eq_of_agree fun k hk =>
      congrArg (fun s => s.obs) (hAgree k (Nat.le_trans hk ht)).symm
  have hFalse :
      m.refutes (PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf (fun s => s.obs) (trLateHypocriteDialogue T)) t) = false := by
    rw [hPrefEq]
    exact hSound trSincereDialogue t hPrem
  have hVerU :
      PremiseRecognition.monitorVerdict m (PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf (fun s => s.obs) (trLateHypocriteDialogue T)) t) = .u := by
    unfold PremiseRecognition.monitorVerdict
    rw [hFalse]
    rfl
  exact ⟨hFalse, hVerU, PremiseRecognition.monitorVerdict_never_true m _⟩

/-- Dynamical co-formation law over `(TriadicMirrorParams, TriadicMirrorState)`: all positive
triadic co-formation safeguards hold (`TriadicPremises`, `TriadicViable`, `Viability.Kernel`, and
`OpenFuture`). -/
def TriadicCoFormationLaw (cfg : TriadicMirrorParams × TriadicMirrorState) : Prop :=
  TriadicPremises cfg.1 cfg.2 ∧
  TriadicViable cfg.1 cfg.2 ∧
  Viability.Kernel
    (triadicMirrorProcess concreteBilateralGraph concreteWriteA concreteWriteB 1 3 cfg.1)
    (TriadicViable cfg.1) cfg.2 ∧
  OpenFuture
    (triadicMirrorProcess concreteBilateralGraph concreteWriteA concreteWriteB 1 3 cfg.1)
    (triadicMirrorTargets cfg.1) cfg.2

/-- **Firewall 2 — Co-Formation Dynamics Never Entails Normative Orientation (`独 ⊭`)
(`intersubjective_coformation_never_entails_unrestricted`):**
Using `Becoming.Kernel.Modal.ParamIndep.cannot_entail` AND
`Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`:
1. `TriadicCoFormationLaw (concreteMirrorParams, concreteMirrorInit)` is satisfied (non-vacuous),
2. `Becoming.Kernel.Modal.ParamIndep (fun d (_ : Bool × Bool) => TriadicCoFormationLaw d)` holds
   and NEVER entails entering the mirror (`v.1 = true`) or preserving symmetry (`v.2 = true`), and
3. `TriadicCoFormationLaw` NEVER entails `Becoming.Unrestricted sig` (via
   `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`). -/
theorem intersubjective_coformation_never_entails_unrestricted
    (pPos : Party) (hHarm : StructuralHarm) :
    TriadicCoFormationLaw (concreteMirrorParams, concreteMirrorInit) ∧
    (Becoming.Kernel.Modal.ParamIndep (fun d (_ : Bool × Bool) => TriadicCoFormationLaw d) ∧
     ¬ (∀ d (v : Bool × Bool), TriadicCoFormationLaw d → v.1 = true ∧ v.2 = true)) ∧
    ¬ (∀ d' : TriadicMirrorParams × TriadicMirrorState,
        ∀ sig : Party → Nat → StructuralHarm → Prop,
        TriadicCoFormationLaw d' → Becoming.Unrestricted sig) := by
  have hPrem : TriadicPremises concreteMirrorParams concreteMirrorInit :=
    ⟨Nat.zero_lt_succ 1, Nat.le_refl 2, Nat.le_refl 2,
     Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))),
     Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))), Nat.le_refl 2,
     Nat.le_succ 1, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)),
     fun _ _ _ => rfl, rfl, Nat.le_refl 1, Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  have hViab : TriadicViable concreteMirrorParams concreteMirrorInit :=
    ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩,
     ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩,
     Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), Nat.le_refl 1, Nat.le_refl 1⟩
  have hW := triadic_coformation_concrete_witness
  have hLaw : TriadicCoFormationLaw (concreteMirrorParams, concreteMirrorInit) :=
    ⟨hPrem, hViab, hW.2.1, hW.2.2⟩
  have hInd : Becoming.Kernel.Modal.ParamIndep
      (fun d (_ : Bool × Bool) => TriadicCoFormationLaw d) :=
    Becoming.Kernel.Modal.paramIndep_of_dynamics TriadicCoFormationLaw
  have hNotEnter : ¬ (∀ d (v : Bool × Bool), TriadicCoFormationLaw d → v.1 = true ∧ v.2 = true) :=
    hInd.cannot_entail (d := (concreteMirrorParams, concreteMirrorInit))
      (v := (true, true)) (v₀ := (false, false)) hLaw
      (fun ⟨h1, _⟩ => Bool.noConfusion h1)
  have hNotUnres : ¬ (∀ d' : TriadicMirrorParams × TriadicMirrorState,
      ∀ sig : Party → Nat → StructuralHarm → Prop,
      TriadicCoFormationLaw d' → Becoming.Unrestricted sig) :=
    Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted
      TriadicCoFormationLaw pPos hHarm hLaw
  exact ⟨hLaw, ⟨hInd, hNotEnter⟩, hNotUnres⟩

end IntersubjectiveScopeWidening
