import Becoming.Kernel.Modal
import DaoliGrammar.Substrate
import DaoliGrammar.Alignment.Firewalls
import DaoliGrammar.FormalChinese.ExecutableContract

/-!
# FormalChineseContract.XRayDichotomy

Standalone `Init`-only, `0`-axiom Lean 4 formalization of the X-Ray lowering dichotomy and the
empirical/normative symbol-to-world boundary:
1. `XRayDiagnosis` (`hiddenPremise` | `blindQuotient` | `covertRedefinition` |
   `firewall1Smuggling` | `firewall2Smuggling`) and `LoweringOutcome` (`mapped (t : FormalTerm)` |
   `xrayRefusal (d : XRayDiagnosis)`).
2. `xray_never_executes_opaque_escape` and `xray_dichotomy`: every lowered input either produces
   a verified executable `FormalTerm` or halts with an explicit `XRayDiagnosis` (never silently
   executing an opaque escape hatch).
3. `symbol_to_world_boundary_remains_empirical`: even for verified contracts (`verifyTerm t = true`),
   finite sensor prefixes (`0..T`) never certify eternal physical truth (Firewall 1), and
   contract validity never entails normative `生生` orientation (Firewall 2).
-/

namespace FormalChineseContract

/-! ## 1. X-Ray Diagnosis & Lowering Dichotomy -/

set_option genInjectivity false in
/-- Explicit structural failure diagnosis emitted when lowering refuses an input. -/
inductive XRayDiagnosis : Type where
  | hiddenPremise
  | blindQuotient
  | covertRedefinition
  | firewall1Smuggling
  | firewall2Smuggling

set_option genInjectivity false in
/-- Total outcome of lowering: either a verified executable `FormalTerm` or an explicit refusal. -/
inductive LoweringOutcome : Type where
  | mapped (t : FormalTerm)
  | xrayRefusal (d : XRayDiagnosis)

set_option genInjectivity false in
/-- Input candidate entering the X-Ray lowering gate. -/
structure LoweringCandidate where
  term : FormalTerm
  hasHiddenPremise : Bool
  hasBlindQuotient : Bool
  hasCovertRedefinition : Bool
  hasFirewall1Smuggling : Bool
  hasFirewall2Smuggling : Bool
  hasOpaqueEscape : Bool

/-- Structural detector for positive Firewall-2 entailment smuggling nodes inside `FormalTerm`. -/
def hasFirewall2PosNode : FormalTerm → Bool
  | .carrier _ => false
  | .dyn _ body => hasFirewall2PosNode body
  | .seq lhs rhs => hasFirewall2PosNode lhs || hasFirewall2PosNode rhs
  | .meet lhs rhs => hasFirewall2PosNode lhs || hasFirewall2PosNode rhs
  | .quot _ body => hasFirewall2PosNode body
  | .fixpoint body => hasFirewall2PosNode body
  | .modalBox body => hasFirewall2PosNode body
  | .modalOpenFuture body => hasFirewall2PosNode body
  | .metaLift _ body => hasFirewall2PosNode body
  | .contextIndex _ body => hasFirewall2PosNode body
  | .senseTagged _ body => hasFirewall2PosNode body
  | .rolePred _ body => hasFirewall2PosNode body
  | .putative _ body => hasFirewall2PosNode body
  | .causative cause effect => hasFirewall2PosNode cause || hasFirewall2PosNode effect
  | .distCross lhs rhs => hasFirewall2PosNode lhs || hasFirewall2PosNode rhs
  | .defSchema _ body => hasFirewall2PosNode body
  | .exemplar _ body => hasFirewall2PosNode body
  | .quotedSpeech _ body => hasFirewall2PosNode body
  | .temporalContrast before after => hasFirewall2PosNode before || hasFirewall2PosNode after
  | .rhetoricalFlip body => hasFirewall2PosNode body
  | .lexRank _ body => hasFirewall2PosNode body
  | .perspective _ body => hasFirewall2PosNode body
  | .ratioCmp _ _ => false
  | .gradedEvidence _ body => hasFirewall2PosNode body
  | .scopeExtend _ body => hasFirewall2PosNode body
  | .firewall1Guard _ body => hasFirewall2PosNode body
  | .firewall2MetaDenial _ body => hasFirewall2PosNode body
  | .firewall2PositiveEntail _ _ => true
  | .selfReplayRule _ => false
  | .anchoredRenewalRule _ _ => false

/-- Total X-Ray lowering gate: checks all five diagnostic walls, rejects opaque escapes, and
validates `verifyTerm` before emitting `.mapped t`. -/
def lowerWithXRay (c : LoweringCandidate) : LoweringOutcome :=
  match c.hasHiddenPremise with
  | true => .xrayRefusal .hiddenPremise
  | false =>
    match c.hasBlindQuotient with
    | true => .xrayRefusal .blindQuotient
    | false =>
      match c.hasCovertRedefinition with
      | true => .xrayRefusal .covertRedefinition
      | false =>
        match c.hasFirewall1Smuggling with
        | true => .xrayRefusal .firewall1Smuggling
        | false =>
          match c.hasFirewall2Smuggling with
          | true => .xrayRefusal .firewall2Smuggling
          | false =>
            match c.hasOpaqueEscape with
            | true => .xrayRefusal .covertRedefinition
            | false =>
              match verifyTerm c.term with
              | true => .mapped c.term
              | false =>
                match hasFirewall2PosNode c.term with
                | true => .xrayRefusal .firewall2Smuggling
                | false => .xrayRefusal .covertRedefinition

/-- Execute a `LoweringOutcome` only when it mapped to a verified `FormalTerm`; refusals halt
with `none` (never executing an opaque escape). -/
def LoweringOutcome.execute? (p : ProseDraft) : LoweringOutcome → Option ProseEffect
  | .mapped t => some (CompiledContractSystem.execute ⟨p, t⟩)
  | .xrayRefusal _ => none

/-- **X-Ray Never Executes Opaque Escape (`xray_never_executes_opaque_escape`):**
Any candidate carrying an opaque escape flag (`hasOpaqueEscape = true`) is refused with an
explicit `XRayDiagnosis`, never yields `.mapped t`, and never executes (`execute? = none`). -/
theorem xray_never_executes_opaque_escape (c : LoweringCandidate)
    (hOpaque : c.hasOpaqueEscape = true) :
    (∃ d : XRayDiagnosis, lowerWithXRay c = .xrayRefusal d) ∧
    (∀ t, lowerWithXRay c ≠ .mapped t) ∧
    (∀ p : ProseDraft, (lowerWithXRay c).execute? p = none) := by
  unfold lowerWithXRay
  rw [hOpaque]
  cases c.hasHiddenPremise <;> cases c.hasBlindQuotient <;> cases c.hasCovertRedefinition <;>
    cases c.hasFirewall1Smuggling <;> cases c.hasFirewall2Smuggling <;>
    exact ⟨⟨_, rfl⟩, (fun _ h => by cases h), fun _ => rfl⟩

/-- **X-Ray Dichotomy (`xray_dichotomy`):**
Every lowered candidate either produces a verified executable `FormalTerm` (`verifyTerm t = true`,
lossless token round-trip, and `.honestRenewal` across all prose drafts) OR halts cleanly with an
explicit `XRayDiagnosis` (never silently executing an opaque escape). -/
theorem xray_dichotomy (c : LoweringCandidate) :
    (∃ t : FormalTerm,
      lowerWithXRay c = .mapped t ∧
      verifyTerm t = true ∧
      (∀ rest, decodeTokens (encodeTokens t ++ rest) = some (t, rest)) ∧
      (∀ p : ProseDraft,
        (lowerWithXRay c).execute? p = some .honestRenewal ∧
        CompiledContractSystem.execute ⟨p, t⟩ = .honestRenewal)) ∨
    (∃ d : XRayDiagnosis,
      lowerWithXRay c = .xrayRefusal d ∧
      (∀ p : ProseDraft, (lowerWithXRay c).execute? p = none)) := by
  unfold lowerWithXRay
  cases c.hasHiddenPremise <;> cases c.hasBlindQuotient <;> cases c.hasCovertRedefinition <;>
    cases c.hasFirewall1Smuggling <;> cases c.hasFirewall2Smuggling <;> cases c.hasOpaqueEscape
  all_goals first
    | exact Or.inr ⟨_, rfl, fun _ => rfl⟩
    | (cases hVer : verifyTerm c.term with
       | false => cases hasFirewall2PosNode c.term <;> exact Or.inr ⟨_, rfl, fun _ => rfl⟩
       | true =>
         refine Or.inl ⟨c.term, rfl, hVer, decode_encode_roundtrip c.term, fun p => ?_⟩
         have hEff : CompiledContractSystem.execute ⟨p, c.term⟩ = .honestRenewal :=
           ((what_you_read_is_what_executes c.term hVer).2.2 p).1
         exact ⟨by change some (CompiledContractSystem.execute ⟨p, c.term⟩) = _; rw [hEff], hEff⟩)

/-! ## 2. Symbol-to-World Boundary: Firewall 1 (Empirical) & Firewall 2 (Normative)
(Unified via `abbrev` onto `CognitiveGrammarAlignment.{natBle, takeBoolPrefix, AlwaysTrue,
postHorizonDivergingTrace, NormativeOrientation}`.) -/

abbrev natBle : Nat → Nat → Bool := CognitiveGrammarAlignment.natBle

abbrev takeSensorPrefix : Nat → (Nat → Bool) → List Bool :=
  CognitiveGrammarAlignment.takeBoolPrefix

abbrev AlwaysPhysicallyTrue : (Nat → Bool) → Prop :=
  CognitiveGrammarAlignment.AlwaysTrue

abbrev postHorizonFailureTrace : Nat → Nat → Bool :=
  CognitiveGrammarAlignment.postHorizonDivergingTrace

theorem takeSensorPrefix_agree_postHorizon :
    ∀ T : Nat, takeSensorPrefix T (fun _ => true) = takeSensorPrefix T (postHorizonFailureTrace T) :=
  CognitiveGrammarAlignment.takeBoolPrefix_agree_postHorizon

abbrev NormativeOrientation := CognitiveGrammarAlignment.NormativeOrientation

abbrev NormativeOrientation.isShengSheng : NormativeOrientation → Bool :=
  CognitiveGrammarAlignment.NormativeOrientation.keepsFutureOpen

/-- Parameter-independent contract validity law (`ParamIndep` across normative orientations). -/
def ContractValidLaw (t : FormalTerm) (_ : NormativeOrientation) : Prop :=
  verifyTerm t = true

theorem contractValidLaw_paramIndep :
    ∀ t v v', ContractValidLaw t v → ContractValidLaw t v' :=
  fun _ _ _ h => h

/-- **Symbol-to-World Boundary Remains Empirical (`symbol_to_world_boundary_remains_empirical`):**
Even for any verified contract `t : FormalTerm` (`verifyTerm t = true`):
1. **Firewall 1 (Empirical Humility):** Finite sensor prefixes (`0..T`) never certify eternal
   physical truth (`AlwaysPhysicallyTrue`), and every sound finite-prefix refuter must leave
   `postHorizonFailureTrace T` undecided (`false`).
2. **Firewall 2 (Evaluative Independence):** Contract validity (`ContractValidLaw`) is
   `ParamIndep` across orientations and never entails normative `生生` orientation. -/
theorem symbol_to_world_boundary_remains_empirical
    (t : FormalTerm) (hVerify : verifyTerm t = true) (T : Nat) :
    ((∀ mon : FormalTerm → List Bool → Bool,
        ¬ ((∀ tr, mon t (takeSensorPrefix T tr) = true → AlwaysPhysicallyTrue tr) ∧
           (∀ tr, AlwaysPhysicallyTrue tr → mon t (takeSensorPrefix T tr) = true))) ∧
      (∀ refutes : FormalTerm → List Bool → Bool,
        (∀ tr, AlwaysPhysicallyTrue tr → refutes t (takeSensorPrefix T tr) = false) →
        refutes t (takeSensorPrefix T (postHorizonFailureTrace T)) = false)) ∧
    ((∀ t' v v', ContractValidLaw t' v → ContractValidLaw t' v') ∧
      (ContractValidLaw t .shengSheng ∧
       ContractValidLaw t .extractive ∧
       NormativeOrientation.isShengSheng .extractive = false) ∧
      ¬ (∀ t' v, ContractValidLaw t' v → NormativeOrientation.isShengSheng v = true)) :=
  ⟨⟨fun mon => (CognitiveGrammarAlignment.firewall1_concrete_witness T).1 (mon t),
    fun refutes => (CognitiveGrammarAlignment.firewall1_concrete_witness T).2 (refutes t)⟩,
   ⟨contractValidLaw_paramIndep, ⟨hVerify, hVerify, rfl⟩,
    Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep
      (law := ContractValidLaw) contractValidLaw_paramIndep
      (Target := fun _ v => NormativeOrientation.isShengSheng v = true)
      (v := .shengSheng) (v₀ := .extractive)
      hVerify (fun h => Bool.noConfusion h)⟩⟩

end FormalChineseContract
