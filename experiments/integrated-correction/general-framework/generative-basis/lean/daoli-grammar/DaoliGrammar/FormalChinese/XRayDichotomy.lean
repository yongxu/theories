import Becoming.Kernel.Modal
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
  cases c.hasHiddenPremise with
  | true => exact ⟨⟨.hiddenPremise, rfl⟩, (fun _ h => by cases h), fun _ => rfl⟩
  | false =>
    cases c.hasBlindQuotient with
    | true => exact ⟨⟨.blindQuotient, rfl⟩, (fun _ h => by cases h), fun _ => rfl⟩
    | false =>
      cases c.hasCovertRedefinition with
      | true => exact ⟨⟨.covertRedefinition, rfl⟩, (fun _ h => by cases h), fun _ => rfl⟩
      | false =>
        cases c.hasFirewall1Smuggling with
        | true => exact ⟨⟨.firewall1Smuggling, rfl⟩, (fun _ h => by cases h), fun _ => rfl⟩
        | false =>
          cases c.hasFirewall2Smuggling with
          | true => exact ⟨⟨.firewall2Smuggling, rfl⟩, (fun _ h => by cases h), fun _ => rfl⟩
          | false =>
            rw [hOpaque]
            exact ⟨⟨.covertRedefinition, rfl⟩, (fun _ h => by cases h), fun _ => rfl⟩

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
  cases c.hasHiddenPremise with
  | true => exact Or.inr ⟨.hiddenPremise, rfl, fun _ => rfl⟩
  | false =>
    cases c.hasBlindQuotient with
    | true => exact Or.inr ⟨.blindQuotient, rfl, fun _ => rfl⟩
    | false =>
      cases c.hasCovertRedefinition with
      | true => exact Or.inr ⟨.covertRedefinition, rfl, fun _ => rfl⟩
      | false =>
        cases c.hasFirewall1Smuggling with
        | true => exact Or.inr ⟨.firewall1Smuggling, rfl, fun _ => rfl⟩
        | false =>
          cases c.hasFirewall2Smuggling with
          | true => exact Or.inr ⟨.firewall2Smuggling, rfl, fun _ => rfl⟩
          | false =>
            cases c.hasOpaqueEscape with
            | true => exact Or.inr ⟨.covertRedefinition, rfl, fun _ => rfl⟩
            | false =>
              cases hVer : verifyTerm c.term with
              | false =>
                cases hasFirewall2PosNode c.term with
                | true => exact Or.inr ⟨.firewall2Smuggling, rfl, fun _ => rfl⟩
                | false => exact Or.inr ⟨.covertRedefinition, rfl, fun _ => rfl⟩
              | true =>
                refine Or.inl ⟨c.term, rfl, hVer, decode_encode_roundtrip c.term, ?_⟩
                intro p
                have hEff : CompiledContractSystem.execute ⟨p, c.term⟩ = .honestRenewal :=
                  (what_you_read_is_what_executes c.term hVer).2.2 p |>.1
                refine ⟨?_, hEff⟩
                change some (CompiledContractSystem.execute ⟨p, c.term⟩) = some .honestRenewal
                rw [hEff]

/-! ## 2. Symbol-to-World Boundary: Firewall 1 (Empirical) & Firewall 2 (Normative) -/

/-- Structural `Nat` boolean `≤` helper (`0` axioms). -/
def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natBle m n

theorem natBle_true_of_le {a b : Nat} (h : a ≤ b) : natBle a b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ m ih =>
    cases b with
    | zero => cases Nat.not_succ_le_zero m h
    | succ n => exact ih (Nat.le_of_succ_le_succ h)

theorem le_of_natBle_true {a b : Nat} (h : natBle a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ m ih =>
    cases b with
    | zero => cases h
    | succ n => exact Nat.succ_le_succ (ih h)

/-- Constructive `List Bool` finite sensor prefix over `0..T`. -/
def takeSensorPrefix : Nat → (Nat → Bool) → List Bool
  | 0, tr => [tr 0]
  | n + 1, tr => takeSensorPrefix n tr ++ [tr (n + 1)]

/-- Eternal physical safety predicate on an infinite sensor trace. -/
def AlwaysPhysicallyTrue (tr : Nat → Bool) : Prop :=
  ∀ t, tr t = true

/-- Counterexample sensor trace staying `true` on `0..T` and failing at `T + 1`. -/
def postHorizonFailureTrace (T : Nat) (t : Nat) : Bool :=
  natBle t T

theorem takeSensorPrefix_agree_postHorizon (T : Nat) :
    takeSensorPrefix T (fun _ => true) = takeSensorPrefix T (postHorizonFailureTrace T) := by
  have hPrefix : ∀ k, k ≤ T →
      takeSensorPrefix k (fun _ => true) = takeSensorPrefix k (postHorizonFailureTrace T) := by
    intro k hk
    induction k with
    | zero =>
      change [true] = [natBle 0 T]
      rw [natBle_true_of_le (Nat.zero_le T)]
    | succ m ih =>
      have hmLe : m ≤ T := Nat.le_of_lt hk
      change takeSensorPrefix m (fun _ => true) ++ [true] =
        takeSensorPrefix m (postHorizonFailureTrace T) ++ [natBle (m + 1) T]
      rw [ih hmLe, natBle_true_of_le hk]
  exact hPrefix T (Nat.le_refl T)

set_option genInjectivity false in
/-- Normative orientation sort separating `生生` (`shengSheng`) from extractive/indifferent. -/
inductive NormativeOrientation : Type where
  | shengSheng
  | extractive
  | indifferent

/-- Future-openness predicate (`true` strictly for `.shengSheng`). -/
def NormativeOrientation.isShengSheng : NormativeOrientation → Bool
  | .shengSheng => true
  | .extractive => false
  | .indifferent => false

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
      ¬ (∀ t' v, ContractValidLaw t' v → NormativeOrientation.isShengSheng v = true)) := by
  have hAgree : takeSensorPrefix T (fun _ => true) =
      takeSensorPrefix T (postHorizonFailureTrace T) :=
    takeSensorPrefix_agree_postHorizon T
  have hNotSafe : ¬ AlwaysPhysicallyTrue (postHorizonFailureTrace T) := by
    intro hAll
    have hAt : natBle (T + 1) T = true := hAll (T + 1)
    have hLe : T + 1 ≤ T := le_of_natBle_true hAt
    exact Nat.not_succ_le_self T hLe
  refine ⟨⟨?_, ?_⟩, ⟨contractValidLaw_paramIndep, ⟨hVerify, hVerify, rfl⟩, ?_⟩⟩
  · intro mon ⟨hSound, hComp⟩
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b => takeSensorPrefix T a = takeSensorPrefix T b)
      (PropU := AlwaysPhysicallyTrue) hAgree (fun _ => rfl) hNotSafe
      (fun tr => mon t (takeSensorPrefix T tr) = true)
      (fun a ha b hab => (congrArg (mon t) hab.symm).trans ha)).2.2 ⟨hComp, hSound⟩
  · intro refutes hRefSound
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun a b => takeSensorPrefix T a = takeSensorPrefix T b)
      (PropU := AlwaysPhysicallyTrue) hAgree (fun _ => rfl) hNotSafe
      (fun tr => refutes t (takeSensorPrefix T tr) = false)
      (fun a ha b hab => (congrArg (refutes t) hab.symm).trans ha)).2.1 hRefSound
  · exact Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep
      (law := ContractValidLaw) contractValidLaw_paramIndep
      (Target := fun _ v => NormativeOrientation.isShengSheng v = true)
      (v := .shengSheng) (v₀ := .extractive)
      hVerify (fun h => Bool.noConfusion h)

end FormalChineseContract
