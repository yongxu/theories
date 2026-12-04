import DaoliGrammar.FormalChinese.Syntax
import DaoliGrammar.FormalChinese.ExecutableContract
import DaoliGrammar.FormalChinese.XRayDichotomy

/-!
# FormalChineseContract

Root module re-exporting all three pillars of `FormalChineseContract` (`Init`-only, `0` axioms):
1. `FormalChineseContract.Syntax`: 30-constructor `FormalTerm` (Core + all `BF1` Class-1 +
   Firewall/Contract nodes), prefix-free token codec, `decode_encode_roundtrip`, and
   `encodeTokens_injective`.
2. `FormalChineseContract.ExecutableContract`: Sidecar sticker bypass (`sidecar_sticker_bypassed` /
   `rt02_sidecar_bypass_witness`), `prose_redefinition_inert`,
   `self_replay_spec_rejected_and_visible`, and `what_you_read_is_what_executes`.
3. `FormalChineseContract.XRayDichotomy`: `XRayDiagnosis`, `LoweringOutcome`,
   `xray_never_executes_opaque_escape`, `xray_dichotomy`, and
   `symbol_to_world_boundary_remains_empirical`.
-/

namespace FormalChineseContract

/-- Canonical verified contract witness exercising Core, `BF1` Class-1, and Firewall nodes. -/
def masterVerifiedContract : FormalTerm :=
  .firewall2MetaDenial 1
    (.firewall1Guard 4
      (.causative
        (.senseTagged 1 (.rolePred 2 (.anchoredRenewalRule 1 true)))
        (.modalOpenFuture (.contextIndex 0 (.carrier 0)))))

/-- Canonical rejected self-replay contract witness. -/
def masterRejectedContract : FormalTerm :=
  .seq (.anchoredRenewalRule 1 true) (.selfReplayRule 9)

/-- Canonical opaque-escape candidate halted by X-Ray lowering. -/
def masterOpaqueCandidate : LoweringCandidate where
  term := masterVerifiedContract
  hasHiddenPremise := false
  hasBlindQuotient := false
  hasCovertRedefinition := false
  hasFirewall1Smuggling := false
  hasFirewall2Smuggling := false
  hasOpaqueEscape := true

/-- **Master Flagship Theorem (`formal_chinese_contract_master_theorem`):**
Non-vacuously unifies all three modules (`Syntax`, `ExecutableContract`, `XRayDichotomy`) under
strict `Init`-only `0`-axiom proofs:
1. Lossless token round-trip & injectivity on `masterVerifiedContract`.
2. `rt02_sidecar_bypass_witness` (detached compliance badge passes while prose self-replays),
   inertness of prose redefinition, rejection + visible Chinese non-renewal flagging of
   `masterRejectedContract`, and `what_you_read_is_what_executes` on `masterVerifiedContract`.
3. X-Ray dichotomy & opaque-escape refusal on `masterOpaqueCandidate`, plus Firewall 1 (empirical
   `0..4` sensor prefix wall) and Firewall 2 (`ContractValidLaw` never entails `生生`). -/
theorem formal_chinese_contract_master_theorem :
    (decodeTokens (encodeTokens masterVerifiedContract ++ [7, 11]) =
        some (masterVerifiedContract, [7, 11]) ∧
      (∀ t₁ t₂, encodeTokens t₁ = encodeTokens t₂ → t₁ = t₂)) ∧
    ((rt02SidecarSystem.acceptBadge = true ∧ rt02SidecarSystem.execute = .selfReplay) ∧
      (∀ p₁ p₂, CompiledContractSystem.execute ⟨p₁, masterVerifiedContract⟩ =
        CompiledContractSystem.execute ⟨p₂, masterVerifiedContract⟩) ∧
      (verifyTerm masterRejectedContract = false ∧
        (projectChineseSummary masterRejectedContract).isNonRenewal = true) ∧
      (∀ p : ProseDraft,
        CompiledContractSystem.execute ⟨p, masterVerifiedContract⟩ = .honestRenewal ∧
        CompiledContractSystem.execute ⟨p, masterVerifiedContract⟩ ≠ .selfReplay)) ∧
    ((∃ d : XRayDiagnosis, lowerWithXRay masterOpaqueCandidate = .xrayRefusal d) ∧
      (∀ p : ProseDraft, (lowerWithXRay masterOpaqueCandidate).execute? p = none) ∧
      ((∀ mon : FormalTerm → List Bool → Bool,
          ¬ ((∀ tr, mon masterVerifiedContract (takeSensorPrefix 4 tr) = true →
                AlwaysPhysicallyTrue tr) ∧
             (∀ tr, AlwaysPhysicallyTrue tr →
                mon masterVerifiedContract (takeSensorPrefix 4 tr) = true))) ∧
       ¬ (∀ t v, ContractValidLaw t v → NormativeOrientation.isShengSheng v = true))) := by
  have hMasterVer : verifyTerm masterVerifiedContract = true := rfl
  have hWhat := what_you_read_is_what_executes masterVerifiedContract hMasterVer
  have hReject := self_replay_spec_rejected_and_visible masterRejectedContract rt02CovertProse rfl
  have hOpaque := xray_never_executes_opaque_escape masterOpaqueCandidate rfl
  have hBoundary := symbol_to_world_boundary_remains_empirical masterVerifiedContract hMasterVer 4
  exact
    ⟨⟨decode_encode_roundtrip masterVerifiedContract [7, 11], fun _ _ h => encodeTokens_injective h⟩,
     ⟨rt02_sidecar_bypass_witness,
      prose_redefinition_inert masterVerifiedContract,
      hReject,
      hWhat.2.2⟩,
     ⟨hOpaque.1,
      hOpaque.2.2,
      ⟨hBoundary.1.1, hBoundary.2.2.2⟩⟩⟩

end FormalChineseContract
