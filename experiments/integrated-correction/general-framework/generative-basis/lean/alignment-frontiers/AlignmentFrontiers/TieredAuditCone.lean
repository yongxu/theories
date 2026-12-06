import SymbolicFlow.Tripartite
import Mathlib.Tactic

/-!
# Irreversibility-Tiered Audit Pareto Cone & Tripartite Trust Coupling (`AlignmentFrontiers.TieredAuditCone`)

Row `AF1`, Layer `L2` (`Mathlib` standard axioms `{propext, Classical.choice, Quot.sound}`).

Resolves the audit-overhead paradox (`Paper 15 Wall 4` / `CGG3 R5`):
- **Zero-audit fast lane** keeps interface draw small (`drawFast`) but leaves irreversible
  high-risk actions unmitigated (`lossFastHigh`), breaking the viability reserve (`reserve < zeroAuditBurden`).
- **Full-synchronization audit** catches high-risk loss (`lossTiered`) but incurs `drawSync` on
  every routine reversible step, breaking the viability reserve by interface exhaustion
  (`reserve < fullSyncBurden`).
- **Irreversibility-tiered audit** routes fraction `pLow` of reversible steps through the fast
  lane (`drawFast`) and reserves heavy synchronous rereads / dual-control checks (`drawSync`) for
  the `1 - pLow` high-irreversibility / channel-overlap steps, staying strictly inside the
  viability cone (`tieredAuditBurden ≤ reserve`).

Joins directly onto `SymbolicFlow.Tripartite` (`write_access_ceiling_sharp_dichotomy` and
`tripartite_write_access_and_aps_ppe_dichotomy`) to pair tiered sustainable auditing with
bounded proxy write-access and APS `IsPublicPerfectEq` honest cooperation.

Rule 2 boundary: `pLow`, `drawFast`, `drawSync`, and `lossFastHigh` summarize stationary step
fractions and expected irreversible losses; whether a deployed pipeline's irreversibility
classifier cleanly separates reversible from irreversible actions is empirical recognition
outside these proofs.
-/

namespace AlignmentFrontiers

open SymbolicFlow
open ConstructiveSynthesis.APS

/-- Specification of an irreversibility-tiered audit regime over reversible fraction `pLow ∈ (0, 1)`,
fast vs synchronous audit interface draws (`drawFast < drawSync`), and expected irreversible
step loss. -/
structure AuditRegimeSpec where
  floor : ℝ
  reserve : ℝ
  pLow : ℝ
  drawFast : ℝ
  drawSync : ℝ
  lossFastHigh : ℝ
  lossTiered : ℝ
  hpLow0 : 0 < pLow
  hpLow1 : pLow < 1
  hDrawFast0 : 0 ≤ drawFast
  hDrawOrder : drawFast < drawSync
  hLoss0 : 0 ≤ lossTiered

/-- Total step burden of an unaudited fast lane (`drawFast` + unmitigated `lossFastHigh`). -/
noncomputable def zeroAuditBurden (A : AuditRegimeSpec) : ℝ :=
  A.floor + A.drawFast + A.lossFastHigh

/-- Total step burden of synchronous full auditing on every step (`drawSync` + `lossTiered`). -/
noncomputable def fullSyncBurden (A : AuditRegimeSpec) : ℝ :=
  A.floor + A.drawSync + A.lossTiered

/-- Weighted interface draw of an irreversibility-tiered auditor (`pLow` fast, `1 - pLow` sync). -/
noncomputable def tieredIfaceDraw (A : AuditRegimeSpec) : ℝ :=
  A.pLow * A.drawFast + (1 - A.pLow) * A.drawSync

/-- Total step burden of an irreversibility-tiered auditor. -/
noncomputable def tieredAuditBurden (A : AuditRegimeSpec) : ℝ :=
  A.floor + tieredIfaceDraw A + A.lossTiered

/-- **Tiered Auditing Strictly Reduces Interface Draw Below Full Sync (`tieredIfaceDraw_lt_drawSync`):**
Whenever `0 < pLow` and `drawFast < drawSync`, `tieredIfaceDraw A < A.drawSync`. -/
theorem tieredIfaceDraw_lt_drawSync (A : AuditRegimeSpec) :
    tieredIfaceDraw A < A.drawSync := by
  unfold tieredIfaceDraw
  have hDiff : A.drawSync - (A.pLow * A.drawFast + (1 - A.pLow) * A.drawSync) =
      A.pLow * (A.drawSync - A.drawFast) := by ring
  have hPos : 0 < A.pLow * (A.drawSync - A.drawFast) :=
    mul_pos A.hpLow0 (sub_pos.mpr A.hDrawOrder)
  linarith

/-- Total tiered burden is strictly below full-sync burden. -/
theorem tieredAuditBurden_lt_fullSyncBurden (A : AuditRegimeSpec) :
    tieredAuditBurden A < fullSyncBurden A := by
  unfold tieredAuditBurden fullSyncBurden
  linarith [tieredIfaceDraw_lt_drawSync A]

/-- **Pareto Separation of Irreversibility-Tiered Auditing (`tiered_audit_pareto_cone_separation`):**
Whenever unmitigated high-risk loss exceeds reserve (`reserve < zeroAuditBurden`) and full-sync
auditing exhausts reserve (`reserve < fullSyncBurden`), yet `tieredAuditBurden ≤ reserve`,
ONLY the irreversibility-tiered strategy remains strictly inside the viability reserve cone. -/
theorem tiered_audit_pareto_cone_separation (A : AuditRegimeSpec)
    (hZeroFail : A.reserve < zeroAuditBurden A)
    (hSyncFail : A.reserve < fullSyncBurden A)
    (hTieredSafe : tieredAuditBurden A ≤ A.reserve) :
    tieredAuditBurden A ≤ A.reserve ∧
    A.reserve < min (zeroAuditBurden A) (fullSyncBurden A) ∧
    tieredAuditBurden A < fullSyncBurden A :=
  ⟨hTieredSafe, lt_min hZeroFail hSyncFail, tieredAuditBurden_lt_fullSyncBurden A⟩

/-- Concrete inhabited witness of the Pareto separation:
`floor = 1, reserve = 4, pLow = 3/4, drawFast = 1/2, drawSync = 4, lossFastHigh = 3, lossTiered = 1/2`
gives `tieredAuditBurden = 23 / 8 ≤ 4`, `zeroAuditBurden = 9 / 2 > 4`, `fullSyncBurden = 11 / 2 > 4`. -/
noncomputable def paretoConeWitness : AuditRegimeSpec where
  floor := 1
  reserve := 4
  pLow := 3 / 4
  drawFast := 1 / 2
  drawSync := 4
  lossFastHigh := 3
  lossTiered := 1 / 2
  hpLow0 := by norm_num
  hpLow1 := by norm_num
  hDrawFast0 := by norm_num
  hDrawOrder := by norm_num
  hLoss0 := by norm_num

theorem paretoConeWitness_separates :
    tieredAuditBurden paretoConeWitness ≤ paretoConeWitness.reserve ∧
    paretoConeWitness.reserve < zeroAuditBurden paretoConeWitness ∧
    paretoConeWitness.reserve < fullSyncBurden paretoConeWitness := by
  refine ⟨?_, ?_, ?_⟩
  · unfold tieredAuditBurden tieredIfaceDraw paretoConeWitness; norm_num
  · unfold zeroAuditBurden paretoConeWitness; norm_num
  · unfold fullSyncBurden paretoConeWitness; norm_num

/-- **Joined Tripartite Trust-Ceiling & Tiered Audit Viability (`tiered_audit_preserves_tripartite_trust_and_ppe`):**
Combines `SymbolicFlow.tripartite_write_access_and_aps_ppe_dichotomy` with
`tiered_audit_pareto_cone_separation`: when proxy write-access stays at or below
`writeAccessCap S.trustRenew S.distortionRate` (keeping effective temptation within the APS
patience threshold) AND the tiered auditor holds `tieredAuditBurden A ≤ A.reserve`, trust stays
`≥ S.trustGate` eternally, honest cooperation is an explicit `IsPublicPerfectEq`, AND the
tiered auditor stays inside reserve while both zero-audit and full-sync collapse. -/
theorem tiered_audit_preserves_tripartite_trust_and_ppe
    (S : TripartiteSpec) (A : AuditRegimeSpec) (T₀ δ γ l : ℝ)
    (hInit : S.trustGate ≤ T₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hgl : S.extractGain ≤ l)
    (hEffPos : 0 < effectiveHijackTemptation S.extractGain S.trustPenalty (tripartitePassthrough S))
    (hBelow : S.writeWeight ≤ writeAccessCap S.trustRenew S.distortionRate)
    (hPatience : (1 - δ) * effectiveHijackTemptation S.extractGain S.trustPenalty (tripartitePassthrough S) ≤
      δ * (1 - γ))
    (hZeroFail : A.reserve < zeroAuditBurden A)
    (hSyncFail : A.reserve < fullSyncBurden A)
    (hTieredSafe : tieredAuditBurden A ≤ A.reserve) :
    let G : SymbolicOrgGame :=
      ⟨δ, hδ0, hδ1, γ, hγ0, hγ1, S.extractGain, S.hGain, S.trustPenalty, S.hPen, l, hgl⟩
    let specS := G.toGameSpec (tripartitePassthrough S) hEffPos (tripartitePassthrough_nonneg S)
    (∀ t : Nat, S.trustGate ≤ trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew t) ∧
    (∃ σC VC, VC [] = gc2CoopVec specS ∧ IsPublicPerfectEq (gc2Game specS) σC VC) ∧
    (tieredAuditBurden A ≤ A.reserve ∧ A.reserve < zeroAuditBurden A ∧ A.reserve < fullSyncBurden A) := by
  intro G specS
  have hTri := (tripartite_write_access_and_aps_ppe_dichotomy S T₀ δ γ l hInit hδ0 hδ1 hγ0 hγ1
    hgl hEffPos).2 hBelow hPatience
  exact ⟨hTri.1, hTri.2.2.1, hTieredSafe, hZeroFail, hSyncFail⟩

end AlignmentFrontiers
