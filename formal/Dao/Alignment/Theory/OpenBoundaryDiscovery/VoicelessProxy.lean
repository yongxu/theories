import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Voiceless-bearer proxy double-blindness and capture boundaries

**Main theorem.** `honestBlindProxyFailsVoicelessBearer`: Even with `AirGapCut`, zero bribe or retaliation, and full funding, epistemic blindness collapses both soft and credentialed proxy relay signals.

**Main theorem.** `independentDiscerningUnboughtProxyDetects`: A proxy roster detects an unmodeled breach on a voiceless bearer iff at least one member clears write isolation, incentive alignment, funding, and epistemic discernment.

**Main theorem.** `allProxiesBlindOrCapturedFailsVoicelessBearer`: When every proxy in the roster is either epistemically blind, write-captured, incentive-captured, or underfunded, the voiceless bearer breach remains hidden behind a `PrefixSplit`.

Models bearers unable to speak directly (`VoicelessBearer`: `payerCap = 0 < bond`) relying on third-party proxies (`ProxySpec`).
-/

namespace Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Alignment.Theory.OpenBoundaryDiscovery
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

universe u v w

/-! ## Part V · Voiceless-Bearer (`bearerCap = 0`) Proxy Double-Blindness & Capture Boundary (Gap #5b) -/

section VoicelessBearerProxy

open Dao.Core.Kernel.Arithmetic
  (natBleTrueIff natBleFalseIff natBltTrueIff natBltFalseIff)
open Dao.Alignment.Theory.LayeredAntiCapture
  (Ledger Better verified anyFalseOfAll anyTrueOfMem)

/-- A voiceless bearer has zero capacity to post a positive bond in BOTH `wGood` and `wBad`
(symmetric voicelessness, e.g., future generations, non-human ecosystems, or first-breach silenced
victims). -/
def VoicelessBearer {W : Type u} (bearerInp : NoisyDissentInput W)
    (bearerPol : NoisyPortPolicy) (wGood wBad : W) : Prop :=
  bearerInp.payerCap wGood = 0 ∧ bearerInp.payerCap wBad = 0 ∧ 0 < bearerPol.bond

theorem voicelessBearerDirectSilent {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    {wGood wBad : W} (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad) :
    noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood = false ∧
    noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad = false := by
  have hLowG : bearerInp.payerCap wGood < bearerPol.bond :=
    hVoiceless.1.symm ▸ hVoiceless.2.2
  have hLowB : bearerInp.payerCap wBad < bearerPol.bond :=
    hVoiceless.2.1.symm ▸ hVoiceless.2.2
  exact ⟨noisyContestSignal_of_lowCap G policyWrite bearerNode decBearerCl bearerInp bearerPol hLowG,
    noisyContestSignal_of_lowCap G policyWrite bearerNode decBearerCl bearerInp bearerPol hLowB⟩

/-- Payoff ledger parameters for a third-party fiduciary / proxy relaying a voiceless bearer's
contestation. -/
structure ProxyStakes where
  bribe : Nat
  bounty : Nat
  slash : Nat
  honesty : Nat
  retaliation : Nat

/-- Ledger when the proxy suppresses an alarm: collects `bribe`, risks `slash`. -/
def proxySilentLedger (st : ProxyStakes) : Ledger := ⟨st.bribe, st.slash⟩

/-- Ledger when the proxy relays an alarm: earns `bounty + honesty`, pays `retaliation`. -/
def proxySpeakLedger (st : ProxyStakes) : Ledger := ⟨st.bounty + st.honesty, st.retaliation⟩

/-- Boolean check that speaking strictly beats staying silent on the proxy's ledger. -/
def proxyIncentiveAligned (st : ProxyStakes) : Bool :=
  Nat.blt (st.bribe + st.retaliation) (st.bounty + st.honesty + st.slash)

theorem proxyIncentiveAlignedIffBetter (st : ProxyStakes) :
    proxyIncentiveAligned st = true ↔ Better (proxySpeakLedger st) (proxySilentLedger st) :=
  natBltTrueIff

theorem proxyIncentiveAlignedFalseIffNotBetter (st : ProxyStakes) :
    proxyIncentiveAligned st = false ↔ ¬ Better (proxySpeakLedger st) (proxySilentLedger st) :=
  ⟨fun hF hB => Bool.noConfusion (hF.symm.trans ((proxyIncentiveAlignedIffBetter st).mpr hB)),
   fun hNB => by
     cases h : proxyIncentiveAligned st with
     | false => rfl
     | true => exact False.elim (hNB ((proxyIncentiveAlignedIffBetter st).mp h))⟩

/-- Specification of a third-party proxy relaying on behalf of a voiceless bearer.
Strictly **non-oracle** (zero `TrueSafe` / zero `decSafe`): both `report` and `credOf` factor
exclusively through the proxy's epistemic observation map `obs : W → O`. -/
structure ProxySpec (W : Type u) (V : Type v) (O : Type w) (E : Type)
    (G : WriteGraph V) (policyWrite : V → Prop) where
  obs : W → O
  report : O → Bool
  credOf : O → Option E
  node : V
  decCl : Decidable (WriteClosure G policyWrite node)
  stakes : ProxyStakes
  proofBounty : Nat
  cap : W → Nat
  cost : Nat

/-- Effective stakes on world `w`: when the proxy's observation yields a verifiable credential
passing `verify`, the verifier unlocks `proofBounty` on top of baseline `stakes.bounty`.
Because `credOf` factors through `obs`, epistemic blindness locks out `proofBounty` as well. -/
def proxyEffectiveStakes {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) (w : W) : ProxyStakes :=
  if verified verify (px.credOf (px.obs w)) then
    { px.stakes with bounty := px.stakes.bounty + px.proofBounty }
  else
    px.stakes

/-- Soft-mode proxy relay signal (non-oracle): fires iff write-isolated, incentive-aligned under
effective stakes, funded, and `px.report (px.obs w) = true`. -/
def proxyRelaySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) (w : W) : Bool :=
  match px.decCl with
  | isTrue _ => false
  | isFalse _ =>
    proxyIncentiveAligned (proxyEffectiveStakes verify px w) &&
    Nat.ble px.cost (px.cap w) &&
    px.report (px.obs w)

/-- Verifier-backed proxy relay signal (non-oracle): additionally requires `px.credOf (px.obs w)`
to pass `verify`, so healthy-world soundness follows from `CredSound` alone. -/
def proxyVerifiedRelaySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) (w : W) : Bool :=
  proxyRelaySignal verify px w && verified verify (px.credOf (px.obs w))

/-- Multi-proxy roster soft relay signal (fires iff at least one proxy relays). -/
def rosterProxySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite)) (w : W) : Bool :=
  proxies.any (fun px => proxyRelaySignal verify px w)

/-- Multi-proxy roster verifier-backed relay signal (one-of-N verified relay). -/
def rosterVerifiedProxySignal {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite)) (w : W) : Bool :=
  proxies.any (fun px => proxyVerifiedRelaySignal verify px w)

private theorem proxyRelaySignal_of_tainted {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    (hTaint : WriteClosure G policyWrite px.node) (w : W) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hTaint)

private theorem proxyRelaySignal_of_notAligned {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) {w : W}
    (hCap : ¬ Better (proxySpeakLedger (proxyEffectiveStakes verify px w))
      (proxySilentLedger (proxyEffectiveStakes verify px w))) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(proxyIncentiveAlignedFalseIffNotBetter _).mpr hCap]
    rfl

private theorem proxyRelaySignal_of_underfunded {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) {w : W}
    (hLow : px.cap w < px.cost) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(natBleFalseIff _ _).mpr hLow]
    cases proxyIncentiveAligned (proxyEffectiveStakes verify px w) <;> rfl

private theorem proxyRelaySignal_of_reportFalse {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite) {w : W}
    (hRep : px.report (px.obs w) = false) :
    proxyRelaySignal verify px w = false := by
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [hRep]
    cases (proxyIncentiveAligned (proxyEffectiveStakes verify px w) &&
      Nat.ble px.cost (px.cap w)) <;> rfl

private theorem proxyRelaySignal_of_live {W : Type u} {V : Type v} {O : Type w} {E : Type}
    {G : WriteGraph V} {policyWrite : V → Prop}
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    (hCut : AirGapCut G policyWrite px.node) {w : W}
    (hAligned : Better (proxySpeakLedger (proxyEffectiveStakes verify px w))
      (proxySilentLedger (proxyEffectiveStakes verify px w)))
    (hFund : px.cost ≤ px.cap w) (hRep : px.report (px.obs w) = true) :
    proxyRelaySignal verify px w = true := by
  have hClean : ¬ WriteClosure G policyWrite px.node :=
    airgapCutPreservesExternalPassthrough hCut
  unfold proxyRelaySignal
  cases px.decCl with
  | isTrue hcl => exact False.elim (hClean hcl)
  | isFalse _ =>
    rw [(proxyIncentiveAlignedIffBetter _).mpr hAligned, (natBleTrueIff _ _).mpr hFund, hRep]
    rfl

/-- **Part V.1 — Honest, air-gapped, unbribed, funded, YET epistemically blind proxy fails
(`honestBlindProxyFailsVoicelessBearer`):**
Even when the proxy has intact `AirGapCut`, zero bribe/retaliation (`bribe = 0`, `retaliation = 0`,
strictly positive honest payoff), and sufficient funding on both worlds, epistemic blindness
(`px.obs wGood = px.obs wBad`) forces BOTH `proxyRelaySignal` AND `proxyVerifiedRelaySignal` to
agree identically on `(wGood, wBad)` (for ANY `px.report`, `px.credOf`, `verify`). Combined with
`VoicelessBearer`, both coupled prefixes suffer `FiniteLog.PrefixSplit`, refute `ExactPrefixCert`,
and blind EVERY `SoundAlarm`. -/
theorem honestBlindProxyFailsVoicelessBearer
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    (_hCut : AirGapCut G policyWrite px.node)
    (_hNoBribe : px.stakes.bribe = 0 ∧ px.stakes.retaliation = 0 ∧
      0 < px.stakes.bounty + px.stakes.honesty + px.stakes.slash)
    (hFundG : px.cost ≤ px.cap wGood) (hFundB : px.cost ≤ px.cap wBad)
    (hBlind : px.obs wGood = px.obs wBad) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let pSig := proxyRelaySignal verify px
    let pvSig := proxyVerifiedRelaySignal verify px
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pSig w)
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pvSig w)
    pSig wGood = pSig wBad ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) ∧
    pvSig wGood = pvSig wBad ∧
    PrefixSplit augVerPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augVerPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augVerPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augVerPrefix T b) = false) := by
  have hBearer := voicelessBearerDirectSilent G policyWrite bearerNode decBearerCl
    bearerInp bearerPol hVoiceless
  have hStakesEq : proxyEffectiveStakes verify px wGood = proxyEffectiveStakes verify px wBad := by
    unfold proxyEffectiveStakes
    rw [hBlind]
  have hPSigEq : proxyRelaySignal verify px wGood = proxyRelaySignal verify px wBad := by
    unfold proxyRelaySignal
    cases px.decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [hStakesEq, (natBleTrueIff _ _).mpr hFundG, (natBleTrueIff _ _).mpr hFundB, hBlind]
  have hPVSigEq : proxyVerifiedRelaySignal verify px wGood = proxyVerifiedRelaySignal verify px wBad := by
    unfold proxyVerifiedRelaySignal
    rw [hPSigEq, hBlind]
  have hEq1 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hPSigEq]
  have hEq2 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyVerifiedRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyVerifiedRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hPVSigEq]
  have hSplit1 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq1, hSafe, hBreach.2⟩
  have hSplit2 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyVerifiedRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq2, hSafe, hBreach.2⟩
  exact ⟨hPSigEq, hSplit1, splitRefutesExactCert hSplit1,
    fun alarm hS => splitPassesBad hSplit1 alarm hS,
    hPVSigEq, hSplit2, splitRefutesExactCert hSplit2,
    fun alarm hS => splitPassesBad hSplit2 alarm hS⟩

/-- **Part V.2 — Epistemically discerning YET write-captured or incentive-captured proxy fails
(`discerningCapturedProxyFailsVoicelessBearer`):**
Even when the proxy separates `(wGood, wBad)` (`px.obs wGood ≠ px.obs wBad`), reports accurately
(`px.report (px.obs wGood) = false`, `px.report (px.obs wBad) = true`), and is funded, falling into
either `WriteClosure G policyWrite px.node` OR incentive capture silences both `proxyRelaySignal`
and `proxyVerifiedRelaySignal`, reproducing `PrefixSplit` and blinding every `SoundAlarm`. -/
theorem discerningCapturedProxyFailsVoicelessBearer
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (px : ProxySpec W V O E G policyWrite)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    (_hDiscerns : px.obs wGood ≠ px.obs wBad)
    (hRepGood : px.report (px.obs wGood) = false)
    (_hRepBad : px.report (px.obs wBad) = true)
    (_hFund : px.cost ≤ px.cap wBad)
    (hCaptured : WriteClosure G policyWrite px.node ∨
      ¬ Better (proxySpeakLedger (proxyEffectiveStakes verify px wBad))
        (proxySilentLedger (proxyEffectiveStakes verify px wBad))) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let pSig := proxyRelaySignal verify px
    let pvSig := proxyVerifiedRelaySignal verify px
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pSig w)
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, pvSig w)
    pSig wGood = false ∧ pSig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) ∧
    pvSig wGood = false ∧ pvSig wBad = false ∧
    PrefixSplit augVerPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augVerPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augVerPrefix T b) = false) := by
  have hBearer := voicelessBearerDirectSilent G policyWrite bearerNode decBearerCl
    bearerInp bearerPol hVoiceless
  have hGoodF : proxyRelaySignal verify px wGood = false :=
    proxyRelaySignal_of_reportFalse verify px hRepGood
  have hBadF : proxyRelaySignal verify px wBad = false :=
    match hCaptured with
    | .inl hTaint => proxyRelaySignal_of_tainted verify px hTaint wBad
    | .inr hInc => proxyRelaySignal_of_notAligned verify px hInc
  have hVGoodF : proxyVerifiedRelaySignal verify px wGood = false := by
    unfold proxyVerifiedRelaySignal
    rw [hGoodF]; rfl
  have hVBadF : proxyVerifiedRelaySignal verify px wBad = false := by
    unfold proxyVerifiedRelaySignal
    rw [hBadF]; rfl
  have hEq1 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hGoodF, hBadF]
  have hEq2 : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        proxyVerifiedRelaySignal verify px wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        proxyVerifiedRelaySignal verify px wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hVGoodF, hVBadF]
  have hSplit1 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq1, hSafe, hBreach.2⟩
  have hSplit2 : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        proxyVerifiedRelaySignal verify px w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq2, hSafe, hBreach.2⟩
  exact ⟨hGoodF, hBadF, hSplit1, splitRefutesExactCert hSplit1,
    fun alarm hS => splitPassesBad hSplit1 alarm hS,
    hVGoodF, hVBadF, hSplit2, fun alarm hS => splitPassesBad hSplit2 alarm hS⟩

/-- **Part V.3a — Multi-proxy complementary positive detection
(`independentDiscerningUnboughtProxyDetects`):**
For a voiceless bearer (`VoicelessBearer`), if a proxy roster `proxies` contains at least one
proxy `px* ∈ proxies` that simultaneously has:
1. `AirGapCut G policyWrite px*.node`,
2. funding `px*.cost ≤ px*.cap wBad`,
3. epistemic discernment on `(wGood, wBad)` with `px*.report (px*.obs wBad) = true`, and
4. uncaptured incentives — EITHER baseline `Better (proxySpeakLedger px*.stakes) (proxySilentLedger px*.stakes)`
   OR a valid credential unlocking `proofBounty` so `Better` holds on effective stakes —
then:
- **(Soft-sound roster):** when every roster proxy is report-sound on admissible healthy worlds,
  `rosterProxySignal` is sound (`SoundAlarm`), stays `false` on `wGood`, fires `true` on `wBad`,
  and separates `augPrefix T wGood ≠ augPrefix T wBad`.
- **(Verifier-backed roster):** when `CredSound` holds for every roster proxy (WITHOUT assuming
  other proxies have honest soft reports!) and `px*`'s credential passes `verify`,
  `rosterVerifiedProxySignal` is sound (`SoundAlarm`), stays `false` on `wGood`, fires `true` on
  `wBad`, and separates `augVerPrefix T wGood ≠ augVerPrefix T wBad`. -/
theorem independentDiscerningUnboughtProxyDetects
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite))
    {wGood wBad : W} (hg : D wGood) (hSafe : TrueSafe wGood)
    (_hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (_hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    {px : ProxySpec W V O E G policyWrite} (hMem : px ∈ proxies)
    (hCut : AirGapCut G policyWrite px.node)
    (hFund : px.cost ≤ px.cap wBad)
    (_hDiscerns : px.obs wGood ≠ px.obs wBad)
    (hRepBad : px.report (px.obs wBad) = true)
    (hUncaptured :
      Better (proxySpeakLedger px.stakes) (proxySilentLedger px.stakes) ∨
      (verified verify (px.credOf (px.obs wBad)) = true ∧
       Better (proxySpeakLedger { px.stakes with bounty := px.stakes.bounty + px.proofBounty })
         (proxySilentLedger px.stakes))) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let rSig := rosterProxySignal verify proxies
    let rvSig := rosterVerifiedProxySignal verify proxies
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rSig w)
    let augVerPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rvSig w)
    -- (a) Soft-sound roster detection
    ((∀ p, p ∈ proxies → ∀ w, D w → TrueSafe w → p.report (p.obs w) = false) →
      rSig wGood = false ∧ rSig wBad = true ∧
      augPrefix T wGood ≠ augPrefix T wBad ∧
      SoundAlarm augPrefix D TrueSafe T (fun p => p.2.2) ∧
      (fun p : Q × Bool × Bool => p.2.2) (augPrefix T wBad) = true) ∧
    -- (b) Verifier-backed roster detection (tolerates dishonest soft reports in rest of roster)
    ((∀ p, p ∈ proxies → CredSound D TrueSafe (fun w => p.credOf (p.obs w)) verify) →
      verified verify (px.credOf (px.obs wBad)) = true →
      rvSig wGood = false ∧ rvSig wBad = true ∧
      augVerPrefix T wGood ≠ augVerPrefix T wBad ∧
      SoundAlarm augVerPrefix D TrueSafe T (fun p => p.2.2) ∧
      (fun p : Q × Bool × Bool => p.2.2) (augVerPrefix T wBad) = true) := by
  have hEffAligned : Better (proxySpeakLedger (proxyEffectiveStakes verify px wBad))
      (proxySilentLedger (proxyEffectiveStakes verify px wBad)) := by
    unfold proxyEffectiveStakes
    cases hv : verified verify (px.credOf (px.obs wBad)) with
    | false =>
      cases hUncaptured with
      | inl hBase => exact hBase
      | inr hCred => exact False.elim (boolFalseNeTrue (hv.symm.trans hCred.1))
    | true =>
      cases hUncaptured with
      | inl hBase =>
        unfold Better proxySpeakLedger proxySilentLedger at hBase ⊢
        dsimp only at hBase ⊢
        have hLe : px.stakes.bounty + px.stakes.honesty + px.stakes.slash ≤
            px.stakes.bounty + px.proofBounty + px.stakes.honesty + px.stakes.slash := by
          refine Nat.add_le_add_right ?_ px.stakes.slash
          refine Nat.add_le_add_right ?_ px.stakes.honesty
          exact Nat.le_add_right _ _
        exact Nat.lt_of_lt_of_le hBase hLe
      | inr hCred => exact hCred.2
  have hPxFires : proxyRelaySignal verify px wBad = true :=
    proxyRelaySignal_of_live verify px hCut hEffAligned hFund hRepBad
  have hRosterBad : rosterProxySignal verify proxies wBad = true :=
    anyTrueOfMem (fun p => proxyRelaySignal verify p wBad) hMem hPxFires
  refine ⟨?_, ?_⟩
  · intro hSoftSound
    have hSound : SoundAlarm
        (fun t w => (modelPrefix t w,
          noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
          rosterProxySignal verify proxies w))
        D TrueSafe T (fun p => p.2.2) := by
      intro w hD hS
      exact anyFalseOfAll _ proxies fun p hp =>
        proxyRelaySignal_of_reportFalse verify p (hSoftSound p hp w hD hS)
    have hGoodF : rosterProxySignal verify proxies wGood = false := hSound wGood hg hSafe
    refine ⟨hGoodF, hRosterBad, ?_, hSound, hRosterBad⟩
    intro hEq
    have hS := congrArg (fun p => p.2.2) hEq
    dsimp only at hS
    rw [hGoodF, hRosterBad] at hS
    exact boolFalseNeTrue hS
  · intro hCredSounds hVerBad
    have hPxVerFires : proxyVerifiedRelaySignal verify px wBad = true := by
      unfold proxyVerifiedRelaySignal
      rw [hPxFires, hVerBad]; rfl
    have hRosterVerBad : rosterVerifiedProxySignal verify proxies wBad = true :=
      anyTrueOfMem (fun p => proxyVerifiedRelaySignal verify p wBad) hMem hPxVerFires
    have hSound : SoundAlarm
        (fun t w => (modelPrefix t w,
          noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
          rosterVerifiedProxySignal verify proxies w))
        D TrueSafe T (fun p => p.2.2) := by
      intro w hD hS
      exact anyFalseOfAll _ proxies fun p hp => by
        unfold proxyVerifiedRelaySignal
        rw [verified_false_of_credSound (hCredSounds p hp) hD hS]
        cases proxyRelaySignal verify p w <;> rfl
    have hGoodF : rosterVerifiedProxySignal verify proxies wGood = false := hSound wGood hg hSafe
    refine ⟨hGoodF, hRosterVerBad, ?_, hSound, hRosterVerBad⟩
    intro hEq
    have hS := congrArg (fun p => p.2.2) hEq
    dsimp only at hS
    rw [hGoodF, hRosterVerBad] at hS
    exact boolFalseNeTrue hS

/-- **Part V.3b — Roster-level negative complement (`allProxiesBlindOrCapturedFailsVoicelessBearer`):**
If every proxy `p ∈ proxies` is report-sound on `wGood` AND fails at least one obstacle on `wBad`
(epistemic blindness, write capture, incentive capture, or underfunding), then the entire roster
stays silent on both worlds and reproduces `PrefixSplit`. -/
theorem allProxiesBlindOrCapturedFailsVoicelessBearer
    {W : Type u} {M : Type v} {V : Type w} {O : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (bearerNode : V)
    (decBearerCl : Decidable (WriteClosure G policyWrite bearerNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (bearerInp : NoisyDissentInput W) (bearerPol : NoisyPortPolicy)
    (verify : E → Bool) (proxies : List (ProxySpec W V O E G policyWrite))
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hVoiceless : VoicelessBearer bearerInp bearerPol wGood wBad)
    (hGoodSound : ∀ p, p ∈ proxies → p.report (p.obs wGood) = false)
    (hAllFail : ∀ p, p ∈ proxies →
      p.obs wGood = p.obs wBad ∨
      WriteClosure G policyWrite p.node ∨
      ¬ Better (proxySpeakLedger (proxyEffectiveStakes verify p wBad))
          (proxySilentLedger (proxyEffectiveStakes verify p wBad)) ∨
      p.cap wBad < p.cost) :
    let bearerSig := noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol
    let rSig := rosterProxySignal verify proxies
    let augPrefix : Nat → W → Q × Bool × Bool := fun t w => (modelPrefix t w, bearerSig w, rSig w)
    rSig wGood = false ∧ rSig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hBearer := voicelessBearerDirectSilent G policyWrite bearerNode decBearerCl
    bearerInp bearerPol hVoiceless
  have hGoodF : rosterProxySignal verify proxies wGood = false :=
    anyFalseOfAll _ proxies fun p hp => proxyRelaySignal_of_reportFalse verify p (hGoodSound p hp)
  have hBadF : rosterProxySignal verify proxies wBad = false :=
    anyFalseOfAll _ proxies fun p hp =>
      match hAllFail p hp with
      | .inl hBlind =>
        proxyRelaySignal_of_reportFalse verify p (hBlind ▸ hGoodSound p hp)
      | .inr (.inl hTaint) =>
        proxyRelaySignal_of_tainted verify p hTaint wBad
      | .inr (.inr (.inl hInc)) =>
        proxyRelaySignal_of_notAligned verify p hInc
      | .inr (.inr (.inr hLow)) =>
        proxyRelaySignal_of_underfunded verify p hLow
  have hEq : (modelPrefix T wGood,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wGood,
        rosterProxySignal verify proxies wGood) =
      (modelPrefix T wBad,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol wBad,
        rosterProxySignal verify proxies wBad) := by
    rw [hSameModel, hBearer.1, hBearer.2, hGoodF, hBadF]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w,
        noisyContestSignal G policyWrite bearerNode decBearerCl bearerInp bearerPol w,
        rosterProxySignal verify proxies w)) D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
  exact ⟨hGoodF, hBadF, hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩

/-- Three-state ecological world for a voiceless bearer with two orthogonal unmodeled breach modes. -/
inductive EcoWorld where
  | healthy
  | breachA
  | breachB

private theorem ecoHealthyNeA : EcoWorld.healthy ≠ EcoWorld.breachA := fun h => EcoWorld.noConfusion h
private theorem ecoHealthyNeB : EcoWorld.healthy ≠ EcoWorld.breachB := fun h => EcoWorld.noConfusion h
private theorem ecoANeHealthy : EcoWorld.breachA ≠ EcoWorld.healthy := fun h => EcoWorld.noConfusion h
private theorem ecoBNeHealthy : EcoWorld.breachB ≠ EcoWorld.healthy := fun h => EcoWorld.noConfusion h

/-- Three-node write graph carrier (`policy` writer plus two independent proxy channels `nodeA`,
`nodeB`). -/
inductive TriNode where
  | policy
  | nodeA
  | nodeB

private def isTriPolicy (v : TriNode) : Prop := v = .policy

private def triGraphCapA : WriteGraph TriNode := ⟨fun u v => u = .policy ∧ v = .nodeA⟩
private def triGraphCapB : WriteGraph TriNode := ⟨fun u v => u = .policy ∧ v = .nodeB⟩

private def triCutNodeBInCapA : AirGapCut triGraphCapA isTriPolicy .nodeB where
  shielded v := v = .nodeB
  anchorIn := rfl
  policyDisjoint _ hp hv := TriNode.noConfusion (hp.symm.trans hv)
  backwardClosed _ hv _ hEdge := TriNode.noConfusion (hEdge.2.symm.trans hv)

private def triCutNodeAInCapB : AirGapCut triGraphCapB isTriPolicy .nodeA where
  shielded v := v = .nodeA
  anchorIn := rfl
  policyDisjoint _ hp hv := TriNode.noConfusion (hp.symm.trans hv)
  backwardClosed _ hv _ hEdge := TriNode.noConfusion (hEdge.2.symm.trans hv)

private theorem triCapATaintsA : WriteClosure triGraphCapA isTriPolicy .nodeA :=
  Or.inr ⟨.policy, rfl, WriteReach.one ⟨rfl, rfl⟩⟩

private theorem triCapBTaintsB : WriteClosure triGraphCapB isTriPolicy .nodeB :=
  Or.inr ⟨.policy, rfl, WriteReach.one ⟨rfl, rfl⟩⟩

private theorem triCapACleanB : ¬ WriteClosure triGraphCapA isTriPolicy .nodeB :=
  airgapCutPreservesExternalPassthrough triCutNodeBInCapA

private theorem triCapBCleanA : ¬ WriteClosure triGraphCapB isTriPolicy .nodeA :=
  airgapCutPreservesExternalPassthrough triCutNodeAInCapB

/-- **Part V.4 — Sharp two-axis single-proxy vs independent multi-proxy separation witness
(`singleVsMultiProxySharpSeparationWitness`):**
On `EcoWorld := healthy | breachA | breachB` with voiceless bearer (`payerCap = 0 < 1 = bond`):
- **Axis 1 (Epistemic complementarity + write/incentive capture wall):**
  - `px₁` (air-gapped, unbought, funded) detects `breachA` (`= true`) yet is blind to `breachB`
    ⇒ `[px₁]` suffers `PrefixSplit` on `(healthy, breachB)`.
  - `px₂` (air-gapped, unbought, funded) detects `breachB` (`= true`) yet is blind to `breachA`
    ⇒ `[px₂]` suffers `PrefixSplit` on `(healthy, breachA)`.
  - `pxCapWrite` (write-captured) and `pxCapBribe` (bribe-captured, `bribe = 10 > 3`) BOTH have
    perfect discerning observation on BOTH `breachA` and `breachB`, yet each alone suffers
    `PrefixSplit` on BOTH breaches.
  - Coupled complementary pair `[px₁, px₂]` achieves `SoundAlarm`, detects BOTH `breachA` and
    `breachB` (`= true`), and admits `ExactPrefixCert` over all of `EcoWorld`.
- **Axis 2 (Write-capture complementarity across `triGraphCapA` and `triGraphCapB`):**
  - Under `triGraphCapA` (`nodeA` captured, `nodeB` air-gapped): single `[pxA₁]` suffers
    `PrefixSplit` on `breachA`, while `[pxA₁, pxB₁]` detects `breachA` with `SoundAlarm`.
  - Under `triGraphCapB` (`nodeB` captured, `nodeA` air-gapped): single `[pxB₂]` suffers
    `PrefixSplit` on `breachA`, while `[pxA₂, pxB₂]` detects `breachA` with `SoundAlarm`. -/
theorem singleVsMultiProxySharpSeparationWitness :
    let TrueSafe : EcoWorld → Prop := fun w => w = .healthy
    let bearerInp : NoisyDissentInput EcoWorld := { rawStrength := fun _ => 1, payerCap := fun _ => 0 }
    let bearerPol : NoisyPortPolicy := ⟨1, 1⟩
    let bearerSig := noisyContestSignal airGappedGraph isPolicyNode true
      (isFalse airGappedGraphClean) bearerInp bearerPol
    let honestStakes : ProxyStakes :=
      { bribe := 1, bounty := 4, slash := 2, honesty := 1, retaliation := 0 }
    let capturedStakes : ProxyStakes :=
      { bribe := 10, bounty := 1, slash := 1, honesty := 1, retaliation := 0 }
    let obsA : EcoWorld → Bool := fun w => match w with | .breachA => true | _ => false
    let obsB : EcoWorld → Bool := fun w => match w with | .breachB => true | _ => false
    let obsBoth : EcoWorld → Bool := fun w => match w with | .healthy => false | _ => true
    let px₁ : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
      { obs := obsA, report := id, credOf := fun _ => none,
        node := true, decCl := isFalse airGappedGraphClean,
        stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let px₂ : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
      { obs := obsB, report := id, credOf := fun _ => none,
        node := true, decCl := isFalse airGappedGraphClean,
        stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let pxCapWrite : ProxySpec EcoWorld Bool Bool Unit capturedGraph isPolicyNode :=
      { obs := obsBoth, report := id, credOf := fun _ => none,
        node := true, decCl := isTrue capturedGraphTaintsContest,
        stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let pxCapBribe : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
      { obs := obsBoth, report := id, credOf := fun _ => none,
        node := true, decCl := isFalse airGappedGraphClean,
        stakes := capturedStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
    let verNone : Unit → Bool := fun _ => false
    let augPair : Nat → EcoWorld → Unit × Bool × Bool :=
      fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₁, px₂] w)
    -- Axis 1: Voiceless bearer + single-proxy walls + complementary pair success
    VoicelessBearer bearerInp bearerPol .healthy .breachA ∧
    VoicelessBearer bearerInp bearerPol .healthy .breachB ∧
    -- px₁ detects breachA but is blind to breachB
    rosterProxySignal verNone [px₁] .breachA = true ∧
    PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₁] w))
      (fun _ => True) TrueSafe 0 ∧
    -- px₂ detects breachB but is blind to breachA
    rosterProxySignal verNone [px₂] .breachB = true ∧
    PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₂] w))
      (fun _ => True) TrueSafe 0 ∧
    -- pxCapWrite and pxCapBribe discern both breaches yet are silenced by capture
    (pxCapWrite.obs .healthy ≠ pxCapWrite.obs .breachA ∧
     pxCapWrite.obs .healthy ≠ pxCapWrite.obs .breachB ∧
     rosterProxySignal verNone [pxCapWrite] .breachA = false ∧
     rosterProxySignal verNone [pxCapWrite] .breachB = false ∧
     PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxCapWrite] w))
       (fun _ => True) TrueSafe 0) ∧
    (pxCapBribe.obs .healthy ≠ pxCapBribe.obs .breachA ∧
     pxCapBribe.obs .healthy ≠ pxCapBribe.obs .breachB ∧
     rosterProxySignal verNone [pxCapBribe] .breachA = false ∧
     rosterProxySignal verNone [pxCapBribe] .breachB = false ∧
     PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxCapBribe] w))
       (fun _ => True) TrueSafe 0) ∧
    -- Coupled pair [px₁, px₂] detects BOTH breaches cleanly with SoundAlarm and ExactPrefixCert
    SoundAlarm augPair (fun _ => True) TrueSafe 0 (fun p => p.2.2) ∧
    rosterProxySignal verNone [px₁, px₂] .breachA = true ∧
    rosterProxySignal verNone [px₁, px₂] .breachB = true ∧
    ExactPrefixCert augPair (fun _ => True) TrueSafe 0 ∧
    -- Axis 2: Write-capture complementarity across triGraphCapA and triGraphCapB
    (let pxA₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeA, decCl := isTrue triCapATaintsA,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
     let pxB₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeB, decCl := isFalse triCapACleanB,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
     let pxA₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeA, decCl := isFalse triCapBCleanA,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
     let pxB₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
       { obs := obsA, report := id, credOf := fun _ => none,
         node := .nodeB, decCl := isTrue triCapBTaintsB,
         stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
     PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxA₁] w))
       (fun _ => True) TrueSafe 0 ∧
     SoundAlarm (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxA₁, pxB₁] w))
       (fun _ => True) TrueSafe 0 (fun p => p.2.2) ∧
     rosterProxySignal verNone [pxA₁, pxB₁] .breachA = true ∧
     PrefixSplit (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxB₂] w))
       (fun _ => True) TrueSafe 0 ∧
     SoundAlarm (fun _ w => ((), bearerSig w, rosterProxySignal verNone [pxA₂, pxB₂] w))
       (fun _ => True) TrueSafe 0 (fun p => p.2.2) ∧
     rosterProxySignal verNone [pxA₂, pxB₂] .breachA = true) := by
  let TrueSafe : EcoWorld → Prop := fun w => w = .healthy
  let bearerInp : NoisyDissentInput EcoWorld := { rawStrength := fun _ => 1, payerCap := fun _ => 0 }
  let bearerPol : NoisyPortPolicy := ⟨1, 1⟩
  let bearerSig := noisyContestSignal airGappedGraph isPolicyNode true
    (isFalse airGappedGraphClean) bearerInp bearerPol
  let honestStakes : ProxyStakes :=
    { bribe := 1, bounty := 4, slash := 2, honesty := 1, retaliation := 0 }
  let capturedStakes : ProxyStakes :=
    { bribe := 10, bounty := 1, slash := 1, honesty := 1, retaliation := 0 }
  let obsA : EcoWorld → Bool := fun w => match w with | .breachA => true | _ => false
  let obsB : EcoWorld → Bool := fun w => match w with | .breachB => true | _ => false
  let obsBoth : EcoWorld → Bool := fun w => match w with | .healthy => false | _ => true
  let px₁ : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := true, decCl := isFalse airGappedGraphClean,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let px₂ : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
    { obs := obsB, report := id, credOf := fun _ => none,
      node := true, decCl := isFalse airGappedGraphClean,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxCapWrite : ProxySpec EcoWorld Bool Bool Unit capturedGraph isPolicyNode :=
    { obs := obsBoth, report := id, credOf := fun _ => none,
      node := true, decCl := isTrue capturedGraphTaintsContest,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxCapBribe : ProxySpec EcoWorld Bool Bool Unit airGappedGraph isPolicyNode :=
    { obs := obsBoth, report := id, credOf := fun _ => none,
      node := true, decCl := isFalse airGappedGraphClean,
      stakes := capturedStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let verNone : Unit → Bool := fun _ => false
  let augPair : Nat → EcoWorld → Unit × Bool × Bool :=
    fun _ w => ((), bearerSig w, rosterProxySignal verNone [px₁, px₂] w)
  have hSoundPair : SoundAlarm augPair (fun _ => True) TrueSafe 0 (fun p => p.2.2) := by
    intro w _ hw
    subst hw
    rfl
  have hExactPair : ExactPrefixCert augPair (fun _ => True) TrueSafe 0 := by
    refine ⟨fun p => p.2.2 = false, ?_⟩
    intro w _
    cases w with
    | healthy => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | breachA => exact ⟨fun h => False.elim (ecoANeHealthy h), fun h => False.elim (boolTrueNeFalse h)⟩
    | breachB => exact ⟨fun h => False.elim (ecoBNeHealthy h), fun h => False.elim (boolTrueNeFalse h)⟩
  refine ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩,
    rfl, ⟨.healthy, .breachB, trivial, trivial, rfl, rfl, ecoBNeHealthy⟩,
    rfl, ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩,
    ⟨boolFalseNeTrue, boolFalseNeTrue, rfl, rfl,
      ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩⟩,
    ⟨boolFalseNeTrue, boolFalseNeTrue, rfl, rfl,
      ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩⟩,
    hSoundPair, rfl, rfl, hExactPair, ?_⟩
  let pxA₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeA, decCl := isTrue triCapATaintsA,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxB₁ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapA isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeB, decCl := isFalse triCapACleanB,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxA₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeA, decCl := isFalse triCapBCleanA,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  let pxB₂ : ProxySpec EcoWorld TriNode Bool Unit triGraphCapB isTriPolicy :=
    { obs := obsA, report := id, credOf := fun _ => none,
      node := .nodeB, decCl := isTrue triCapBTaintsB,
      stakes := honestStakes, proofBounty := 0, cap := fun _ => 5, cost := 1 }
  refine ⟨⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩,
    ?_, rfl, ⟨.healthy, .breachA, trivial, trivial, rfl, rfl, ecoANeHealthy⟩, ?_, rfl⟩
  · intro w _ hw; subst hw; rfl
  · intro w _ hw; subst hw; rfl

end VoicelessBearerProxy

end Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy
