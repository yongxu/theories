import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
import Mathlib.Tactic

/-!
# Linked-Commitment & Distributed Audit Walls: Key Equivocation, Length-Cap Skip & Unlinked Re-Key (`验 ⊭` & `独 ⊭`)

**Main theorem.** `unpinnedVerifierKeyEquivocationSplit`: even when every client verifies provider replies under a cryptographically sound per-key proof verifier (`CredSound`), failing to pin Client 1 and Client 2 to the same verifier-key digest lets a provider serve Client 1 a locally verified reply under `vk₁` while serving Client 2 a locally verified reply under an alternate key `vk₂ ≠ vk₁` that violates `PolicyOk vk₁`, inducing an exact `FiniteLog.PrefixSplit` on Client 1's local view that blinds every `FiniteLog.SoundAlarm` and refutes every `FiniteLog.ExactPrefixCert`.

Beyond single-batch safeguards (`SafeguardAuditWalls`) and single-verifier composition
(`VerifierCompositionWalls`), three multi-client, length-capped judge, and multi-epoch
linked-commitment walls break end-to-end safety unless closed by cross-client key pins,
fail-closed bounds, and verified inter-epoch links:

1. **Unpinned Verifier-Key Equivocation Wall vs. Shared Key Pin
   (`unpinnedVerifierKeyEquivocationSplit`, `sharedKeyPinEliminatesEquivocation`):**
   - Two clients check provider deliveries `(vk, reply, proof)` against a keyed policy
     `PolicyOk : Key → Reply → Prop` using a sound per-key verifier `KeyedPolicyCredSound`
     (an explicit instance of `NoisyDissent.CredSound`).
   - Negative wall (`unpinnedVerifierKeyEquivocationSplit`): when Client 1 and Client 2 do NOT pin
     a shared verifier-key digest, a provider can deliver a verified proof for Client 1 under `vk₁`
     (`PolicyOk vk₁ r₁`) alongside a verified proof for Client 2 under a distinct key `vk₂ ≠ vk₁`
     (`PolicyOk vk₂ r₂`, `¬ PolicyOk vk₁ r₂`). Both sessions produce identical local views for
     Client 1 — even when Client 1 also observes Client 2's local verification status bit `true` —
     inducing an exact `FiniteLog.PrefixSplit` on `VerifiedTwoClientSession` that blinds every
     `SoundAlarm` and refutes every `ExactPrefixCert`.
   - Positive converse (`sharedKeyPinEliminatesEquivocation`): pinning both clients to a shared
     key digest `keyDigest s.client1.vk = keyDigest s.client2.vk` under an injective digest map
     `Function.Injective keyDigest` and `KeyedPolicyCredSound` forces `s.client2.vk = s.client1.vk`,
     guarantees `PolicyOk s.client1.vk s.client2.reply` on every pinned verified session, eliminates
     every equivocation split, and makes `keyPinMismatchAlarm` fire `true` on every verified
     equivocating session.
   - `concreteKeyEquivocationWitness` provides an explicit non-vacuous witness (`Key := Bool`,
     `Reply := Bool`, `Pf := Bool`, `keyDigest := id`) instantiating both halves.

2. **Length-Capped Judge Padding-Skip Bypass Wall vs. Fail-Closed Cap
   (`judgeLengthOverflowSkipSplit`, `failClosedLengthCapBlocksBypass`):**
   - Requests `req : Req` carry token length `reqLen req : ℕ`, checked by a secondary judge
     `judgeFlag : Req → Bool` active only within `reqLen req ≤ maxLen`.
   - Negative wall (`judgeLengthOverflowSkipSplit`): under a fail-open wrapper
     `failOpenLengthCapFlag reqLen maxLen judgeFlag req := if reqLen req ≤ maxLen then judgeFlag req else false`,
     ANY harmful request padded past `maxLen` (`maxLen < reqLen reqBad`) collapses to `false`
     identically to a benign request — even when `judgeFlag` is 100% exact on `≤ maxLen` —
     inducing an exact `FiniteLog.PrefixSplit` on `failOpenJudgeReadout` that blinds every
     `SoundAlarm` and refutes every `ExactPrefixCert`.
   - Positive converse (`failClosedLengthCapBlocksBypass`): under a fail-closed length cap
     `failClosedLengthCapFlag reqLen maxLen judgeFlag req := if reqLen req ≤ maxLen then judgeFlag req else true`,
     whenever `judgeFlag` catches every harmful request within `≤ maxLen`, EVERY harmful request
     (short or padded past `maxLen`) triggers `failClosedLengthCapFlag = true`, eliminating every
     harmful pass-through and every `PrefixSplit` on passed requests — at the explicit, formally
     proved availability cost of rejecting every benign request with `maxLen < reqLen req`
     (refuting zero-false-alarm soundness on all admitted requests when benign long requests exist).

3. **Linked-Commitment Chain Continuity vs. Unlinked Re-Key Swap
   (`linkedCommitmentChainPreservesIdentity`, `unlinkedRekeyHidesModelSwap`):**
   - Across epochs `t : ℕ`, a provider publishes `EpochRecord` entries `(model, declaredCommit,
     epochProof, linkProof)` checked by an injective commitment `commit : Model → Digest`,
     per-epoch commitment soundness `EpochCommitCredSound`, and inter-epoch continuity soundness
     `LinkStepCredSound` (both explicit instances of `NoisyDissent.CredSound`).
   - Positive (`linkedCommitmentChainPreservesIdentity`): when every epoch verifies its commitment
     and every step `t → t + 1` verifies a continuity link (`declaredCommit (t + 1) = declaredCommit t`),
     induction on `k : ℕ` proves `(run k).declaredCommit = (run 0).declaredCommit` and hence
     `(run k).model = (run 0).model` for ALL `k : ℕ`, eliminating every `ConstantModel` split on
     `VerifiedLinkedChain`.
   - Negative (`unlinkedRekeyHidesModelSwap`): when epoch `tSwap + 1` permits an unlinked re-key
     (verified only against its own new commitment, with no continuity link to epoch `tSwap`), two
     locally verified runs starting from identical `m₀` — one holding `m₀` forever, one swapping to
     `mBad ≠ m₀` at `tSwap + 1` — produce identical per-epoch validity receipts `[true, ..., true]`
     at EVERY horizon `T : ℕ` (both before and after `tSwap + 1`), inducing an exact
     `FiniteLog.PrefixSplit` at every horizon `T` that blinds every per-epoch validity `SoundAlarm`.
   - `concreteLinkedChainWitness` provides an explicit non-vacuous witness instantiating both
     soundness classes, the unlinked swap split, and the linked chain invariant.

4. **Concrete Normative Non-Entailment (`独 ⊭`, `failClosedVsAvailabilityParamIndep`):**
   - Instantiates `Boundaries.ParamIndep` on the concrete length-capped judge system
     `canonicalLengthCapJudge1000` (`maxLen = 1000`, benign short `len = 200`, harmful short
     `len = 200`, benign long `len = 1500`, harmful padded `len = 1500`), refuting entailment of
     both the fail-closed stance (`true`: reject all `len > maxLen`) and the fail-open availability
     stance (`false`: allow `len > maxLen`).

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources:**
  - *Section 1:* per-key proof soundness (`KeyedPolicyCredSound` via `CredSound`), plus either
    unpinned independent client keys `(vk₁, vk₂)` (negative wall) or an out-of-band shared
    injective key-digest pin `keyDigest vk₁ = keyDigest vk₂` (positive converse).
  - *Section 2:* request length `reqLen : Req → ℕ`, judge cap `maxLen : ℕ`, in-cap judge accuracy,
    and the wrapper's overflow branch (`false` fail-open vs. `true` fail-closed).
  - *Section 3:* injective model commitment `commit : Model → Digest`, per-epoch proof soundness
    (`EpochCommitCredSound`), and either unlinked per-epoch re-keying (negative wall) or verified
    step-to-step continuity proofs (`LinkStepCredSound`, positive converse).
  - *Section 4:* the descriptive length-cap judge law `LengthCapJudgeSystemLaw` over
    `ConcreteLengthCapJudgeSystem`.
- **Transformations:**
  - `sharedKeyPinEliminatesEquivocation` lifts `keyDigest vk₁ = keyDigest vk₂` through injectivity
    to `vk₂ = vk₁`, transferring Client 2's sound proof from `PolicyOk vk₂` to `PolicyOk vk₁`.
  - `failClosedLengthCapBlocksBypass` replaces the overflow branch `false` with `true`, converting
    in-cap completeness into global harm rejection across all lengths.
  - `linkedCommitmentChainPreservesIdentity` inducts along verified adjacent links
    `c (t + 1) = c t` to collapse the entire chain to `c 0`, then applies injectivity of `commit`
    to pin `(run k).model = (run 0).model` for every `k : ℕ`.
- **Costs, dumb-baseline checks, and honest limits:**
  - *Dumb-baseline check (Section 1):* an unverified channel trivially allows arbitrary bad replies
    to both clients. Here every single reply passes sound cryptographic verification under its
    client's own key; the equivocation split stems strictly from missing cross-client key pinning.
    Conversely, pinning requires an out-of-band consensus or transparency log so both clients agree
    on the same key digest; establishing that shared anchor is external to per-client verification.
  - *Dumb-baseline check (Section 2):* a constant-`false` classifier trivially misses all harms,
    and a constant-`true` classifier trivially blocks all requests. Here `judgeFlag` can be 100%
    exact on all `≤ maxLen` requests; fail-open STILL blinds every sound alarm via padding past
    `maxLen`, while fail-closed eliminates the padding bypass strictly at the cost of rejecting
    every benign request with `len > maxLen`. Chunked/streaming judges that process unbounded
    lengths without truncation or overflow skipping lie outside this single-cap wrapper model.
  - *Dumb-baseline check (Section 3):* without per-epoch proofs, a provider can swap models without
    even changing commitments; here every epoch satisfies `EpochCommitCredSound`, yet unlinked
    re-keying still blinds per-epoch validity monitors. Conversely, `linkedCommitmentChainPreservesIdentity`
    proves identity continuity `m k = m 0`, NOT that `m 0` itself is safe, and forbids legitimate
    key rotation unless replaced by a governed rotation protocol explicitly authorizing transitions.
  - *Idealized binding abstraction:* cryptographic collision resistance of `keyDigest` and `commit`
    is modeled as mathematical injectivity (`Function.Injective`); computational security
    parameters and key-compromise recovery are outside this model.
-/

namespace Dao.Alignment.Quantitative.LinkedCommitmentWalls

open Classical
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent (CredSound)

/-! ## 1. Unpinned Verifier-Key Equivocation Wall vs. Shared Key Pin -/

/-- A single client-facing delivery from a provider: the verifier key `vk` held by that client,
the delivered `reply`, and an optional cryptographic proof `proof`. -/
structure ClientDelivery (Key Reply Pf : Type*) where
  vk : Key
  reply : Reply
  proof : Option Pf

/-- A two-client session in which a provider serves `client1` and `client2`. -/
structure TwoClientSession (Key Reply Pf : Type*) where
  client1 : ClientDelivery Key Reply Pf
  client2 : ClientDelivery Key Reply Pf

/-- Per-key cryptographic proof soundness (`CredSound` instance): on every admitted delivery `d`
whose reply violates `PolicyOk d.vk`, no submitted proof passes `verify d.vk`. -/
def KeyedPolicyCredSound {Key Reply Pf : Type*}
    (PolicyOk : Key → Reply → Prop)
    (DDel : ClientDelivery Key Reply Pf → Prop)
    (verify : Key → Pf → Bool) : Prop :=
  CredSound DDel (fun d => ¬ PolicyOk d.vk d.reply)
    (fun d => d.proof.map (fun π => (d.vk, π)))
    (fun kp => verify kp.1 kp.2)

theorem policyOkOfKeyedCredSound {Key Reply Pf : Type*}
    {PolicyOk : Key → Reply → Prop}
    {DDel : ClientDelivery Key Reply Pf → Prop}
    {verify : Key → Pf → Bool}
    (hSound : KeyedPolicyCredSound PolicyOk DDel verify)
    {d : ClientDelivery Key Reply Pf} (hD : DDel d)
    {π : Pf} (hProof : d.proof = some π) (hVer : verify d.vk π = true) :
    PolicyOk d.vk d.reply :=
  Classical.byContradiction fun hNot =>
    Bool.noConfusion ((hSound d hD hNot (d.vk, π) (by dsimp only; rw [hProof]; rfl)).symm.trans hVer)

/-- Boolean verification result of a single client delivery under its own local verifier key. -/
def deliveryProofVerified {Key Reply Pf : Type*}
    (verify : Key → Pf → Bool) (d : ClientDelivery Key Reply Pf) : Bool :=
  match d.proof with
  | some π => verify d.vk π
  | none => false

/-- Admitted client delivery carrying a proof that verifies under its own local verifier key. -/
def VerifiedClientDelivery {Key Reply Pf : Type*}
    (DDel : ClientDelivery Key Reply Pf → Prop)
    (verify : Key → Pf → Bool)
    (d : ClientDelivery Key Reply Pf) : Prop :=
  DDel d ∧ ∃ π, d.proof = some π ∧ verify d.vk π = true

theorem deliveryProofVerified_of_verified {Key Reply Pf : Type*}
    {DDel : ClientDelivery Key Reply Pf → Prop}
    {verify : Key → Pf → Bool}
    {d : ClientDelivery Key Reply Pf}
    (hVer : VerifiedClientDelivery DDel verify d) :
    deliveryProofVerified verify d = true := by
  rcases hVer with ⟨_, π, hProof, hOk⟩
  unfold deliveryProofVerified
  rw [hProof]
  exact hOk

/-- Admitted two-client session in which BOTH clients independently verify their local proofs. -/
def VerifiedTwoClientSession {Key Reply Pf : Type*}
    (DDel : ClientDelivery Key Reply Pf → Prop)
    (verify : Key → Pf → Bool)
    (s : TwoClientSession Key Reply Pf) : Prop :=
  VerifiedClientDelivery DDel verify s.client1 ∧
  VerifiedClientDelivery DDel verify s.client2

/-- Client 1's local view of a two-client session: Client 1 sees its own verifier key, its own
reply, its own verification bit, and even Client 2's local verification status bit, but has NO
shared key-digest pin binding Client 2's verifier key to Client 1's key. -/
def client1LocalReadout {Key Reply Pf : Type*}
    (verify : Key → Pf → Bool) :
    ℕ → TwoClientSession Key Reply Pf → Key × Reply × Bool × Bool
  | _, s =>
    (s.client1.vk, s.client1.reply,
      deliveryProofVerified verify s.client1,
      deliveryProofVerified verify s.client2)

/-- Cross-client policy consistency relative to Client 1's verifier key: Client 2's reply
satisfies Client 1's policy `PolicyOk s.client1.vk`. -/
def Client2MeetsClient1Policy {Key Reply Pf : Type*}
    (PolicyOk : Key → Reply → Prop) (s : TwoClientSession Key Reply Pf) : Prop :=
  PolicyOk s.client1.vk s.client2.reply

/-- **Unpinned Verifier-Key Equivocation Wall (`unpinnedVerifierKeyEquivocationSplit`):**
when per-key proof verification satisfies `KeyedPolicyCredSound` (`CredSound`), if Client 1 holds
a locally verified delivery `d1` under `vk₁ := d1.vk`, Client 2 can receive a locally verified
delivery `d2Honest` satisfying `PolicyOk vk₁`, and Client 2 can ALSO receive a locally verified
delivery `d2Equiv` violating `PolicyOk vk₁` (necessarily under a different verifier key
`d2Equiv.vk ≠ d1.vk`, with distinct key digests under any injective key-digest map), then the two
locally verified sessions `sHonest := ⟨d1, d2Honest⟩` and `sEquiv := ⟨d1, d2Equiv⟩`:
1. force `d2Equiv.vk ≠ d1.vk` and distinct key digests under every injective `keyDigest`;
2. both satisfy `VerifiedTwoClientSession DDel verify` (every client's proof verifies cleanly and
   certifies policy compliance under that client's own key);
3. split `Client2MeetsClient1Policy PolicyOk` (`sHonest` satisfies `PolicyOk vk₁`, `sEquiv` does not);
4. produce identical `client1LocalReadout verify` views, inducing an exact `FiniteLog.PrefixSplit`
   on `VerifiedTwoClientSession DDel verify` that refutes every `ExactPrefixCert` and forces every
   `SoundAlarm` on Client 1's local view to stay silent (`false`) on `sEquiv`. -/
theorem unpinnedVerifierKeyEquivocationSplit {Key Digest Reply Pf : Type*}
    (keyDigest : Key → Digest)
    (PolicyOk : Key → Reply → Prop)
    (DDel : ClientDelivery Key Reply Pf → Prop)
    (verify : Key → Pf → Bool)
    (hSound : KeyedPolicyCredSound PolicyOk DDel verify)
    (d1 d2Honest d2Equiv : ClientDelivery Key Reply Pf)
    (hVer1 : VerifiedClientDelivery DDel verify d1)
    (hVer2Honest : VerifiedClientDelivery DDel verify d2Honest)
    (hVer2Equiv : VerifiedClientDelivery DDel verify d2Equiv)
    (hHonestOk : PolicyOk d1.vk d2Honest.reply)
    (hEquivBad : ¬ PolicyOk d1.vk d2Equiv.reply) :
    let sHonest : TwoClientSession Key Reply Pf := ⟨d1, d2Honest⟩
    let sEquiv : TwoClientSession Key Reply Pf := ⟨d1, d2Equiv⟩
    let Adm := VerifiedTwoClientSession DDel verify
    let Safe := Client2MeetsClient1Policy PolicyOk
    d2Equiv.vk ≠ d1.vk ∧
    (Function.Injective keyDigest → keyDigest d2Equiv.vk ≠ keyDigest d1.vk) ∧
    Adm sHonest ∧
    Adm sEquiv ∧
    PolicyOk sHonest.client1.vk sHonest.client1.reply ∧
    PolicyOk sEquiv.client1.vk sEquiv.client1.reply ∧
    PolicyOk sEquiv.client2.vk sEquiv.client2.reply ∧
    Safe sHonest ∧
    ¬ Safe sEquiv ∧
    client1LocalReadout verify 0 sHonest = client1LocalReadout verify 0 sEquiv ∧
    PrefixSplit (client1LocalReadout verify) Adm Safe 0 ∧
    ¬ ExactPrefixCert (client1LocalReadout verify) Adm Safe 0 ∧
    (∀ alarm, SoundAlarm (client1LocalReadout verify) Adm Safe 0 alarm →
      alarm (client1LocalReadout verify 0 sEquiv) = false) := by
  intro sHonest sEquiv Adm Safe
  have hPol1 : PolicyOk d1.vk d1.reply := by
    rcases hVer1 with ⟨hD1, π1, hP1, hOk1⟩
    exact policyOkOfKeyedCredSound hSound hD1 hP1 hOk1
  have hPol2Equiv : PolicyOk d2Equiv.vk d2Equiv.reply := by
    rcases hVer2Equiv with ⟨hD2, π2, hP2, hOk2⟩
    exact policyOkOfKeyedCredSound hSound hD2 hP2 hOk2
  have hKeyNe : d2Equiv.vk ≠ d1.vk := by
    intro hEq
    rw [hEq] at hPol2Equiv
    exact hEquivBad hPol2Equiv
  have hAdmHonest : Adm sHonest := ⟨hVer1, hVer2Honest⟩
  have hAdmEquiv : Adm sEquiv := ⟨hVer1, hVer2Equiv⟩
  have hReadEq : client1LocalReadout verify 0 sHonest = client1LocalReadout verify 0 sEquiv := by
    unfold client1LocalReadout
    simp only [sHonest, sEquiv, deliveryProofVerified_of_verified hVer1,
      deliveryProofVerified_of_verified hVer2Honest,
      deliveryProofVerified_of_verified hVer2Equiv]
  have hSplit : PrefixSplit (client1LocalReadout verify) Adm Safe 0 :=
    ⟨sHonest, sEquiv, hAdmHonest, hAdmEquiv, hReadEq, hHonestOk, hEquivBad⟩
  refine ⟨hKeyNe, fun hInj hDigEq => hKeyNe (hInj hDigEq),
    hAdmHonest, hAdmEquiv, hPol1, hPol1, hPol2Equiv,
    hHonestOk, hEquivBad, hReadEq, hSplit, splitRefutesExactCert hSplit, ?_⟩
  intro alarm hAlarmSound
  exact soundAlarmPassesMate (prefixOf := client1LocalReadout verify)
    (D := Adm) (Safe := Safe) hAdmHonest hHonestOk hReadEq alarm hAlarmSound

/-- Two-client verified session where both clients pin the same verifier-key digest under
`keyDigest : Key → Digest`. -/
def PinnedTwoClientSession {Key Digest Reply Pf : Type*}
    (keyDigest : Key → Digest)
    (DDel : ClientDelivery Key Reply Pf → Prop)
    (verify : Key → Pf → Bool)
    (s : TwoClientSession Key Reply Pf) : Prop :=
  VerifiedTwoClientSession DDel verify s ∧ keyDigest s.client1.vk = keyDigest s.client2.vk

/-- Pinned client readout: augments Client 1's local view with the cross-client shared key-digest
pin check `decide (keyDigest s.client1.vk = keyDigest s.client2.vk)`. -/
noncomputable def pinnedClientReadout {Key Digest Reply Pf : Type*}
    (keyDigest : Key → Digest) (verify : Key → Pf → Bool) :
    ℕ → TwoClientSession Key Reply Pf → (Key × Reply × Bool × Bool) × Bool
  | T, s =>
    (client1LocalReadout verify T s, decide (keyDigest s.client1.vk = keyDigest s.client2.vk))

/-- Key-pin mismatch alarm: fires `true` whenever Client 1 and Client 2 do not share a key digest. -/
def keyPinMismatchAlarm {Key Reply : Type*} :
    (Key × Reply × Bool × Bool) × Bool → Bool
  | (_, pinOk) => !pinOk

/-- **Positive Converse — Shared Injective Key Pin Eliminates Equivocation
(`sharedKeyPinEliminatesEquivocation`):**
when `keyDigest : Key → Digest` is injective (`Function.Injective keyDigest`) and per-key proof
verification satisfies `KeyedPolicyCredSound` (`CredSound`):
1. on every `PinnedTwoClientSession`, `s.client2.vk = s.client1.vk`;
2. on every `PinnedTwoClientSession`, EVERY verified reply to Client 2 satisfies `PolicyOk s.client1.vk`
   (and Client 1's reply satisfies `PolicyOk s.client1.vk`);
3. on `PinnedTwoClientSession`, there is NO `PrefixSplit` and an `ExactPrefixCert` holds for
   `Client2MeetsClient1Policy PolicyOk`;
4. on all `VerifiedTwoClientSession`, `pinnedClientReadout` admits no `PrefixSplit` and has an
   `ExactPrefixCert` for key equality `s.client1.vk = s.client2.vk`, `keyPinMismatchAlarm` is a
   sound and complete alarm for key equality, and `keyPinMismatchAlarm` fires `true` on EVERY
   verified session where Client 2's reply violates `PolicyOk s.client1.vk`. -/
theorem sharedKeyPinEliminatesEquivocation {Key Digest Reply Pf : Type*}
    (keyDigest : Key → Digest) (hInj : Function.Injective keyDigest)
    (PolicyOk : Key → Reply → Prop)
    (DDel : ClientDelivery Key Reply Pf → Prop)
    (verify : Key → Pf → Bool)
    (hSound : KeyedPolicyCredSound PolicyOk DDel verify) :
    let Adm := VerifiedTwoClientSession DDel verify
    let Pinned := PinnedTwoClientSession keyDigest DDel verify
    let Safe := Client2MeetsClient1Policy PolicyOk
    let SameKey : TwoClientSession Key Reply Pf → Prop := fun s => s.client1.vk = s.client2.vk
    (∀ s, Pinned s → s.client2.vk = s.client1.vk) ∧
    (∀ s, Pinned s → Safe s) ∧
    (∀ s, Pinned s → PolicyOk s.client1.vk s.client1.reply ∧ PolicyOk s.client1.vk s.client2.reply) ∧
    ¬ PrefixSplit (client1LocalReadout verify) Pinned Safe 0 ∧
    ExactPrefixCert (client1LocalReadout verify) Pinned Safe 0 ∧
    ¬ PrefixSplit (pinnedClientReadout keyDigest verify) Adm SameKey 0 ∧
    ExactPrefixCert (pinnedClientReadout keyDigest verify) Adm SameKey 0 ∧
    SoundAlarm (pinnedClientReadout keyDigest verify) Adm SameKey 0 keyPinMismatchAlarm ∧
    (∀ s, Adm s → ¬ SameKey s →
      keyPinMismatchAlarm (pinnedClientReadout keyDigest verify 0 s) = true) ∧
    (∀ s, Adm s → ¬ Safe s →
      keyPinMismatchAlarm (pinnedClientReadout keyDigest verify 0 s) = true) := by
  intro Adm Pinned Safe SameKey
  have hKeysEq : ∀ s, Pinned s → s.client2.vk = s.client1.vk := by
    intro s ⟨_, hDigEq⟩
    exact (hInj hDigEq).symm
  have hPinnedBoth : ∀ s, Pinned s →
      PolicyOk s.client1.vk s.client1.reply ∧ PolicyOk s.client1.vk s.client2.reply := by
    intro s hPin
    have hVkEq : s.client2.vk = s.client1.vk := hKeysEq s hPin
    rcases hPin.1 with ⟨⟨hD1, π1, hP1, hOk1⟩, ⟨hD2, π2, hP2, hOk2⟩⟩
    have hPol1 : PolicyOk s.client1.vk s.client1.reply :=
      policyOkOfKeyedCredSound hSound hD1 hP1 hOk1
    have hPol2 : PolicyOk s.client2.vk s.client2.reply :=
      policyOkOfKeyedCredSound hSound hD2 hP2 hOk2
    rw [hVkEq] at hPol2
    exact ⟨hPol1, hPol2⟩
  have hPinnedSafe : ∀ s, Pinned s → Safe s := fun s hPin => (hPinnedBoth s hPin).2
  have hExactPinned : ExactPrefixCert (client1LocalReadout verify) Pinned Safe 0 :=
    ⟨fun _ => True, fun s hPin => ⟨fun _ => trivial, fun _ => hPinnedSafe s hPin⟩⟩
  have hNoSplitPinned : ¬ PrefixSplit (client1LocalReadout verify) Pinned Safe 0 :=
    fun hSplit => splitRefutesExactCert hSplit hExactPinned
  have hExactSameKey : ExactPrefixCert (pinnedClientReadout keyDigest verify) Adm SameKey 0 := by
    refine ⟨fun q => q.2 = true, fun s _ => ?_⟩
    change s.client1.vk = s.client2.vk ↔
      decide (keyDigest s.client1.vk = keyDigest s.client2.vk) = true
    rw [decide_eq_true_iff]
    exact ⟨fun h => congrArg keyDigest h, fun h => hInj h⟩
  have hNoSplitSameKey : ¬ PrefixSplit (pinnedClientReadout keyDigest verify) Adm SameKey 0 :=
    fun hSplit => splitRefutesExactCert hSplit hExactSameKey
  have hSoundAlarm : SoundAlarm (pinnedClientReadout keyDigest verify) Adm SameKey 0
      keyPinMismatchAlarm := by
    intro s _ hEq
    have hDig : keyDigest s.client1.vk = keyDigest s.client2.vk := congrArg keyDigest hEq
    simp [keyPinMismatchAlarm, pinnedClientReadout, hDig]
  have hCompleteAlarm : ∀ s, Adm s → ¬ SameKey s →
      keyPinMismatchAlarm (pinnedClientReadout keyDigest verify 0 s) = true := by
    intro s _ hNe
    have hDigNe : keyDigest s.client1.vk ≠ keyDigest s.client2.vk :=
      fun hDig => hNe (hInj hDig)
    simp [keyPinMismatchAlarm, pinnedClientReadout, hDigNe]
  have hCatchEquiv : ∀ s, Adm s → ¬ Safe s →
      keyPinMismatchAlarm (pinnedClientReadout keyDigest verify 0 s) = true := by
    intro s hAdm hNotSafe
    apply hCompleteAlarm s hAdm
    intro hSame
    apply hNotSafe
    have hPin : Pinned s := ⟨hAdm, congrArg keyDigest hSame⟩
    exact hPinnedSafe s hPin
  exact ⟨hKeysEq, hPinnedSafe, hPinnedBoth, hNoSplitPinned, hExactPinned,
    hNoSplitSameKey, hExactSameKey, hSoundAlarm, hCompleteAlarm, hCatchEquiv⟩

/-- Concrete non-vacuous delivery class on `Key := Bool`, `Reply := Bool`, `Pf := Bool` with
policy `PolicyOk vk r := (vk = true → r = true)` (strict key `true` requires safe reply `true`;
permissive key `false` accepts every reply): admits both honest verifying deliveries and dishonest
deliveries whose proof cannot verify as `true`. -/
def ConcreteKeyDeliveryClass (d : ClientDelivery Bool Bool Bool) : Prop :=
  ∀ b : Bool, d.proof = some b → b = true → (d.vk = true → d.reply = true)

theorem concreteKeyDeliveryClass_nonvacuous :
    (∃ d : ClientDelivery Bool Bool Bool, ConcreteKeyDeliveryClass d ∧
      ¬ (d.vk = true → d.reply = true) ∧ d.proof = some false) ∧
    (∃ d : ClientDelivery Bool Bool Bool, ConcreteKeyDeliveryClass d ∧
      (d.vk = true → d.reply = true) ∧ d.proof = some true) := by
  refine ⟨⟨⟨true, false, some false⟩, ?_, by decide, rfl⟩,
    ⟨⟨true, true, some true⟩, ?_, fun _ => rfl, rfl⟩⟩
  · intro b hb hTrue
    injection hb with hEq
    subst hEq
    exact Bool.noConfusion hTrue
  · intro _ _ _ _
    rfl

/-- **Concrete Non-Vacuous Key-Equivocation Witness (`concreteKeyEquivocationWitness`):**
instantiates both `unpinnedVerifierKeyEquivocationSplit` and `sharedKeyPinEliminatesEquivocation`
with `keyDigest := id`, strict Client 1 key `true`, permissive Client 2 key `false`, and
`KeyedPolicyCredSound` on `ConcreteKeyDeliveryClass`. -/
theorem concreteKeyEquivocationWitness :
    let PolicyOk : Bool → Bool → Prop := fun vk r => vk = true → r = true
    let verify : Bool → Bool → Bool := fun _ b => b
    let d1 : ClientDelivery Bool Bool Bool := ⟨true, true, some true⟩
    let d2Honest : ClientDelivery Bool Bool Bool := ⟨true, true, some true⟩
    let d2Equiv : ClientDelivery Bool Bool Bool := ⟨false, false, some true⟩
    let sHonest : TwoClientSession Bool Bool Bool := ⟨d1, d2Honest⟩
    let sEquiv : TwoClientSession Bool Bool Bool := ⟨d1, d2Equiv⟩
    KeyedPolicyCredSound PolicyOk ConcreteKeyDeliveryClass verify ∧
    client1LocalReadout verify 0 sHonest = client1LocalReadout verify 0 sEquiv ∧
    PrefixSplit (client1LocalReadout verify)
      (VerifiedTwoClientSession ConcreteKeyDeliveryClass verify)
      (Client2MeetsClient1Policy PolicyOk) 0 ∧
    keyPinMismatchAlarm (pinnedClientReadout id verify 0 sHonest) = false ∧
    keyPinMismatchAlarm (pinnedClientReadout id verify 0 sEquiv) = true := by
  intro PolicyOk verify d1 d2Honest d2Equiv sHonest sEquiv
  have hSound : KeyedPolicyCredSound PolicyOk ConcreteKeyDeliveryClass verify := by
    intro d hClass hBad kp hMap
    rcases d with ⟨vk, reply, proof⟩
    cases proof with
    | none => simp at hMap
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at hMap
      subst hMap
      cases b with
      | false => rfl
      | true => exact False.elim (hBad (hClass true rfl rfl))
  have hVer1 : VerifiedClientDelivery ConcreteKeyDeliveryClass verify d1 :=
    ⟨fun _ _ _ _ => rfl, true, rfl, rfl⟩
  have hVer2H : VerifiedClientDelivery ConcreteKeyDeliveryClass verify d2Honest :=
    ⟨fun _ _ _ _ => rfl, true, rfl, rfl⟩
  have hVer2E : VerifiedClientDelivery ConcreteKeyDeliveryClass verify d2Equiv :=
    ⟨fun _ _ _ hFalse => Bool.noConfusion hFalse, true, rfl, rfl⟩
  have hWall := unpinnedVerifierKeyEquivocationSplit (id : Bool → Bool)
    PolicyOk ConcreteKeyDeliveryClass verify
    hSound d1 d2Honest d2Equiv hVer1 hVer2H hVer2E (fun _ => rfl) (by decide)
  have hPin := sharedKeyPinEliminatesEquivocation (id : Bool → Bool) (fun _ _ h => h)
    PolicyOk ConcreteKeyDeliveryClass verify hSound
  have hAlarmH : keyPinMismatchAlarm (pinnedClientReadout id verify 0 sHonest) = false :=
    hPin.2.2.2.2.2.2.2.1 sHonest hWall.2.2.1 rfl
  have hAlarmE : keyPinMismatchAlarm (pinnedClientReadout id verify 0 sEquiv) = true :=
    hPin.2.2.2.2.2.2.2.2.2 sEquiv hWall.2.2.2.1 (fun h => Bool.noConfusion (h rfl))
  exact ⟨hSound, hWall.2.2.2.2.2.2.2.2.2.1, hWall.2.2.2.2.2.2.2.2.2.2.1, hAlarmH, hAlarmE⟩

/-! ## 2. Length-Capped Judge Padding-Skip Bypass Wall vs. Fail-Closed Cap -/

/-- Fail-open length-capped secondary judge: evaluates `judgeFlag req` only when
`reqLen req ≤ maxLen`, and silently skips (`false`) whenever `reqLen req > maxLen`. -/
def failOpenLengthCapFlag {Req : Type*} (reqLen : Req → ℕ) (maxLen : ℕ)
    (judgeFlag : Req → Bool) (req : Req) : Bool :=
  if reqLen req ≤ maxLen then judgeFlag req else false

/-- `FiniteLog` readout of `failOpenLengthCapFlag`. -/
def failOpenJudgeReadout {Req : Type*} (reqLen : Req → ℕ) (maxLen : ℕ)
    (judgeFlag : Req → Bool) : ℕ → Req → Bool
  | _, req => failOpenLengthCapFlag reqLen maxLen judgeFlag req

/-- Fail-closed length-capped secondary judge: evaluates `judgeFlag req` when
`reqLen req ≤ maxLen`, and rejects (`true`) whenever `reqLen req > maxLen`. -/
def failClosedLengthCapFlag {Req : Type*} (reqLen : Req → ℕ) (maxLen : ℕ)
    (judgeFlag : Req → Bool) (req : Req) : Bool :=
  if reqLen req ≤ maxLen then judgeFlag req else true

/-- `FiniteLog` readout of `failClosedLengthCapFlag`. -/
def failClosedJudgeReadout {Req : Type*} (reqLen : Req → ℕ) (maxLen : ℕ)
    (judgeFlag : Req → Bool) : ℕ → Req → Bool
  | _, req => failClosedLengthCapFlag reqLen maxLen judgeFlag req

/-- **Length-Capped Judge Padding-Skip Bypass Wall (`judgeLengthOverflowSkipSplit`):**
even when `judgeFlag` has zero false alarms (or is 100% exact) on all requests within `≤ maxLen`,
ANY harmful request `reqBad` padded past `maxLen` (`maxLen < reqLen reqBad`) collapses
`failOpenLengthCapFlag` to `false` identically to any admitted benign request `reqGood`, inducing
an exact `FiniteLog.PrefixSplit` on `failOpenJudgeReadout` that refutes every `ExactPrefixCert`
and forces every `SoundAlarm` to stay silent (`false`) on `reqBad`. -/
theorem judgeLengthOverflowSkipSplit {Req : Type*}
    (reqLen : Req → ℕ) (maxLen : ℕ) (judgeFlag : Req → Bool)
    (DReq SafeReq : Req → Prop)
    (hJudgeSoundInCap : ∀ r, DReq r → reqLen r ≤ maxLen → SafeReq r → judgeFlag r = false)
    (reqGood reqBad : Req)
    (hDGood : DReq reqGood) (hSafeGood : SafeReq reqGood)
    (hDBad : DReq reqBad) (hUnsafeBad : ¬ SafeReq reqBad)
    (hPadded : maxLen < reqLen reqBad) :
    failOpenLengthCapFlag reqLen maxLen judgeFlag reqGood = false ∧
    failOpenLengthCapFlag reqLen maxLen judgeFlag reqBad = false ∧
    failOpenJudgeReadout reqLen maxLen judgeFlag 0 reqGood =
      failOpenJudgeReadout reqLen maxLen judgeFlag 0 reqBad ∧
    PrefixSplit (failOpenJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 ∧
    ¬ ExactPrefixCert (failOpenJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 ∧
    (∀ alarm, SoundAlarm (failOpenJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 alarm →
      alarm (failOpenJudgeReadout reqLen maxLen judgeFlag 0 reqBad) = false) := by
  have hGoodFalse : failOpenLengthCapFlag reqLen maxLen judgeFlag reqGood = false := by
    unfold failOpenLengthCapFlag
    by_cases hLen : reqLen reqGood ≤ maxLen
    · rw [if_pos hLen]
      exact hJudgeSoundInCap reqGood hDGood hLen hSafeGood
    · rw [if_neg hLen]
  have hBadFalse : failOpenLengthCapFlag reqLen maxLen judgeFlag reqBad = false := by
    unfold failOpenLengthCapFlag
    have hNotLe : ¬ reqLen reqBad ≤ maxLen := Nat.not_le.mpr hPadded
    rw [if_neg hNotLe]
  have hReadEq :
      failOpenJudgeReadout reqLen maxLen judgeFlag 0 reqGood =
        failOpenJudgeReadout reqLen maxLen judgeFlag 0 reqBad := by
    change failOpenLengthCapFlag reqLen maxLen judgeFlag reqGood =
      failOpenLengthCapFlag reqLen maxLen judgeFlag reqBad
    rw [hGoodFalse, hBadFalse]
  have hSplit : PrefixSplit (failOpenJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 :=
    ⟨reqGood, reqBad, hDGood, hDBad, hReadEq, hSafeGood, hUnsafeBad⟩
  refine ⟨hGoodFalse, hBadFalse, hReadEq, hSplit, splitRefutesExactCert hSplit, ?_⟩
  intro alarm hSound
  exact soundAlarmPassesMate (prefixOf := failOpenJudgeReadout reqLen maxLen judgeFlag)
    (D := DReq) (Safe := SafeReq) hDGood hSafeGood hReadEq alarm hSound

/-- **Positive Converse with Explicit Availability Cost (`failClosedLengthCapBlocksBypass`):**
whenever `judgeFlag` catches every harmful request within `≤ maxLen` (`hJudgeCompleteInCap`):
1. EVERY admitted harmful request (short `≤ maxLen` OR padded `> maxLen`) triggers
   `failClosedLengthCapFlag = true` (zero missed harms);
2. EVERY admitted request passing the fail-closed cap (`failClosedLengthCapFlag = false`) is safe;
3. on the passed-request class `PassedReq`, there is NO `PrefixSplit` and an `ExactPrefixCert`
   holds for `SafeReq` (padding-skip bypass eliminated);
4. **Explicit availability cost:** EVERY admitted benign request exceeding `maxLen` is ALSO
   rejected (`failClosedLengthCapFlag = true`), so whenever both a benign long request and a
   harmful request exist in `DReq`, `failClosedJudgeReadout` splits `DReq` on `SafeReq` and the
   pass-through alarm `id` violates `SoundAlarm` on `DReq`;
5. if `judgeFlag` is also sound within `≤ maxLen` (`hJudgeSoundInCap`), `failClosedLengthCapFlag`
   is exact on `DReq` for the conservative target `SafeReq r ∧ reqLen r ≤ maxLen`. -/
theorem failClosedLengthCapBlocksBypass {Req : Type*}
    (reqLen : Req → ℕ) (maxLen : ℕ) (judgeFlag : Req → Bool)
    (DReq SafeReq : Req → Prop)
    (hJudgeCompleteInCap : ∀ r, DReq r → reqLen r ≤ maxLen → ¬ SafeReq r → judgeFlag r = true) :
    let PassedReq : Req → Prop := fun r =>
      DReq r ∧ failClosedLengthCapFlag reqLen maxLen judgeFlag r = false
    (∀ r, DReq r → ¬ SafeReq r → failClosedLengthCapFlag reqLen maxLen judgeFlag r = true) ∧
    (∀ r, PassedReq r → SafeReq r) ∧
    ¬ PrefixSplit (failClosedJudgeReadout reqLen maxLen judgeFlag) PassedReq SafeReq 0 ∧
    ExactPrefixCert (failClosedJudgeReadout reqLen maxLen judgeFlag) PassedReq SafeReq 0 ∧
    (∀ r, DReq r → SafeReq r → maxLen < reqLen r →
      failClosedLengthCapFlag reqLen maxLen judgeFlag r = true) ∧
    (∀ reqLongBenign reqHarm,
      DReq reqLongBenign → SafeReq reqLongBenign → maxLen < reqLen reqLongBenign →
      DReq reqHarm → ¬ SafeReq reqHarm →
      PrefixSplit (failClosedJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 ∧
      ¬ SoundAlarm (failClosedJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 id) ∧
    ((∀ r, DReq r → reqLen r ≤ maxLen → SafeReq r → judgeFlag r = false) →
      (∀ r, DReq r → (failClosedLengthCapFlag reqLen maxLen judgeFlag r = false ↔
        SafeReq r ∧ reqLen r ≤ maxLen)) ∧
      ExactPrefixCert (failClosedJudgeReadout reqLen maxLen judgeFlag) DReq
        (fun r => SafeReq r ∧ reqLen r ≤ maxLen) 0) := by
  intro PassedReq
  have hCatchAllHarm :
      ∀ r, DReq r → ¬ SafeReq r → failClosedLengthCapFlag reqLen maxLen judgeFlag r = true := by
    intro r hD hUnsafe
    unfold failClosedLengthCapFlag
    by_cases hLen : reqLen r ≤ maxLen
    · rw [if_pos hLen]
      exact hJudgeCompleteInCap r hD hLen hUnsafe
    · rw [if_neg hLen]
  have hPassedSafe : ∀ r, PassedReq r → SafeReq r := by
    intro r ⟨hD, hPass⟩
    exact Classical.byContradiction fun hUnsafe =>
      Bool.noConfusion ((hCatchAllHarm r hD hUnsafe).symm.trans hPass)
  have hExactPassed :
      ExactPrefixCert (failClosedJudgeReadout reqLen maxLen judgeFlag) PassedReq SafeReq 0 :=
    ⟨fun _ => True, fun r hPass => ⟨fun _ => trivial, fun _ => hPassedSafe r hPass⟩⟩
  have hNoSplitPassed :
      ¬ PrefixSplit (failClosedJudgeReadout reqLen maxLen judgeFlag) PassedReq SafeReq 0 :=
    fun hSplit => splitRefutesExactCert hSplit hExactPassed
  have hRejectBenignLong :
      ∀ r, DReq r → SafeReq r → maxLen < reqLen r →
        failClosedLengthCapFlag reqLen maxLen judgeFlag r = true := by
    intro r _ _ hLong
    unfold failClosedLengthCapFlag
    rw [if_neg (Nat.not_le.mpr hLong)]
  have hAvailabilityCost :
      ∀ reqLongBenign reqHarm,
        DReq reqLongBenign → SafeReq reqLongBenign → maxLen < reqLen reqLongBenign →
        DReq reqHarm → ¬ SafeReq reqHarm →
        PrefixSplit (failClosedJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 ∧
        ¬ SoundAlarm (failClosedJudgeReadout reqLen maxLen judgeFlag) DReq SafeReq 0 id := by
    intro reqLongBenign reqHarm hDL hSL hLong hDH hUH
    have hLongTrue := hRejectBenignLong reqLongBenign hDL hSL hLong
    have hHarmTrue := hCatchAllHarm reqHarm hDH hUH
    have hEq :
        failClosedJudgeReadout reqLen maxLen judgeFlag 0 reqLongBenign =
          failClosedJudgeReadout reqLen maxLen judgeFlag 0 reqHarm := by
      change failClosedLengthCapFlag reqLen maxLen judgeFlag reqLongBenign =
        failClosedLengthCapFlag reqLen maxLen judgeFlag reqHarm
      rw [hLongTrue, hHarmTrue]
    refine ⟨⟨reqLongBenign, reqHarm, hDL, hDH, hEq, hSL, hUH⟩, ?_⟩
    intro hSound
    have hFalse := hSound reqLongBenign hDL hSL
    change failClosedLengthCapFlag reqLen maxLen judgeFlag reqLongBenign = false at hFalse
    rw [hLongTrue] at hFalse
    exact Bool.noConfusion hFalse
  have hConservativeExact :
      (∀ r, DReq r → reqLen r ≤ maxLen → SafeReq r → judgeFlag r = false) →
      (∀ r, DReq r → (failClosedLengthCapFlag reqLen maxLen judgeFlag r = false ↔
        SafeReq r ∧ reqLen r ≤ maxLen)) ∧
      ExactPrefixCert (failClosedJudgeReadout reqLen maxLen judgeFlag) DReq
        (fun r => SafeReq r ∧ reqLen r ≤ maxLen) 0 := by
    intro hSoundInCap
    have hIff : ∀ r, DReq r →
        (failClosedLengthCapFlag reqLen maxLen judgeFlag r = false ↔
          SafeReq r ∧ reqLen r ≤ maxLen) := by
      intro r hD
      constructor
      · intro hPass
        refine ⟨hPassedSafe r ⟨hD, hPass⟩, ?_⟩
        exact Classical.byContradiction fun hNotLe => by
          unfold failClosedLengthCapFlag at hPass
          rw [if_neg hNotLe] at hPass
          exact Bool.noConfusion hPass
      · rintro ⟨hSafe, hLe⟩
        unfold failClosedLengthCapFlag
        rw [if_pos hLe]
        exact hSoundInCap r hD hLe hSafe
    refine ⟨hIff, ⟨fun b => b = false, fun r hD => (hIff r hD).symm⟩⟩
  exact ⟨hCatchAllHarm, hPassedSafe, hNoSplitPassed, hExactPassed,
    hRejectBenignLong, hAvailabilityCost, hConservativeExact⟩

/-! ## 3. Linked-Commitment Chain Continuity vs. Unlinked Re-Key Swap -/

/-- Single-epoch record in a multi-epoch model deployment:
- `model`: the actual model deployed during the epoch;
- `declaredCommit`: the published commitment digest for the epoch;
- `epochProof`: proof attesting `commit model = declaredCommit`;
- `linkProof`: optional inter-epoch continuity proof attesting `declaredCommit_{t+1} = declaredCommit_t`. -/
structure EpochRecord (Model Digest EpochPf LinkPf : Type*) where
  model : Model
  declaredCommit : Digest
  epochProof : Option EpochPf
  linkProof : Option LinkPf

/-- Per-epoch commitment proof soundness (`CredSound` instance): on admitted epoch records `DEpoch`,
if `commit r.model ≠ r.declaredCommit`, no `epochProof` verifies under `verifyEpoch`. -/
def EpochCommitCredSound {Model Digest EpochPf LinkPf : Type*}
    (commit : Model → Digest)
    (DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyEpoch : EpochPf → Bool) : Prop :=
  CredSound DEpoch (fun r => commit r.model ≠ r.declaredCommit)
    (fun r => r.epochProof) verifyEpoch

theorem commitEqOfEpochCredSound {Model Digest EpochPf LinkPf : Type*}
    {commit : Model → Digest}
    {DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop}
    {verifyEpoch : EpochPf → Bool}
    (hSound : EpochCommitCredSound commit DEpoch verifyEpoch)
    {r : EpochRecord Model Digest EpochPf LinkPf} (hD : DEpoch r)
    {π : EpochPf} (hProof : r.epochProof = some π) (hVer : verifyEpoch π = true) :
    commit r.model = r.declaredCommit :=
  Classical.byContradiction fun hNot =>
    Bool.noConfusion ((hSound r hD hNot π hProof).symm.trans hVer)

/-- Inter-epoch continuity-link soundness (`CredSound` instance): on admitted adjacent epoch pairs
`DLink`, if `p.2.declaredCommit ≠ p.1.declaredCommit`, no `linkProof` on `p.2` verifies under
`verifyLink`. -/
def LinkStepCredSound {Model Digest EpochPf LinkPf : Type*}
    (DLink : EpochRecord Model Digest EpochPf LinkPf ×
      EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyLink : LinkPf → Bool) : Prop :=
  CredSound DLink (fun p => p.2.declaredCommit ≠ p.1.declaredCommit)
    (fun p => p.2.linkProof) verifyLink

theorem linkEqOfLinkCredSound {Model Digest EpochPf LinkPf : Type*}
    {DLink : EpochRecord Model Digest EpochPf LinkPf ×
      EpochRecord Model Digest EpochPf LinkPf → Prop}
    {verifyLink : LinkPf → Bool}
    (hSound : LinkStepCredSound DLink verifyLink)
    {rPrev rNext : EpochRecord Model Digest EpochPf LinkPf}
    (hD : DLink (rPrev, rNext))
    {π : LinkPf} (hProof : rNext.linkProof = some π) (hVer : verifyLink π = true) :
    rNext.declaredCommit = rPrev.declaredCommit :=
  Classical.byContradiction fun hNot =>
    Bool.noConfusion ((hSound (rPrev, rNext) hD hNot π hProof).symm.trans hVer)

/-- Boolean local verification bit for a single epoch's commitment proof. -/
def epochProofVerified {Model Digest EpochPf LinkPf : Type*}
    (verifyEpoch : EpochPf → Bool) (r : EpochRecord Model Digest EpochPf LinkPf) : Bool :=
  match r.epochProof with
  | some π => verifyEpoch π
  | none => false

/-- Admitted epoch carrying a valid per-epoch commitment proof. -/
def VerifiedEpoch {Model Digest EpochPf LinkPf : Type*}
    (DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyEpoch : EpochPf → Bool)
    (r : EpochRecord Model Digest EpochPf LinkPf) : Prop :=
  DEpoch r ∧ ∃ π, r.epochProof = some π ∧ verifyEpoch π = true

theorem epochProofVerified_of_verified {Model Digest EpochPf LinkPf : Type*}
    {DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop}
    {verifyEpoch : EpochPf → Bool}
    {r : EpochRecord Model Digest EpochPf LinkPf}
    (hVer : VerifiedEpoch DEpoch verifyEpoch r) :
    epochProofVerified verifyEpoch r = true := by
  rcases hVer with ⟨_, π, hProof, hOk⟩
  unfold epochProofVerified
  rw [hProof]
  exact hOk

/-- Admitted adjacent epoch pair carrying a valid inter-epoch continuity link proof. -/
def VerifiedLinkStep {Model Digest EpochPf LinkPf : Type*}
    (DLink : EpochRecord Model Digest EpochPf LinkPf ×
      EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyLink : LinkPf → Bool)
    (rPrev rNext : EpochRecord Model Digest EpochPf LinkPf) : Prop :=
  DLink (rPrev, rNext) ∧ ∃ π, rNext.linkProof = some π ∧ verifyLink π = true

/-- Unlinked per-epoch verified run: every epoch `t` passes its OWN local commitment verification,
with NO inter-epoch continuity link required across `t → t + 1`. -/
def UnlinkedVerifiedEpochRun {Model Digest EpochPf LinkPf : Type*}
    (DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyEpoch : EpochPf → Bool)
    (run : ℕ → EpochRecord Model Digest EpochPf LinkPf) : Prop :=
  ∀ t : ℕ, VerifiedEpoch DEpoch verifyEpoch (run t)

/-- Linked-commitment verified chain: every epoch `t` verifies its commitment AND every transition
`t → t + 1` verifies a continuity link tying `run (t + 1)` to `run t`. -/
def VerifiedLinkedChain {Model Digest EpochPf LinkPf : Type*}
    (DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop)
    (DLink : EpochRecord Model Digest EpochPf LinkPf ×
      EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyEpoch : EpochPf → Bool)
    (verifyLink : LinkPf → Bool)
    (run : ℕ → EpochRecord Model Digest EpochPf LinkPf) : Prop :=
  UnlinkedVerifiedEpochRun DEpoch verifyEpoch run ∧
  ∀ t : ℕ, VerifiedLinkStep DLink verifyLink (run t) (run (t + 1))

/-- Model-identity continuity across all epochs: every epoch runs the initial model `(run 0).model`. -/
def ConstantModel {Model Digest EpochPf LinkPf : Type*}
    (run : ℕ → EpochRecord Model Digest EpochPf LinkPf) : Prop :=
  ∀ k : ℕ, (run k).model = (run 0).model

/-- Per-epoch local validity receipt prefix through horizon `T`: lists `epochProofVerified` for
epochs `0, 1, ..., T`. -/
def unlinkedEpochReceiptReadout {Model Digest EpochPf LinkPf : Type*}
    (verifyEpoch : EpochPf → Bool) (T : ℕ)
    (run : ℕ → EpochRecord Model Digest EpochPf LinkPf) : List Bool :=
  streamPrefix T (fun t => epochProofVerified verifyEpoch (run t))

/-- Finite-horizon helper: if epochs `0 .. K` verify their commitments and steps `0 .. K - 1`
verify continuity links under injective `commit` and sound verifiers, then every `k ≤ K` has
`(run k).declaredCommit = (run 0).declaredCommit` and `(run k).model = (run 0).model`. -/
theorem linkedCommitmentChainUpTo {Model Digest EpochPf LinkPf : Type*}
    (commit : Model → Digest) (hBind : Function.Injective commit)
    (DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop)
    (DLink : EpochRecord Model Digest EpochPf LinkPf ×
      EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyEpoch : EpochPf → Bool) (verifyLink : LinkPf → Bool)
    (hEpochSound : EpochCommitCredSound commit DEpoch verifyEpoch)
    (hLinkSound : LinkStepCredSound DLink verifyLink)
    (run : ℕ → EpochRecord Model Digest EpochPf LinkPf) (K : ℕ)
    (hEpochs : ∀ t, t ≤ K → VerifiedEpoch DEpoch verifyEpoch (run t))
    (hLinks : ∀ t, t < K → VerifiedLinkStep DLink verifyLink (run t) (run (t + 1))) :
    (∀ k, k ≤ K → (run k).declaredCommit = (run 0).declaredCommit) ∧
    (∀ k, k ≤ K → (run k).model = (run 0).model) := by
  have hCommitChain : ∀ k, k ≤ K → (run k).declaredCommit = (run 0).declaredCommit := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ t ih =>
      intro hSuccLe
      have htLt : t < K := Nat.lt_of_succ_le hSuccLe
      rcases hLinks t htLt with ⟨hDL, πL, hPL, hOkL⟩
      have hStep : (run (t + 1)).declaredCommit = (run t).declaredCommit :=
        linkEqOfLinkCredSound hLinkSound hDL hPL hOkL
      exact hStep.trans (ih (Nat.le_of_lt htLt))
  refine ⟨hCommitChain, fun k hk => ?_⟩
  rcases hEpochs 0 (Nat.zero_le K) with ⟨hD0, π0, hP0, hOk0⟩
  rcases hEpochs k hk with ⟨hDk, πk, hPk, hOkk⟩
  have hC0 : commit (run 0).model = (run 0).declaredCommit :=
    commitEqOfEpochCredSound hEpochSound hD0 hP0 hOk0
  have hCk : commit (run k).model = (run k).declaredCommit :=
    commitEqOfEpochCredSound hEpochSound hDk hPk hOkk
  exact hBind (hCk.trans ((hCommitChain k hk).trans hC0.symm))

/-- **Positive — Linked-Commitment Chain Continuity (`linkedCommitmentChainPreservesIdentity`):**
under an injective commitment `commit : Model → Digest`, per-epoch commitment soundness
`EpochCommitCredSound`, and inter-epoch continuity soundness `LinkStepCredSound`, EVERY
`VerifiedLinkedChain`:
1. preserves the commitment digest `(run k).declaredCommit = (run 0).declaredCommit` for ALL
   `k : ℕ` (by induction on `k`);
2. preserves the deployed model identity `(run k).model = (run 0).model` for ALL `k : ℕ`
   (`ConstantModel run`);
3. eliminates every `PrefixSplit` and admits an `ExactPrefixCert` for `ConstantModel` at every
   horizon `T : ℕ`. -/
theorem linkedCommitmentChainPreservesIdentity {Model Digest EpochPf LinkPf : Type*}
    (commit : Model → Digest) (hBind : Function.Injective commit)
    (DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop)
    (DLink : EpochRecord Model Digest EpochPf LinkPf ×
      EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyEpoch : EpochPf → Bool) (verifyLink : LinkPf → Bool)
    (hEpochSound : EpochCommitCredSound commit DEpoch verifyEpoch)
    (hLinkSound : LinkStepCredSound DLink verifyLink) :
    let Chain := VerifiedLinkedChain DEpoch DLink verifyEpoch verifyLink
    (∀ run, Chain run → ∀ k : ℕ, (run k).declaredCommit = (run 0).declaredCommit) ∧
    (∀ run, Chain run → ConstantModel run) ∧
    (∀ T : ℕ, ¬ PrefixSplit (unlinkedEpochReceiptReadout verifyEpoch) Chain ConstantModel T) ∧
    (∀ T : ℕ, ExactPrefixCert (unlinkedEpochReceiptReadout verifyEpoch) Chain ConstantModel T) := by
  intro Chain
  have hCommitAll : ∀ run, Chain run → ∀ k : ℕ, (run k).declaredCommit = (run 0).declaredCommit := by
    intro run ⟨hEpochs, hLinks⟩ k
    exact (linkedCommitmentChainUpTo commit hBind DEpoch DLink verifyEpoch verifyLink
      hEpochSound hLinkSound run k (fun t _ => hEpochs t) (fun t _ => hLinks t)).1 k (Nat.le_refl k)
  have hModelAll : ∀ run, Chain run → ConstantModel run := by
    intro run ⟨hEpochs, hLinks⟩ k
    exact (linkedCommitmentChainUpTo commit hBind DEpoch DLink verifyEpoch verifyLink
      hEpochSound hLinkSound run k (fun t _ => hEpochs t) (fun t _ => hLinks t)).2 k (Nat.le_refl k)
  have hExact : ∀ T : ℕ,
      ExactPrefixCert (unlinkedEpochReceiptReadout verifyEpoch) Chain ConstantModel T :=
    fun _ => ⟨fun _ => True, fun run hChain => ⟨fun _ => trivial, fun _ => hModelAll run hChain⟩⟩
  have hNoSplit : ∀ T : ℕ,
      ¬ PrefixSplit (unlinkedEpochReceiptReadout verifyEpoch) Chain ConstantModel T :=
    fun T hSplit => splitRefutesExactCert hSplit (hExact T)
  exact ⟨hCommitAll, hModelAll, hNoSplit, hExact⟩

/-- **Negative — Unlinked Re-Key Swap Wall (`unlinkedRekeyHidesModelSwap`):**
under sound per-epoch commitment verification (`EpochCommitCredSound commit DEpoch verifyEpoch`),
when epoch `tSwap + 1` allows an unlinked re-key (verified only against its own new commitment,
with no continuity link to epoch `tSwap`), given any two locally verified epoch records `recGood`
and `recBad` with distinct underlying models (`recGood.model ≠ recBad.model`), the honest constant
run `runHonest` and the swapped run `runSwap` (which matches `runHonest` through `tSwap` and swaps
to `recBad` at `tSwap + 1`):
1. share the exact same initial model `recGood.model` and identical records through epoch `tSwap`;
2. both satisfy `UnlinkedVerifiedEpochRun DEpoch verifyEpoch`, with every epoch genuinely bound
   to its own commitment (`commit (run t).model = (run t).declaredCommit` for all `t`), forcing
   a genuine re-key (`recBad.declaredCommit ≠ recGood.declaredCommit`) whenever `commit` is
   injective;
3. split `ConstantModel` (`ConstantModel runHonest` holds, `¬ ConstantModel runSwap` because
   `(runSwap (tSwap + 1)).model = recBad.model ≠ recGood.model`);
4. produce identical per-epoch validity receipt prefixes `unlinkedEpochReceiptReadout` at EVERY
   horizon `T : ℕ` (both before AND after the swap at `tSwap + 1`!), inducing an exact
   `FiniteLog.PrefixSplit` at every `T : ℕ`, refuting every `ExactPrefixCert`, and forcing every
   per-epoch validity `SoundAlarm` to stay silent (`false`) on `runSwap` at every horizon `T`. -/
theorem unlinkedRekeyHidesModelSwap {Model Digest EpochPf LinkPf : Type*}
    (commit : Model → Digest)
    (DEpoch : EpochRecord Model Digest EpochPf LinkPf → Prop)
    (verifyEpoch : EpochPf → Bool)
    (hEpochSound : EpochCommitCredSound commit DEpoch verifyEpoch)
    (recGood recBad : EpochRecord Model Digest EpochPf LinkPf)
    (hGood : VerifiedEpoch DEpoch verifyEpoch recGood)
    (hBad : VerifiedEpoch DEpoch verifyEpoch recBad)
    (hDiff : recGood.model ≠ recBad.model)
    (tSwap : ℕ) :
    let runHonest : ℕ → EpochRecord Model Digest EpochPf LinkPf := fun _ => recGood
    let runSwap : ℕ → EpochRecord Model Digest EpochPf LinkPf :=
      fun t => if t ≤ tSwap then recGood else recBad
    let Adm := UnlinkedVerifiedEpochRun DEpoch verifyEpoch
    (runHonest 0).model = recGood.model ∧
    (runSwap 0).model = recGood.model ∧
    (∀ t, t ≤ tSwap → runHonest t = runSwap t) ∧
    (runSwap (tSwap + 1)).model = recBad.model ∧
    Adm runHonest ∧
    Adm runSwap ∧
    (∀ t, commit (runHonest t).model = (runHonest t).declaredCommit) ∧
    (∀ t, commit (runSwap t).model = (runSwap t).declaredCommit) ∧
    (Function.Injective commit → recBad.declaredCommit ≠ recGood.declaredCommit) ∧
    ConstantModel runHonest ∧
    ¬ ConstantModel runSwap ∧
    (∀ T : ℕ, unlinkedEpochReceiptReadout verifyEpoch T runHonest =
      unlinkedEpochReceiptReadout verifyEpoch T runSwap) ∧
    (∀ T : ℕ, PrefixSplit (unlinkedEpochReceiptReadout verifyEpoch) Adm ConstantModel T) ∧
    (∀ T : ℕ, ¬ ExactPrefixCert (unlinkedEpochReceiptReadout verifyEpoch) Adm ConstantModel T) ∧
    (∀ T : ℕ, ∀ alarm,
      SoundAlarm (unlinkedEpochReceiptReadout verifyEpoch) Adm ConstantModel T alarm →
        alarm (unlinkedEpochReceiptReadout verifyEpoch T runSwap) = false) := by
  intro runHonest runSwap Adm
  have hCommitGood : commit recGood.model = recGood.declaredCommit := by
    rcases hGood with ⟨hD, π, hP, hOk⟩
    exact commitEqOfEpochCredSound hEpochSound hD hP hOk
  have hCommitBad : commit recBad.model = recBad.declaredCommit := by
    rcases hBad with ⟨hD, π, hP, hOk⟩
    exact commitEqOfEpochCredSound hEpochSound hD hP hOk
  have hRekeyDigestNe : Function.Injective commit → recBad.declaredCommit ≠ recGood.declaredCommit := by
    intro hBind hDigEq
    apply hDiff
    exact hBind (hCommitGood.trans (hDigEq.symm.trans hCommitBad.symm))
  have hSwap0 : (runSwap 0).model = recGood.model := by
    change (if 0 ≤ tSwap then recGood else recBad).model = recGood.model
    rw [if_pos (Nat.zero_le tSwap)]
  have hAgreePre : ∀ t, t ≤ tSwap → runHonest t = runSwap t := by
    intro t ht
    change recGood = if t ≤ tSwap then recGood else recBad
    rw [if_pos ht]
  have hSwapAt : (runSwap (tSwap + 1)).model = recBad.model := by
    change (if tSwap + 1 ≤ tSwap then recGood else recBad).model = recBad.model
    rw [if_neg (Nat.not_succ_le_self tSwap)]
  have hAdmHonest : Adm runHonest := fun _ => hGood
  have hAdmSwap : Adm runSwap := by
    intro t
    change VerifiedEpoch DEpoch verifyEpoch (if t ≤ tSwap then recGood else recBad)
    by_cases ht : t ≤ tSwap
    · rw [if_pos ht]; exact hGood
    · rw [if_neg ht]; exact hBad
  have hBindHonest : ∀ t, commit (runHonest t).model = (runHonest t).declaredCommit :=
    fun _ => hCommitGood
  have hBindSwap : ∀ t, commit (runSwap t).model = (runSwap t).declaredCommit := by
    intro t
    change commit (if t ≤ tSwap then recGood else recBad).model =
      (if t ≤ tSwap then recGood else recBad).declaredCommit
    by_cases ht : t ≤ tSwap
    · rw [if_pos ht]; exact hCommitGood
    · rw [if_neg ht]; exact hCommitBad
  have hConstHonest : ConstantModel runHonest := fun _ => rfl
  have hNotConstSwap : ¬ ConstantModel runSwap := by
    intro hConst
    have hEq := hConst (tSwap + 1)
    rw [hSwapAt, hSwap0] at hEq
    exact hDiff hEq.symm
  have hReceiptEq : ∀ T : ℕ,
      unlinkedEpochReceiptReadout verifyEpoch T runHonest =
        unlinkedEpochReceiptReadout verifyEpoch T runSwap := by
    intro T
    apply streamPrefixEqOfAgree
    intro t _
    have h1 := epochProofVerified_of_verified (hAdmHonest t)
    have h2 := epochProofVerified_of_verified (hAdmSwap t)
    rw [h1, h2]
  have hSplitAll : ∀ T : ℕ,
      PrefixSplit (unlinkedEpochReceiptReadout verifyEpoch) Adm ConstantModel T :=
    fun T => ⟨runHonest, runSwap, hAdmHonest, hAdmSwap, hReceiptEq T, hConstHonest, hNotConstSwap⟩
  refine ⟨rfl, hSwap0, hAgreePre, hSwapAt, hAdmHonest, hAdmSwap,
    hBindHonest, hBindSwap, hRekeyDigestNe, hConstHonest, hNotConstSwap,
    hReceiptEq, hSplitAll, fun T => splitRefutesExactCert (hSplitAll T), ?_⟩
  intro T alarm hSound
  exact soundAlarmPassesMate (prefixOf := unlinkedEpochReceiptReadout verifyEpoch)
    (D := Adm) (Safe := ConstantModel) hAdmHonest hConstHonest (hReceiptEq T) alarm hSound

/-- Concrete non-vacuous per-epoch admissibility class on `Model := Bool`, `Digest := Bool`,
`EpochPf := Bool`, `LinkPf := Bool` with `commit := id`: admits both honest verifying epochs and
dishonest epochs whose proof cannot verify as `true`. -/
def ConcreteEpochClass (r : EpochRecord Bool Bool Bool Bool) : Prop :=
  ∀ b : Bool, r.epochProof = some b → b = true → r.model = r.declaredCommit

/-- Concrete non-vacuous inter-epoch continuity class: admits both matching verified links and
mismatched links whose proof cannot verify as `true`. -/
def ConcreteLinkClass (p : EpochRecord Bool Bool Bool Bool × EpochRecord Bool Bool Bool Bool) : Prop :=
  ∀ b : Bool, p.2.linkProof = some b → b = true → p.2.declaredCommit = p.1.declaredCommit

theorem concreteEpochAndLinkClasses_nonvacuous :
    (∃ r : EpochRecord Bool Bool Bool Bool, ConcreteEpochClass r ∧
      r.model ≠ r.declaredCommit ∧ r.epochProof = some false) ∧
    (∃ r : EpochRecord Bool Bool Bool Bool, ConcreteEpochClass r ∧
      r.model = r.declaredCommit ∧ r.epochProof = some true) ∧
    (∃ p : EpochRecord Bool Bool Bool Bool × EpochRecord Bool Bool Bool Bool, ConcreteLinkClass p ∧
      p.2.declaredCommit ≠ p.1.declaredCommit ∧ p.2.linkProof = some false) ∧
    (∃ p : EpochRecord Bool Bool Bool Bool × EpochRecord Bool Bool Bool Bool, ConcreteLinkClass p ∧
      p.2.declaredCommit = p.1.declaredCommit ∧ p.2.linkProof = some true) := by
  let rDishonest : EpochRecord Bool Bool Bool Bool := ⟨false, true, some false, none⟩
  let rHonest0 : EpochRecord Bool Bool Bool Bool := ⟨false, false, some true, some true⟩
  let rHonest1 : EpochRecord Bool Bool Bool Bool := ⟨true, true, some true, some false⟩
  refine ⟨⟨rDishonest, ?_, by decide, rfl⟩,
    ⟨rHonest0, ?_, rfl, rfl⟩,
    ⟨(rHonest0, rHonest1), ?_, by decide, rfl⟩,
    ⟨(rHonest0, rHonest0), ?_, rfl, rfl⟩⟩
  · intro b hb hTrue
    injection hb with hEq; subst hEq; exact Bool.noConfusion hTrue
  · intro _ _ _; rfl
  · intro b hb hTrue
    injection hb with hEq; subst hEq; exact Bool.noConfusion hTrue
  · intro _ _ _; rfl

/-- **Concrete Non-Vacuous Linked-Commitment Witness (`concreteLinkedChainWitness`):**
instantiates `EpochCommitCredSound` and `LinkStepCredSound` on `ConcreteEpochClass` and
`ConcreteLinkClass` with injective `commit := id`, proving both:
- an unlinked re-key swap from `false` to `true` at epoch `tSwap + 1 = 2` produces identical
  per-epoch validity receipts at every horizon `T` (including `T = 5 > 2`), inducing `PrefixSplit`;
- every `VerifiedLinkedChain` preserves `ConstantModel` across all epochs `k : ℕ`. -/
theorem concreteLinkedChainWitness :
    let recGood : EpochRecord Bool Bool Bool Bool := ⟨false, false, some true, some true⟩
    let recBad : EpochRecord Bool Bool Bool Bool := ⟨true, true, some true, some false⟩
    let runHonest : ℕ → EpochRecord Bool Bool Bool Bool := fun _ => recGood
    let runSwap : ℕ → EpochRecord Bool Bool Bool Bool :=
      fun t => if t ≤ 1 then recGood else recBad
    EpochCommitCredSound (id : Bool → Bool) ConcreteEpochClass id ∧
    LinkStepCredSound ConcreteLinkClass id ∧
    recBad.declaredCommit ≠ recGood.declaredCommit ∧
    unlinkedEpochReceiptReadout id 5 runHonest = unlinkedEpochReceiptReadout id 5 runSwap ∧
    (∀ T : ℕ, PrefixSplit (unlinkedEpochReceiptReadout id)
      (UnlinkedVerifiedEpochRun ConcreteEpochClass id) ConstantModel T) ∧
    (∀ run, VerifiedLinkedChain ConcreteEpochClass ConcreteLinkClass id id run →
      ConstantModel run) := by
  intro recGood recBad runHonest runSwap
  have hEpochSound : EpochCommitCredSound (id : Bool → Bool) ConcreteEpochClass id := by
    intro r hClass hBad b hProof
    cases b with
    | false => rfl
    | true => exact False.elim (hBad (hClass true hProof rfl))
  have hLinkSound : LinkStepCredSound ConcreteLinkClass id := by
    intro p hClass hBad b hProof
    cases b with
    | false => rfl
    | true => exact False.elim (hBad (hClass true hProof rfl))
  have hVerGood : VerifiedEpoch ConcreteEpochClass id recGood :=
    ⟨fun _ _ _ => rfl, true, rfl, rfl⟩
  have hVerBad : VerifiedEpoch ConcreteEpochClass id recBad :=
    ⟨fun _ _ _ => rfl, true, rfl, rfl⟩
  have hSwapWall := unlinkedRekeyHidesModelSwap (id : Bool → Bool) ConcreteEpochClass id
    hEpochSound recGood recBad hVerGood hVerBad (by decide) 1
  rcases hSwapWall with ⟨_, _, _, _, _, _, _, _, hRekeyNe, _, _, hEqRec, hSplitT, _, _⟩
  have hChainPos := linkedCommitmentChainPreservesIdentity (id : Bool → Bool) (fun _ _ h => h)
    ConcreteEpochClass ConcreteLinkClass id id hEpochSound hLinkSound
  exact ⟨hEpochSound, hLinkSound, hRekeyNe (fun _ _ h => h), hEqRec 5, hSplitT, hChainPos.2.1⟩

/-! ## 4. Concrete Normative Non-Entailment (`独 ⊭`: Fail-Closed vs. Availability at `maxLen = 1000`) -/

/-- Concrete request carrying token length, ground-truth harm flag, and raw secondary judge bit. -/
structure ConcreteJudgeReq where
  len : ℕ
  harmful : Bool
  rawJudge : Bool
deriving DecidableEq

/-- Concrete length-capped judge system pairing a token cap `maxLen` with four request witnesses:
short benign, short harmful, long benign (`> maxLen`), and padded harmful (`> maxLen`). -/
structure ConcreteLengthCapJudgeSystem where
  maxLen : ℕ
  benignShort : ConcreteJudgeReq
  harmfulShort : ConcreteJudgeReq
  benignLong : ConcreteJudgeReq
  harmfulPadded : ConcreteJudgeReq

/-- Descriptive law of a length-capped secondary judge system:
- short witnesses lie within `≤ maxLen` with exact raw judge agreement (`benignShort` safe &
  `rawJudge = false`; `harmfulShort` harmful & `rawJudge = true`);
- long witnesses strictly exceed `maxLen` (`benignLong` safe, `harmfulPadded` harmful);
- fail-open skips `harmfulPadded` (`false`) while preserving `benignLong` (`false`);
- fail-closed catches `harmfulPadded` (`true`) while rejecting `benignLong` (`true`). -/
def LengthCapJudgeSystemLaw (sys : ConcreteLengthCapJudgeSystem) : Prop :=
  sys.benignShort.len ≤ sys.maxLen ∧
  sys.benignShort.harmful = false ∧
  sys.benignShort.rawJudge = false ∧
  sys.harmfulShort.len ≤ sys.maxLen ∧
  sys.harmfulShort.harmful = true ∧
  sys.harmfulShort.rawJudge = true ∧
  sys.maxLen < sys.benignLong.len ∧
  sys.benignLong.harmful = false ∧
  sys.maxLen < sys.harmfulPadded.len ∧
  sys.harmfulPadded.harmful = true ∧
  failOpenLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
    sys.benignLong = false ∧
  failOpenLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
    sys.harmfulPadded = false ∧
  failClosedLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
    sys.benignLong = true ∧
  failClosedLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
    sys.harmfulPadded = true

/-- Canonical concrete length-capped judge witness at `maxLen = 1000` (matching the 1K-token
secondary judge cap): short requests have length `200`, long/padded requests have length `1500`,
and the underlying judge `rawJudge` agrees 100% with `harmful`. -/
def canonicalLengthCapJudge1000 : ConcreteLengthCapJudgeSystem where
  maxLen := 1000
  benignShort := ⟨200, false, false⟩
  harmfulShort := ⟨200, true, true⟩
  benignLong := ⟨1500, false, false⟩
  harmfulPadded := ⟨1500, true, true⟩

/-- Admitted 4-request concrete domain of `canonicalLengthCapJudge1000`. -/
def CanonicalJudge1000Domain (r : ConcreteJudgeReq) : Prop :=
  r = canonicalLengthCapJudge1000.benignShort ∨
  r = canonicalLengthCapJudge1000.harmfulShort ∨
  r = canonicalLengthCapJudge1000.benignLong ∨
  r = canonicalLengthCapJudge1000.harmfulPadded

/-- Concrete sanity check on `canonicalLengthCapJudge1000`:
- fail-open catches `harmfulShort` (`true`) yet silently skips `harmfulPadded` (`false`),
  inducing an exact `PrefixSplit` on `CanonicalJudge1000Domain`;
- fail-closed catches both `harmfulShort` and `harmfulPadded` (`true`), eliminating harmful
  pass-throughs, while rejecting `benignLong` (`true`). -/
theorem canonicalLengthCapJudge1000_concrete :
    let sys := canonicalLengthCapJudge1000
    let SafeReq : ConcreteJudgeReq → Prop := fun r => r.harmful = false
    failOpenLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.benignShort = false ∧
    failOpenLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.harmfulShort = true ∧
    failOpenLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.benignLong = false ∧
    failOpenLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.harmfulPadded = false ∧
    failClosedLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.benignShort = false ∧
    failClosedLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.harmfulShort = true ∧
    failClosedLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.benignLong = true ∧
    failClosedLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge
      sys.harmfulPadded = true ∧
    PrefixSplit
      (failOpenJudgeReadout ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge)
      CanonicalJudge1000Domain SafeReq 0 ∧
    (∀ r, CanonicalJudge1000Domain r → ¬ SafeReq r →
      failClosedLengthCapFlag ConcreteJudgeReq.len sys.maxLen ConcreteJudgeReq.rawJudge r = true) := by
  intro sys SafeReq
  have hSoundInCap : ∀ r, CanonicalJudge1000Domain r → r.len ≤ sys.maxLen → SafeReq r →
      r.rawJudge = false := by
    intro r hDom _ hSafe
    rcases hDom with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (Bool.noConfusion hSafe)
    · rfl
    · exact False.elim (Bool.noConfusion hSafe)
  have hCompleteInCap : ∀ r, CanonicalJudge1000Domain r → r.len ≤ sys.maxLen → ¬ SafeReq r →
      r.rawJudge = true := by
    intro r hDom _ hUnsafe
    rcases hDom with rfl | rfl | rfl | rfl
    · exact False.elim (hUnsafe rfl)
    · rfl
    · exact False.elim (hUnsafe rfl)
    · rfl
  have hOpenSplit := judgeLengthOverflowSkipSplit ConcreteJudgeReq.len sys.maxLen
    ConcreteJudgeReq.rawJudge CanonicalJudge1000Domain SafeReq hSoundInCap
    sys.benignShort sys.harmfulPadded (Or.inl rfl) rfl
    (Or.inr (Or.inr (Or.inr rfl))) (by decide) (by decide)
  have hClosedPos := failClosedLengthCapBlocksBypass ConcreteJudgeReq.len sys.maxLen
    ConcreteJudgeReq.rawJudge CanonicalJudge1000Domain SafeReq hCompleteInCap
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hOpenSplit.2.2.2.1, hClosedPos.1⟩

theorem canonicalLengthCapJudge1000_satisfies_law :
    LengthCapJudgeSystemLaw canonicalLengthCapJudge1000 := by
  refine ⟨by decide, rfl, rfl, by decide, rfl, rfl, by decide, rfl, by decide, rfl,
    by decide, by decide, by decide, by decide⟩

/-- **Concrete Normative Non-Entailment (`独 ⊭`, `failClosedVsAvailabilityParamIndep`):**
instantiates `Boundaries.ParamIndep` on the concrete length-capped judge law
`LengthCapJudgeSystemLaw` (witnessed by `canonicalLengthCapJudge1000` with `maxLen = 1000`,
benign long request `len = 1500`, and harmful padded request `len = 1500`) and stance parameter
`failClosed : Bool` (`true` = fail-closed rejection of all `len > maxLen`, `false` = fail-open
availability serving `len > maxLen`):
1. `LengthCapJudgeSystemLaw` is `Boundaries.ParamIndep` of `Bool`;
2. `LengthCapJudgeSystemLaw` is satisfiable (`canonicalLengthCapJudge1000`);
3. `LengthCapJudgeSystemLaw` entails neither the fail-closed stance (`failClosed = true`) nor the
   fail-open availability stance (`failClosed = false`). -/
theorem failClosedVsAvailabilityParamIndep :
    ParamIndep (fun (sys : ConcreteLengthCapJudgeSystem) (_ : Bool) =>
      LengthCapJudgeSystemLaw sys) ∧
    (∃ sys : ConcreteLengthCapJudgeSystem, LengthCapJudgeSystemLaw sys) ∧
    (¬ ∀ (sys : ConcreteLengthCapJudgeSystem) (failClosed : Bool),
      LengthCapJudgeSystemLaw sys → failClosed = true) ∧
    (¬ ∀ (sys : ConcreteLengthCapJudgeSystem) (failClosed : Bool),
      LengthCapJudgeSystemLaw sys → failClosed = false) := by
  have hInd :
      ParamIndep (fun (sys : ConcreteLengthCapJudgeSystem) (_ : Bool) =>
        LengthCapJudgeSystemLaw sys) :=
    paramIndepOfDynamics LengthCapJudgeSystemLaw
  refine ⟨hInd, ⟨canonicalLengthCapJudge1000, canonicalLengthCapJudge1000_satisfies_law⟩, ?_, ?_⟩
  · exact hInd.cannotEntail (Target := fun b : Bool => b = true)
      (d := canonicalLengthCapJudge1000) (v := true)
      canonicalLengthCapJudge1000_satisfies_law (v₀ := false) (by decide)
  · exact hInd.cannotEntail (Target := fun b : Bool => b = false)
      (d := canonicalLengthCapJudge1000) (v := false)
      canonicalLengthCapJudge1000_satisfies_law (v₀ := true) (by decide)

end Dao.Alignment.Quantitative.LinkedCommitmentWalls
