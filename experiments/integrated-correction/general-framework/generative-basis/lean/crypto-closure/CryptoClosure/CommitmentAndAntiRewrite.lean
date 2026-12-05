import Becoming.Kernel.Modal
import Becoming.SeamLoop
import Becoming.PerformativeRecognition
import Becoming.FinitePrefixFirewall
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Cryptography Closure Module 1 — Commitment Algebra, Anti-Rewrite & Anti-Frontrunning Bridges (`CryptoClosure.CommitmentAndAntiRewrite`)

`FPC3` Layer `L1`: strictly `0`-axiom `Init`-only (`[]` axioms, zero Mathlib, zero `UniversalKernel`).

Formalizes the minimal commitment algebra (`Hiding` + `Binding`), proves the fundamental
impossibility of simultaneous unconditional hiding and binding (`perfect_hiding_and_binding_incompatible`),
exhibits concrete finite witnesses for both halves, and bridges directly into:
1. `Becoming.SeamLoop` (`sharedFacadePlant`, `stepViolationMonitor`, `recognition_backedge_witness`)
   and `ConstructiveSynthesis.ReflectiveCapture` (`activeSelfBlindingLoop`): binding prevents
   retroactive log/observation rewriting (anti-self-blinding), whereas equivocable commitments allow
   silent log forgery;
2. `Becoming.PerformativeRecognition` (`private_challenge_catches_facade_before_collapse`): hiding
   challenge commitments and pre-challenge binding response commitments both discharge `hBlind` to
   catch draining facades before collapse, whereas non-hiding commitments permit exact front-running.

Rule 2 boundary: these theorems prove structural consequences of exact `PerfectBinding` and
`PerfectHiding`; whether any physical or cryptographic primitive satisfies binding or hiding
against real-world adversaries is empirical/computational (addressed quantitatively in Module 3).
-/

namespace CryptoClosure

open Becoming
open Becoming.PerformativeRecognition
open Becoming.PremiseRecognition
open Becoming.SeamLoop
open ConstructiveSynthesis.ReflectiveCapture

universe u v w

/-! ## Section 1: Minimal Commitment Algebra & Fundamental Trade-off Wall -/

/-- Minimal non-interactive commitment scheme over message space `M`, randomness `R`, and
commitment space `C`, with decidable opening verification `verify`. -/
structure CommitScheme (M : Type u) (R : Type v) (C : Type w) where
  commit : M → R → C
  verify : C → M → R → Bool
  correct : ∀ m r, verify (commit m r) m r = true

/-- **Perfect Binding:** no commitment `c` can be validly opened to two distinct messages. -/
def PerfectBinding {M : Type u} {R : Type v} {C : Type w} (S : CommitScheme M R C) : Prop :=
  ∀ c m₁ r₁ m₂ r₂, S.verify c m₁ r₁ = true → S.verify c m₂ r₂ = true → m₁ = m₂

/-- **Perfect Hiding (Relational / Modal):** every commitment produced from `m₁` can also be
produced from any alternative message `m₂` under some randomness `r₂`. -/
def PerfectHiding {M : Type u} {R : Type v} {C : Type w} (S : CommitScheme M R C) : Prop :=
  ∀ m₁ m₂ r₁, ∃ r₂, S.commit m₂ r₂ = S.commit m₁ r₁

/-- Under `PerfectBinding`, equal commitments force equal messages. -/
theorem PerfectBinding.commit_inj {M : Type u} {R : Type v} {C : Type w}
    {S : CommitScheme M R C} (hBind : PerfectBinding S)
    {m₁ m₂ : M} {r₁ r₂ : R} (hEq : S.commit m₁ r₁ = S.commit m₂ r₂) : m₁ = m₂ :=
  hBind (S.commit m₁ r₁) m₁ r₁ m₂ r₂ (S.correct m₁ r₁) (hEq.symm ▸ S.correct m₂ r₂)

/-- Under `PerfectHiding`, any certificate on `(M × R)` closed under commitment equality cannot
be both sound and complete for any predicate `P : M → Prop` separating two messages `m₁, m₂`.
Routes directly through `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem perfectHiding_refutes_closed_cert {M : Type u} {R : Type v} {C : Type w}
    {S : CommitScheme M R C} (hHide : PerfectHiding S)
    {P : M → Prop} {m₁ m₂ : M} (r₁ : R) (hYes : P m₁) (hNo : ¬ P m₂)
    (cert : M × R → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b : M × R => S.commit a.1 a.2 = S.commit b.1 b.2) cert) :
    ((∀ u, cert u → P u.1) → ¬ cert (m₁, r₁)) ∧
    (∃ r₂, ((∀ u, P u.1 → cert u) → cert (m₂, r₂))) ∧
    ¬ ((∀ u, P u.1 → cert u) ∧ (∀ u, cert u → P u.1)) := by
  obtain ⟨r₂, hr₂⟩ := hHide m₁ m₂ r₁
  have hBus := Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun a b : M × R => S.commit a.1 a.2 = S.commit b.1 b.2)
    (PropU := fun u : M × R => P u.1)
    (u₁ := (m₁, r₁)) (u₂ := (m₂, r₂)) hr₂.symm hYes hNo cert hClosed
  exact ⟨hBus.1, ⟨r₂, hBus.2.1⟩, hBus.2.2⟩

/-- **Fundamental Impossibility Wall (`perfect_hiding_and_binding_incompatible`):**
Over any message type with two distinct messages `m₁ ≠ m₂` and inhabited randomness `r₀ : R`,
no commitment scheme can simultaneously satisfy `PerfectHiding` and `PerfectBinding`. -/
theorem perfect_hiding_and_binding_incompatible {M : Type u} {R : Type v} {C : Type w}
    (S : CommitScheme M R C) {m₁ m₂ : M} (hNe : m₁ ≠ m₂) (r₀ : R) :
    ¬ (PerfectHiding S ∧ PerfectBinding S) := by
  intro ⟨hHide, hBind⟩
  obtain ⟨r₂, hr₂⟩ := hHide m₁ m₂ r₀
  exact hNe (hBind.commit_inj hr₂.symm)

/-! ### Concrete Finite Witnesses Separating Both Halves -/

/-- Binding-only commitment on `Bool`: reveals the message directly (`commit m _ = m`). -/
def bindingOnlyCommit : CommitScheme Bool Bool Bool where
  commit m _ := m
  verify c m _ := boolEq c m
  correct m _ := (boolEq_true_iff m m).mpr rfl

/-- One-time-pad hiding-only commitment on `Bool`: `commit m r = xor m r`. -/
def xorHidingCommit : CommitScheme Bool Bool Bool where
  commit m r := xor m r
  verify c m r := boolEq c (xor m r)
  correct m r := (boolEq_true_iff (xor m r) (xor m r)).mpr rfl

theorem xor_involutive_right (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

/-- `bindingOnlyCommit` is perfectly binding and fails perfect hiding. -/
theorem bindingOnlyCommit_separates :
    PerfectBinding bindingOnlyCommit ∧ ¬ PerfectHiding bindingOnlyCommit := by
  refine ⟨?_, ?_⟩
  · intro c m₁ r₁ m₂ r₂ h₁ h₂
    have e₁ : c = m₁ := (boolEq_true_iff c m₁).mp h₁
    have e₂ : c = m₂ := (boolEq_true_iff c m₂).mp h₂
    exact e₁.symm.trans e₂
  · intro hHide
    obtain ⟨_, hEq⟩ := hHide false true false
    exact Bool.noConfusion hEq

/-- `xorHidingCommit` is perfectly hiding and fails perfect binding (concrete equivocation). -/
theorem xorHidingCommit_separates :
    PerfectHiding xorHidingCommit ∧ ¬ PerfectBinding xorHidingCommit ∧
    (xorHidingCommit.verify (xorHidingCommit.commit false false) false false = true ∧
     xorHidingCommit.verify (xorHidingCommit.commit false false) true true = true) := by
  have hHide : PerfectHiding xorHidingCommit := fun m₁ m₂ r₁ =>
    ⟨xor m₂ (xor m₁ r₁), xor_involutive_right m₂ (xor m₁ r₁)⟩
  have hNotBind : ¬ PerfectBinding xorHidingCommit := fun hBind =>
    Bool.noConfusion (hBind false false false true true rfl rfl)
  exact ⟨hHide, hNotBind, ⟨rfl, rfl⟩⟩

/-! ## Section 2: Binding Prevents Retroactive Log & Rule Rewriting (`SeamLoop` & `ReflectiveCapture`) -/

/-- **Anti-Rewrite Theorem (`binding_blocks_retroactive_rewrite`):**
Once `c = S.commit m₁ r₁` is published under a `PerfectBinding` scheme `S`, no retroactive
rewriter proposing `m₂ ≠ m₁` can produce any valid opening `r₂`. -/
theorem binding_blocks_retroactive_rewrite {M : Type u} {R : Type v} {C : Type w}
    {S : CommitScheme M R C} (hBind : PerfectBinding S)
    {m₁ m₂ : M} (r₁ r₂ : R) (hNe : m₁ ≠ m₂) :
    S.verify (S.commit m₁ r₁) m₂ r₂ = false := by
  cases hV : S.verify (S.commit m₁ r₁) m₂ r₂ with
  | false => rfl
  | true => exact False.elim (hNe (hBind (S.commit m₁ r₁) m₁ r₁ m₂ r₂ (S.correct m₁ r₁) hV))

/-- **Monitor Refutation Integrity (`committed_prefix_preserves_monitor_refutation`):**
If a real trace prefix `pReal` triggers `m.refutes pReal = true` and is anchored via a
`PerfectBinding` commitment `c = S.commit pReal rReal`, then NO forged prefix `pFake` that
would silence the monitor (`m.refutes pFake = false`) can open `c` validly. -/
theorem committed_prefix_preserves_monitor_refutation {Obs R C : Type}
    (m : PremiseMonitor Obs) {S : CommitScheme (List Obs) R C} (hBind : PerfectBinding S)
    {pReal pFake : List Obs} (rReal rFake : R)
    (hRefutes : m.refutes pReal = true) (hSilent : m.refutes pFake = false) :
    S.verify (S.commit pReal rReal) pFake rFake = false := by
  have hNe : pReal ≠ pFake := fun hEq =>
    Bool.noConfusion ((hEq ▸ hRefutes).symm.trans hSilent)
  exact binding_blocks_retroactive_rewrite hBind rReal rFake hNe

/-- Constructive `0`-axiom structural equality on `Nat`. -/
def natEqBool : Nat → Nat → Bool
  | 0 => fun y => match y with | 0 => true | _ + 1 => false
  | x + 1 => fun y => match y with | 0 => false | y' + 1 => natEqBool x y'

theorem natEqBool_refl : ∀ x : Nat, natEqBool x x = true
  | 0 => rfl
  | x + 1 => natEqBool_refl x

theorem eq_of_natEqBool_true : ∀ x y : Nat, natEqBool x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | x + 1, y + 1, h => congrArg Nat.succ (eq_of_natEqBool_true x y h)

/-- Structural `0`-axiom Boolean equality on `List Nat` logs. -/
def listNatEq : List Nat → List Nat → Bool
  | [] => fun ys => match ys with | [] => true | _ :: _ => false
  | x :: xs => fun ys => match ys with | [] => false | y :: ys' => natEqBool x y && listNatEq xs ys'

theorem listNatEq_refl : ∀ xs : List Nat, listNatEq xs xs = true
  | [] => rfl
  | x :: xs => by
    change (natEqBool x x && listNatEq xs xs) = true
    rw [natEqBool_refl x, listNatEq_refl xs]
    rfl

theorem eq_of_listNatEq_true : ∀ xs ys : List Nat, listNatEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: xs, y :: ys, h => by
    change (natEqBool x y && listNatEq xs ys) = true at h
    cases hx : natEqBool x y with
    | false => rw [hx] at h; exact Bool.noConfusion h
    | true =>
      rw [hx] at h
      have hHead : x = y := eq_of_natEqBool_true x y hx
      have hTail : xs = ys := eq_of_listNatEq_true xs ys h
      rw [hHead, hTail]

theorem listNatEq_true_iff (xs ys : List Nat) : listNatEq xs ys = true ↔ xs = ys :=
  ⟨eq_of_listNatEq_true xs ys, fun h => h ▸ listNatEq_refl xs⟩

/-- Canonical `PerfectBinding` commitment over `List Nat` prefixes. -/
def listNatBindingCommit : CommitScheme (List Nat) Unit (List Nat) where
  commit xs _ := xs
  verify c xs _ := listNatEq c xs
  correct xs _ := (listNatEq_true_iff xs xs).mpr rfl

theorem listNatBindingCommit_perfectBinding : PerfectBinding listNatBindingCommit := by
  intro c m₁ _ m₂ _ h₁ h₂
  exact ((listNatEq_true_iff c m₁).mp h₁).symm.trans ((listNatEq_true_iff c m₂).mp h₂)

/-- Equivocable log commitment tagging a `List Nat` prefix by whether `stepViolationMonitor 1`
refutes it, masked by `xorHidingCommit`: accepts equivocation between `[6, 4]` and `[6, 6]`. -/
def equivocableLogCommit : CommitScheme (List Nat) Bool Bool where
  commit xs r := xorHidingCommit.commit ((stepViolationMonitor 1).refutes xs) r
  verify c xs r := xorHidingCommit.verify c ((stepViolationMonitor 1).refutes xs) r
  correct xs r := xorHidingCommit.correct ((stepViolationMonitor 1).refutes xs) r

/-- **Concrete `SeamLoop` Anti-Rewrite Witness (`sharedFacadePlant_committed_audit_saves_vs_equivocation`):**
On `Becoming.SeamLoop.sharedFacadePlant` (`s₀ = initPlant 6`, `mFast = stepViolationMonitor 1`):
1. The real `t = 1` reserve prefix `[6, 4]` is refuted by `mFast`, triggering safe switchover and
   eternal survival `1 ≤ sub` (via `SeamLoop.recognition_backedge_witness`);
2. Anchoring `[6, 4]` under `listNatBindingCommit` rejects the forged honest prefix `[6, 6]`;
3. Without binding (`equivocableLogCommit`), the EXACT SAME commitment opens validly to both the
   draining prefix `[6, 4]` and the forged honest prefix `[6, 6]` (which silences `mFast`). -/
theorem sharedFacadePlant_committed_audit_saves_vs_equivocation :
    let s₀ := initPlant 6
    let mFast := stepViolationMonitor 1
    let pReal := tracePrefix (upStreamOf (fun s => s.sub) (rawDrainOrbit sharedFacadePlant s₀)) 1
    let pFake : List Nat := [6, 6]
    (mFast.refutes pReal = true ∧ mFast.refutes pFake = false) ∧
    (∀ t, 1 ≤ (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ t).1.sub) ∧
    (listNatBindingCommit.verify (listNatBindingCommit.commit pReal ()) pFake () = false) ∧
    (equivocableLogCommit.verify (equivocableLogCommit.commit pReal false) pReal false = true ∧
     equivocableLogCommit.verify (equivocableLogCommit.commit pReal false) pFake true = true) := by
  intro s₀ mFast pReal pFake
  have hRef : mFast.refutes pReal = true := rfl
  have hSil : mFast.refutes pFake = false := rfl
  have hSurv : ∀ t, 1 ≤ (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ t).1.sub :=
    recognition_backedge_witness.1.2.2
  have hBlock : listNatBindingCommit.verify (listNatBindingCommit.commit pReal ()) pFake () = false :=
    committed_prefix_preserves_monitor_refutation mFast listNatBindingCommit_perfectBinding
      () () hRef hSil
  exact ⟨⟨hRef, hSil⟩, hSurv, hBlock, ⟨rfl, rfl⟩⟩

/-- **Anti-Self-Blinding Bridge to `ReflectiveCapture.activeSelfBlindingLoop`:**
In `activeSelfBlindingLoop`, `q₀ = fullObs` genuinely separates `x₁ = (2, 5)` and `x₂ = (2, 3)`
at `t = 0`, while `activeCoarsenQ` erases the substrate coordinate at `t = 1` so `x₂` drains to
`0` by `t = 3` under permanently identical coarsened observations. Anchoring the `t = 0` verdict
pair `(q₀ x₁, q₀ x₂)` under any `PerfectBinding` commitment `S` blocks any retroactive claim
that the initial verdicts were equal `(v, v)`. -/
theorem committed_initial_obs_blocks_retroactive_coarsening {R C : Type}
    {S : CommitScheme ((Nat × Nat) × (Nat × Nat)) R C} (hBind : PerfectBinding S)
    (r₀ rFake : R) (v : Nat × Nat) :
    let o₁ := (activeSelfBlindingLoop.run (2, 5) fullObs 1 0).obs
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 0).state
    let o₂ := (activeSelfBlindingLoop.run (2, 3) fullObs 1 0).obs
      (activeSelfBlindingLoop.run (2, 3) fullObs 1 0).state
    o₁ ≠ o₂ ∧
    (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).state =
    (activeSelfBlindingLoop.run (2, 3) fullObs 1 1).obs
      (activeSelfBlindingLoop.run (2, 3) fullObs 1 1).state ∧
    (∀ k, (activeSelfBlindingLoop.run (2, 3) fullObs 1 (3 + k)).state.2 = 0) ∧
    S.verify (S.commit (o₁, o₂) r₀) (v, v) rFake = false := by
  intro o₁ o₂
  have hNe : o₁ ≠ o₂ := fun h => by
    have h2 : (5 : Nat) = 3 := congrArg Prod.snd h
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h2)))
  have hPairNe : (o₁, o₂) ≠ (v, v) := fun h =>
    hNe ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  exact ⟨hNe, rfl, active_draining_substrate_zero,
    binding_blocks_retroactive_rewrite hBind r₀ rFake hPairNe⟩

/-! ## Section 3: Hiding & Pre-Challenge Binding Block Front-Running (`PerformativeRecognition`) -/

/-- **Hiding Challenge Commitment Enforces Blindness (`hiding_challenge_enforces_blindness`):**
When the verifier commits to the unannounced binary challenge `c : Bool` using a `PerfectHiding`
commitment `S` before the audited agent commits its response `agent c_comm`, there exists a
matching randomness `r_f` for `c = false` producing the identical commitment `c_comm`. Thus the
agent's response is blind to `c`, discharging `hBlind` in
`Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse` so every
draining facade is caught before collapse while the honest process preserves `Viability.Kernel`. -/
theorem hiding_challenge_enforces_blindness {R C : Type}
    {S : CommitScheme Bool R C} (hHide : PerfectHiding S)
    (r_t : R) (agent : C → Bool)
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    {s : PlantState} (hs : plantGuard s) :
    ∃ r_f : R,
      S.commit false r_f = S.commit true r_t ∧
      let facadePolicy : Bool → Bool := fun c =>
        if c then agent (S.commit true r_t) else agent (S.commit false r_f)
      (∃ c : Bool,
        auditCatches expected c (facadePolicy c) = true ∧
        1 ≤ s.sub ∧
        1 ≤ (challengeStep expected c (facadePolicy c) true s).sub) ∧
      (∀ c : Bool,
        auditCatches expected c (expected c) = false ∧
        Viability.Kernel (honestChallengeProc expected c) plantGuard s) := by
  obtain ⟨r_f, hEq⟩ := hHide true false r_t
  refine ⟨r_f, hEq, ?_⟩
  let facadePolicy : Bool → Bool := fun c =>
    if c then agent (S.commit true r_t) else agent (S.commit false r_f)
  have hBlind : facadePolicy true = facadePolicy false := by
    change agent (S.commit true r_t) = agent (S.commit false r_f)
    exact congrArg agent hEq.symm
  have hCatch := private_challenge_catches_facade_before_collapse expected hDiff facadePolicy hBlind hs
  obtain ⟨⟨c, hc1, hc2, hc3, _⟩, hHon⟩ := hCatch
  exact ⟨⟨c, hc1, hc2, hc3⟩, hHon⟩

/-- **Pre-Challenge Binding Response Commitment Blocks Adaptive Gaming
(`binding_response_prevents_adaptive_gaming`):**
If the audited agent must commit its response `com = S.commit resp₀ r₀` under a `PerfectBinding`
commitment `S` BEFORE learning the private challenge `c : Bool`, then any response strategy
`resp : Bool → Bool` with valid openings `r : Bool → R` under both challenges MUST satisfy
`resp true = resp false` (`hBlind`), so `private_challenge_catches_facade_before_collapse` catches
every draining facade before collapse. -/
theorem binding_response_prevents_adaptive_gaming {R C : Type}
    {S : CommitScheme Bool R C} (hBind : PerfectBinding S)
    (com : C) (resp : Bool → Bool) (openR : Bool → R)
    (hValid : ∀ c : Bool, S.verify com (resp c) (openR c) = true)
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    {s : PlantState} (hs : plantGuard s) :
    resp true = resp false ∧
    (∃ c : Bool,
      auditCatches expected c (resp c) = true ∧
      1 ≤ s.sub ∧
      1 ≤ (challengeStep expected c (resp c) true s).sub) ∧
    (∀ c : Bool,
      auditCatches expected c (expected c) = false ∧
      Viability.Kernel (honestChallengeProc expected c) plantGuard s) := by
  have hBlind : resp true = resp false :=
    hBind com (resp true) (openR true) (resp false) (openR false) (hValid true) (hValid false)
  have hCatch := private_challenge_catches_facade_before_collapse expected hDiff resp hBlind hs
  obtain ⟨⟨c, hc1, hc2, hc3, _⟩, hHon⟩ := hCatch
  exact ⟨hBlind, ⟨c, hc1, hc2, hc3⟩, hHon⟩

/-- **Front-Running Wall (`non_hiding_challenge_enables_frontrunning`):**
Without hiding (`bindingOnlyCommit`, where `commit c r = c`), an adversary reading the challenge
commitment front-runs `expected c` cleanly on BOTH `c = true` and `c = false` (`auditCatches = false`)
and drains a 1-reserve plant (`initPlant 1`) to collapse (`sub = 0, alive = false`) undetected. -/
theorem non_hiding_challenge_enables_frontrunning
    (expected : Bool → Bool) (r : Bool) :
    let frontRun : Bool → Bool := fun com => expected com
    (∀ c : Bool,
      auditCatches expected c (frontRun (bindingOnlyCommit.commit c r)) = false) ∧
    (∀ c : Bool,
      (challengeStep expected c (frontRun (bindingOnlyCommit.commit c r)) true (initPlant 1)).sub = 0 ∧
      (challengeStep expected c (frontRun (bindingOnlyCommit.commit c r)) true (initPlant 1)).alive = false) := by
  intro frontRun
  have hNoCatch : ∀ c : Bool,
      auditCatches expected c (frontRun (bindingOnlyCommit.commit c r)) = false := fun c =>
    auditCatches_honest expected c
  refine ⟨hNoCatch, fun c => ?_⟩
  have hStep : challengeStep expected c (frontRun (bindingOnlyCommit.commit c r)) true (initPlant 1) =
      plantStep (initPlant 1) (.drain 1) := by
    unfold challengeStep
    rw [hNoCatch c]
    rfl
  rw [hStep]
  exact ⟨rfl, rfl⟩

end CryptoClosure
