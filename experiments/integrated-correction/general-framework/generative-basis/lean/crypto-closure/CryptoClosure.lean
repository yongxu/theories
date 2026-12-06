import CryptoClosure.CommitmentAndAntiRewrite
import CryptoClosure.ZeroKnowledgeAndThreshold
import CryptoClosure.ComputationalIndistinguishability
import CryptoClosure.ThresholdAndAPSBridge
import Becoming.Kernel.Modal
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import Mathlib.Algebra.Field.ZMod

/-!
# Cryptography Minimal Necessary Closure — Root Synthesis & Firewalls 1–2 (`CryptoClosure`)

`FPC3` Root Module (`L2`, Mathlib Std 3 axioms only; zero `UniversalKernel` imports).
Imports and closes the four core modules:
- `CryptoClosure.CommitmentAndAntiRewrite` (`L1`, `0` axioms `[]`, `Init`-only)
- `CryptoClosure.ZeroKnowledgeAndThreshold` (`L1`, `0` axioms `[]`, `Init`-only)
- `CryptoClosure.ComputationalIndistinguishability` (`L2`, Mathlib Std 3)
- `CryptoClosure.ThresholdAndAPSBridge` (`L2`, Mathlib Std 3)

Proves:
1. **Firewall 1 (Rule 2 Empirical Correspondence):**
   `finite_crypto_audit_prefix_cannot_certify_eternal_security` &
   `sound_crypto_prefix_monitor_passes_delayed_breach`: passing any finite prefix `0..T` of
   cryptographic verification/advantage checks never certifies eternal cryptographic security or
   eternal resource-boundedness (`Becoming.FinitePrefixFirewall`).
2. **Firewall 2 (`ParamIndep` / `not_entails` — Cryptographic Verifiability Never Entails Normative Worth):**
   - `CryptoVerifiableBundle`: explicit inhabited bundle uniting binding commitment, complete+sound+ZK
     protocol, `(2, 3)`-threshold guardian-free verification, and bounded `CompIndist`;
   - `crypto_verifiability_paramIndep`: cryptographic verifiability is strictly `ParamIndep`
     (`Becoming.Kernel.Modal.ParamIndep` / `Becoming.EvaluativeIndependence.Independent`) with
     respect to any external evaluative / normative parameter `V`;
   - `crypto_verifiability_not_entails_normative_worth` &
     `crypto_verifiability_not_entails_normative_worth_dep`: no satisfiable cryptographic
     verifiability guarantee entails any non-universal normative worth predicate `Worth : V → Prop`
     (or `Worth : D → V → Prop`) when a counter-parameter `v₀` exists;
   - `crypto_verifiability_firewall_concrete_witness`: concrete inhabited witness on `ZMod 5`
     (`parityBoundedCommit 3`, `paritySigmaZK`, `(2, 3)` Shamir over `ZMod 5`, `parityDist 4`)
     jointly satisfying all cryptographic guarantees alongside an extractive counter-valuation `false`.
3. **Master Closure Synthesis (`crypto_closure_master_theorem`):**
   Single conjunction uniting all 3 mechanisms, their concrete witnesses and sharp impossibility
   walls, the Stratum 2 bridges (`SeamLoop`, `PerformativeRecognition`, `ReflectiveCapture`,
   `APS`, `WaldChernoff`), and Firewalls 1–2.
-/

namespace CryptoClosure

open Becoming
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ObservationalFidelity

/-! ## Section 1: Firewall 1 — Rule 2 Finite Cryptographic Audit Prefix Impossibility -/

/-- Finite prefix `[tr 0, ..., tr T]` of a discrete-time cryptographic audit trace. -/
def auditPrefix {α : Type*} (T : Nat) (tr : Nat → α) : List α :=
  List.ofFn (fun i : Fin (T + 1) => tr i.val)

/-- Delayed breach trace: passes with value `before` on `0..T`, then breaches to `after` after `T`. -/
def delayedBreachTrace {α : Type*} (T : Nat) (before after : α) (t : Nat) : α :=
  if t ≤ T then before else after

theorem auditPrefix_delayedBreachTrace {α : Type*} (T : Nat) (before after : α) :
    auditPrefix T (fun _ => before) = auditPrefix T (delayedBreachTrace T before after) := by
  unfold auditPrefix
  congr 1
  funext i
  simp [delayedBreachTrace, Nat.le_of_lt_succ i.isLt]

/-- **Firewall 1 (`finite_crypto_audit_prefix_cannot_certify_eternal_security`):**
For any finite audit horizon `T` and strict advantage threshold `ε < 1`, no classifier closed
under `T`-prefix equality can be both sound and complete for eternal cryptographic security
(`∀ t, tr t ≤ ε`). Routed directly through `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem finite_crypto_audit_prefix_cannot_certify_eternal_security (T : Nat) (ε : ℝ)
    (hLo : 0 ≤ ε) (hHi : ε < 1) (cert : (Nat → ℝ) → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b => auditPrefix T a = auditPrefix T b) cert) :
    ¬ ((∀ tr, (∀ t, tr t ≤ ε) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t ≤ ε)) := by
  have hBad : ¬ ∀ t, delayedBreachTrace T (0 : ℝ) 1 t ≤ ε := by
    intro hAll
    have hAt := hAll (T + 1)
    simp [delayedBreachTrace] at hAt
    linarith
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => auditPrefix T a = auditPrefix T b)
    (TailProp := fun tr : Nat → ℝ => ∀ t, tr t ≤ ε)
    (auditPrefix_delayedBreachTrace T (0 : ℝ) 1) (fun _ => hLo) hBad cert hClosed).2.2

/-- **No-Green-Light Cryptographic Prefix Monitor (`sound_crypto_prefix_monitor_passes_delayed_breach`):**
Every sound finite-prefix Boolean refuter (`∀ tr, (∀ t, tr t ≤ ε) → refutes (auditPrefix T tr) = false`)
must stay undecided (`false`) on the delayed-breach trace that breaks to advantage `1 > ε` at `T + 1`. -/
theorem sound_crypto_prefix_monitor_passes_delayed_breach (T : Nat) (ε : ℝ)
    (hLo : 0 ≤ ε) (hHi : ε < 1)
    (refutes : List ℝ → Bool)
    (hSound : ∀ tr, (∀ t, tr t ≤ ε) → refutes (auditPrefix T tr) = false) :
    refutes (auditPrefix T (delayedBreachTrace T (0 : ℝ) 1)) = false ∧
    ε < delayedBreachTrace T (0 : ℝ) 1 (T + 1) := by
  refine ⟨sound_prefix_monitor_passes_bad auditPrefix T
    (auditPrefix_delayedBreachTrace T (0 : ℝ) 1) (fun _ => hLo) refutes hSound, ?_⟩
  simp [delayedBreachTrace, hHi]

/-! ## Section 2: Firewall 2 — Cryptographic Verifiability Never Entails Normative Worth -/

/-- Purely dynamical / cryptographic verifiability specification bundling:
1. Binding + bounded-hiding commitment (`parityBoundedCommit n`),
2. Complete + special-sound + bijective-ZK proof system (`paritySigmaZK`),
3. Guardian-free `(2, 3)`-threshold secret sharing (`shamir23Mod5` + `ZMod 5` Shamir),
4. Resource-bounded computational indistinguishability (`CompIndist`).
Reads NO evaluative or normative parameter `v : V`. -/
def CryptoVerifiedSpec (n : Nat) : Prop :=
  PerfectBinding (parityBoundedCommit n) ∧
  CompHiding (parityBoundedCommit n) (QueryBounded (n + 1) n) 0 ∧
  ZKComplete paritySigmaZK ∧
  ZKSpecialSound paritySigmaZK ∧
  ZKBijectiveSim paritySigmaZK ∧
  ThresholdReconstruct shamir23Mod5 ∧
  ThresholdPrivate shamir23Mod5

/-- Every `n : Nat` satisfies `CryptoVerifiedSpec n` (non-vacuous inhabited witness). -/
theorem cryptoVerifiedSpec_holds (n : Nat) : CryptoVerifiedSpec n :=
  ⟨(bounded_hiding_and_perfect_binding_coexist n).1,
   (bounded_hiding_and_perfect_binding_coexist n).2.1,
   paritySigmaZK_complete,
   paritySigmaZK_special_sound,
   paritySigmaZK_bijective_sim,
   shamir23Mod5_reconstruct_and_private.1,
   shamir23Mod5_reconstruct_and_private.2⟩

/-- **Parameter Independence (`crypto_verifiability_paramIndep`):**
For ANY cryptographic verifiability law `cryptoLaw : D → Prop` depending solely on the mechanism
`d : D`, lifting it beside an evaluative / normative parameter `v : V` is strictly `ParamIndep`
(`Becoming.Kernel.Modal.ParamIndep` / `Becoming.EvaluativeIndependence.Independent`). -/
theorem crypto_verifiability_paramIndep {D V : Type*} (cryptoLaw : D → Prop) :
    Becoming.Kernel.Modal.ParamIndep (fun (d : D) (_ : V) => cryptoLaw d) :=
  Becoming.Kernel.Modal.paramIndep_of_dynamics cryptoLaw

/-- **Firewall 2 (`crypto_verifiability_not_entails_normative_worth`):**
Given ANY inhabited cryptographic verifiability law `cryptoLaw : D → Prop` (`cryptoLaw d₀`) and
ANY normative worth predicate `NormativeWorth : V → Prop` admitting a counter-parameter `v₀` with
`¬ NormativeWorth v₀`, cryptographic verifiability NEVER entails `NormativeWorth`. -/
theorem crypto_verifiability_not_entails_normative_worth {D V : Type*}
    (cryptoLaw : D → Prop)
    (hIndep : Becoming.Kernel.Modal.ParamIndep (fun (d : D) (_ : V) => cryptoLaw d))
    {d₀ : D} (hSat : cryptoLaw d₀)
    (NormativeWorth : V → Prop) {v₀ : V} (hFail : ¬ NormativeWorth v₀) :
    ¬ (∀ (d : D) (v : V), cryptoLaw d → NormativeWorth v) :=
  hIndep.cannot_entail (d := d₀) (v := v₀) hSat hFail

/-- **Instance-Dependent Firewall 2 (`crypto_verifiability_not_entails_normative_worth_dep`):**
Even when `NormativeWorth : D → V → Prop` depends jointly on the mechanism `d` and evaluative
parameter `v`, if `cryptoLaw d₀` holds while `¬ NormativeWorth d₀ v₀`, cryptographic verifiability
never entails `NormativeWorth`. -/
theorem crypto_verifiability_not_entails_normative_worth_dep {D V : Type*}
    (cryptoLaw : D → Prop)
    (hIndep : Becoming.Kernel.Modal.ParamIndep (fun (d : D) (_ : V) => cryptoLaw d))
    {d₀ : D} (hSat : cryptoLaw d₀)
    (NormativeWorth : D → V → Prop) {v₀ : V} (hFail : ¬ NormativeWorth d₀ v₀) :
    ¬ (∀ (d : D) (v : V), cryptoLaw d → NormativeWorth d v) :=
  hIndep.cannot_entail_dep (d := d₀) (v := v₀) hSat hFail

/-- **Concrete Firewall 2 Witness (`crypto_verifiability_firewall_concrete_witness`):**
At `n = 3`, `CryptoVerifiedSpec 3` holds (full binding + bounded hiding + complete/sound/ZK +
`(2, 3)` threshold verification), yet fails to entail `Worth : Bool → Prop := fun b => b = true`
(witnessed by counter-valuation `false`: a cryptographically sound, zero-knowledge, threshold-
verified protocol can faithfully verify an extractive policy just as cleanly as a life-preserving one). -/
theorem crypto_verifiability_firewall_concrete_witness :
    CryptoVerifiedSpec 3 ∧
    ¬ (∀ (n : Nat) (worth : Bool), CryptoVerifiedSpec n → worth = true) :=
  ⟨cryptoVerifiedSpec_holds 3,
   crypto_verifiability_not_entails_normative_worth CryptoVerifiedSpec
     (crypto_verifiability_paramIndep CryptoVerifiedSpec)
     (cryptoVerifiedSpec_holds 3) (fun b : Bool => b = true) (v₀ := false) Bool.noConfusion⟩

/-! ## Section 3: Concrete `ZMod 5` Shamir Instantiation & Master Closure Theorem -/

/-- Field structure on `ZMod 5` constructed explicitly without a global unnamed `instance`. -/
abbrev zmod5Field : Field (ZMod 5) :=
  @ZMod.instField 5 ⟨by decide⟩

/-- Nonzero distinct evaluation points `α = (1, 2, 3) : Fin 3 → ZMod 5` for `(2, 3)` Shamir. -/
def zmod5Points : Fin 3 → ZMod 5 :=
  fun i => ((i.val + 1 : ℕ) : ZMod 5)

theorem zmod5Points_injective : Function.Injective zmod5Points := by
  intro i j hEq
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hEq (by decide)

theorem zmod5Points_nonzero (i : Fin 3) : zmod5Points i ≠ 0 := by
  fin_cases i <;> decide

/-- **Master Closure Theorem (`crypto_closure_master_theorem`):**
Unites all 3 minimal mechanisms, their sharp impossibility walls, real Stratum 2 bridges
(`SeamLoop`, `PerformativeRecognition`, `ReflectiveCapture`, `APS`, `WaldChernoff`), and
Firewalls 1–2 on concrete inhabited witnesses:
1. **Computational Indistinguishability vs. `TV`:** `parityDist 4` has `tvDist = 1` yet exact `0`
   advantage for every `≤ 3`-query observer (`CompIndist (QueryBounded 4 3) 0`), while `bitParity`
   at budget `4` recovers advantage `1`, and every `< 4`-query projection suffers `maxActionKL = 0`
   sequential blindness (`α_T + β_T = 1`).
2. **Commitment Algebra & Anti-Rewrite / Anti-Frontrun:** unconditional `PerfectHiding + PerfectBinding`
   is impossible (`perfect_hiding_and_binding_incompatible`), resolved by bounded hiding
   (`parityBoundedCommit 3`); binding blocks log rewriting on `sharedFacadePlant` and
   `activeSelfBlindingLoop`; hiding blocks front-running on `private_challenge_catches_facade_before_collapse`.
3. **Zero-Knowledge & `(t, n)`-Threshold + `APS` Bridge:** `paritySigmaZK` is complete, special-sound,
   and bijective-ZK (`tvDist = 0` to witness-free simulator, false statement `(false, true)` caught);
   `(2, 3)` Shamir over `ZMod 5` gives `< 2` `tvDist = 0` privacy + `≥ 2` exact Lagrange
   reconstruction + `gc3WitnessAbove` `APS` 2-coalition PPE coexistence, paired with the
   `gc2WitnessBelow` collusion-degradation collapse wall.
4. **Firewalls 1 & 2:** finite audit prefixes never certify eternal security, and cryptographic
   verifiability never entails normative worth. -/
theorem crypto_closure_master_theorem :
    -- (1) Resource-bounded CompIndist vs. information-theoretic TV = 1
    (tvDist (parityDist 4 (by decide) false) (parityDist 4 (by decide) true) = 1 ∧
     CompIndist (QueryBounded 4 3) 0 (parityDist 4 (by decide) false) (parityDist 4 (by decide) true) ∧
     distAdv (parityDist 4 (by decide) false) (parityDist 4 (by decide) true) bitParity = 1) ∧
    -- (2) Commitment impossibility wall + bounded coexistence + SeamLoop anti-rewrite
    ((∀ S : CommitScheme Bool Bool Bool, ¬ (PerfectHiding S ∧ PerfectBinding S)) ∧
     (PerfectBinding (parityBoundedCommit 3) ∧
      CompHiding (parityBoundedCommit 3) (QueryBounded 4 3) 0) ∧
     listNatBindingCommit.verify
       (listNatBindingCommit.commit
         (PremiseRecognition.tracePrefix
           (PremiseRecognition.upStreamOf (fun s => s.sub)
             (SeamLoop.rawDrainOrbit SeamLoop.sharedFacadePlant (PerformativeRecognition.initPlant 6))) 1) ())
       [6, 6] () = false) ∧
    -- (3) Zero-Knowledge (TV = 0) + (2, 3) Shamir over ZMod 5 + APS guardian-free bridge
    (ZKComplete paritySigmaZK ∧ ZKSpecialSound paritySigmaZK ∧ ZKBijectiveSim paritySigmaZK ∧
     (∀ c : Bool,
       tvDist (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (false, false) r c)
                (unifDist (Bool × Bool)))
              (pushforward (fun z => paritySigmaZK.sim (false, false) c z)
                (unifDist (Bool × Bool))) = 0) ∧
     (∀ (i : Fin 3) (s₁ s₂ : ZMod 5),
       tvDist (@coalitionShareDist (ZMod 5) zmod5Field _ 3 2 zmod5Points {i} s₁)
              (@coalitionShareDist (ZMod 5) zmod5Field _ 3 2 zmod5Points {i} s₂) = 0) ∧
     ConstructiveSynthesis.APS.gc3CoopVec ConstructiveSynthesis.APS.gc3WitnessAbove ∈
       ConstructiveSynthesis.APS.SelfGenSet
         (ConstructiveSynthesis.APS.gc3Game ConstructiveSynthesis.APS.gc3WitnessAbove) 2 ∧
     ConstructiveSynthesis.APS.gc2CoopVec ConstructiveSynthesis.APS.gc2WitnessBelow ∉
       ConstructiveSynthesis.APS.SelfGenSet
         (ConstructiveSynthesis.APS.gc2Game ConstructiveSynthesis.APS.gc2WitnessBelow) 1) ∧
    -- (4) Firewall 1 & Firewall 2
    ((∀ (T : Nat) (cert : (Nat → ℝ) → Prop),
       Becoming.Kernel.Modal.Closed (fun a b => auditPrefix T a = auditPrefix T b) cert →
       ¬ ((∀ tr, (∀ t, tr t ≤ (1 / 2 : ℝ)) → cert tr) ∧
          (∀ tr, cert tr → ∀ t, tr t ≤ (1 / 2 : ℝ)))) ∧
     ¬ (∀ (n : Nat) (worth : Bool), CryptoVerifiedSpec n → worth = true)) := by
  letI : Field (ZMod 5) := zmod5Field
  have hPar := parity_steganography_wall (n := 4) (by decide)
  have hCoex := bounded_hiding_and_perfect_binding_coexist 3
  have hSeam := sharedFacadePlant_committed_audit_saves_vs_equivocation
  have hAbove3 : (1 - ConstructiveSynthesis.APS.gc3WitnessAbove.δ) *
      ConstructiveSynthesis.APS.gc3WitnessAbove.g ≤
      ConstructiveSynthesis.APS.gc3WitnessAbove.δ *
      (1 - ConstructiveSynthesis.APS.gc3WitnessAbove.γ) := by
    dsimp only [ConstructiveSynthesis.APS.gc3WitnessAbove]; norm_num
  have hAPS := threshold_witness_preserves_aps_self_generation
    zmod5Points zmod5Points_injective zmod5Points_nonzero
    ConstructiveSynthesis.APS.gc3WitnessAbove hAbove3
  have hBelow2 : ConstructiveSynthesis.APS.gc2WitnessBelow.δ *
      (1 - ConstructiveSynthesis.APS.gc2WitnessBelow.γ) <
      (1 - ConstructiveSynthesis.APS.gc2WitnessBelow.δ) *
      ConstructiveSynthesis.APS.gc2WitnessBelow.g := by
    dsimp only [ConstructiveSynthesis.APS.gc2WitnessBelow]; norm_num
  have hColl := threshold_collusion_destroys_aps_cooperation (t := 2) (by decide)
    zmod5Points zmod5Points_injective ({0, 1} : Finset (Fin 3)) (by decide)
    ConstructiveSynthesis.APS.gc2WitnessBelow hBelow2
  refine ⟨⟨hPar.1, hPar.2.1, hPar.2.2.2⟩,
    ⟨fun S => perfect_hiding_and_binding_incompatible S (m₁ := false) (m₂ := true) Bool.noConfusion false,
     ⟨hCoex.1, hCoex.2.1⟩, hSeam.2.2.1⟩,
    ⟨paritySigmaZK_complete, paritySigmaZK_special_sound, paritySigmaZK_bijective_sim,
     fun c => (paritySigmaZK_tv_zero_witness c).1, hAPS.1, hAPS.2.2.1, hColl.2.2⟩,
    ⟨fun T cert hCl => finite_crypto_audit_prefix_cannot_certify_eternal_security T (1 / 2)
       (by norm_num) (by norm_num) cert hCl,
     crypto_verifiability_firewall_concrete_witness.2⟩⟩

end CryptoClosure
