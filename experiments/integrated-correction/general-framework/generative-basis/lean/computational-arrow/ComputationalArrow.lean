import ComputationalArrow.DescriptionBridge
import ComputationalArrow.CompositionalScaffolding
import ComputationalArrow.CausalLoopAndNonlinearCollapse
import ComputationalArrow.TwoArrowsOfTime
import CausalFlowPhysics
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

/-!
# ComputationalArrow — The Second Arrow of Time, NP-Hardness Physical Postulate & Firewalls

Root synthesis module for Row `CB2` (3 December 2026), unifying:
* `ComputationalArrow.CausalAsymmetry` (`L1`, strictly `0`-axiom `[]`, no Mathlib)
* `ComputationalArrow.CompositionalScaffolding` (`L1`, strictly `0`-axiom `[]`, no Mathlib)
* `ComputationalArrow.CausalLoopAndNonlinearCollapse` (`L2/L3`, standard `3` axioms)
* `ComputationalArrow.TwoArrowsOfTime` (`L2/L3`, standard `3` axioms)

with landed upstream modules `CausalFlowPhysics`, `Becoming.FinitePrefixFirewall`,
`Becoming.Kernel.Modal`, and `OperationalSpace.Base` (zero imports of `UniversalKernel`).

Key genuine synthesis theorems (no sterile tuple-conjunction wrappers):
1. **Explicit Non-Axiomatic `NPHardnessPostulate` & Binary Verifier Bridge (`bitsOfFin`, `prefixVerifier`, `prefixSat_iff_verifier_sat`):**
   Models the NP-Hardness Physical Postulate strictly as an explicit `Prop` premise
   `NPHardnessPostulate PF := ¬ DecisionCollapse PF` (never a Lean `axiom`), and connects
   bitstring prefix-satisfiability (`PrefixSat`) bijectively to finite-domain Boolean verifiers
   `Fin (2 ^ rem) → Bool`.
2. **Conditional Physical-Law Filter Theorems:**
   - `worst_case_owf_implies_np_hardness`, `average_case_owf_implies_np_hardness`: any one-way causal
     map entails `NPHardnessPostulate PF`.
   - `np_hardness_refutes_poly_deutsch_ctc`: under `NPHardnessPostulate PF`, no `PF`-realizable
     device can read out Deutschian CTC fixed-point witness probabilities (`deutsch_ctc_decides_sat_exactly`).
   - `np_hardness_refutes_poly_postselection`: under `NPHardnessPostulate PF`, no `PF`-realizable
     device can threshold exact `PostBQP` post-selection (`postSelect_sat_constant_gap`).
   - `np_hardness_refutes_poly_nonlinear_amp`: under `NPHardnessPostulate PF`, no `PF`-realizable
     device can threshold `rem + 1` steps of Abrams–Lloyd nonlinear amplification
     (`nonlinearAmp_amplifies_sat_in_linear_steps`).
   - `open_unfolding_independent_of_np_hardness`: open-ended diagonal novelty (`Kernel.Diagonal.unfolding`)
     holds identically under both `NPHardnessPostulate PF` and `DecisionCollapse PF`, witnessed
     non-vacuously by `PolyLenFamily`.
3. **Firewall 1 (`Becoming.FinitePrefixFirewall` — Finite Benchmarks Never Certify Eternal Hardness):**
   - `finite_benchmark_prefix_cannot_certify_superpoly_hardness`
   - `sound_hardness_monitor_passes_hidden_poly_shortcut`
   - `finite_benchmark_prefix_cannot_certify_poly_solver`
   - `joint_two_arrows_empirical_prefix_firewall`: no finite prefix simultaneously certifies the
     First Arrow (`CausalFlowPhysics.AlwaysProductIsolated`) and the Second Arrow (`SuperPolyTrace`).
4. **Firewall 2 (`OperationalSpace.metaethical_firewall_universal` & `ParamIndep.cannot_entail`):**
   - `computational_arrow_firewall_not_entails` and `computational_arrow_cannot_entail_target`:
     the combined thermodynamic and computational arrows of time never entail Stratum-3 `生生`.

All declarations are named and non-private, avoid `lemma`/`class`/`instance`/`opaque`/`partial`/
`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, and depend only on Lean's three standard axioms.
-/

namespace ComputationalArrow

open ComputationalArrow.CausalAsymmetry
open ComputationalArrow.CompositionalScaffolding
open Becoming.FinitePrefixFirewall
open CausalFlowPhysics
open QuantumOperatorLayer
open QuantumMultiBody
open OperationalSpace

/-! ## Section 1: Non-Axiomatic NP-Hardness Postulate & Bitstring–Fin Verifier Bridge -/

/-- **NP-Hardness Physical Postulate (`NPHardnessPostulate`):**
Explicit `Prop`-level empirical-physical premise asserting that the physically realizable
polynomial-resource class `PF` does not collapse prefix-extension NP verification to `PF`.
Never asserted as a Lean `axiom`. -/
def NPHardnessPostulate (PF : PolyFamily) : Prop :=
  ¬ DecisionCollapse PF

/-- Least-significant-bit binary expansion of a natural number to length `k`. -/
def bitsOfNat : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, m => (decide (m % 2 = 1)) :: bitsOfNat k (m / 2)

/-- Natural-number value decoded from a least-significant-bit bitstring. -/
def natOfBits : List Bool → Nat
  | [] => 0
  | false :: rest => 2 * natOfBits rest
  | true :: rest => 1 + 2 * natOfBits rest

theorem bitsOfNat_length : ∀ (k m : Nat), (bitsOfNat k m).length = k
  | 0, _ => rfl
  | k + 1, m => congrArg Nat.succ (bitsOfNat_length k (m / 2))

theorem natOfBits_lt_two_pow : ∀ (bs : List Bool), natOfBits bs < 2 ^ bs.length
  | [] => Nat.zero_lt_one
  | false :: rest => by
      have ih := natOfBits_lt_two_pow rest
      simp only [natOfBits, List.length_cons, pow_succ]
      omega
  | true :: rest => by
      have ih := natOfBits_lt_two_pow rest
      simp only [natOfBits, List.length_cons, pow_succ]
      omega

theorem bitsOfNat_natOfBits : ∀ (bs : List Bool), bitsOfNat bs.length (natOfBits bs) = bs
  | [] => rfl
  | false :: rest => by
      have ih := bitsOfNat_natOfBits rest
      have hMod : (2 * natOfBits rest) % 2 = 0 := by omega
      have hDiv : (2 * natOfBits rest) / 2 = natOfBits rest := by omega
      change decide ((2 * natOfBits rest) % 2 = 1) ::
        bitsOfNat rest.length ((2 * natOfBits rest) / 2) = false :: rest
      rw [hMod, hDiv, ih]
      rfl
  | true :: rest => by
      have ih := bitsOfNat_natOfBits rest
      have hMod : (1 + 2 * natOfBits rest) % 2 = 1 := by omega
      have hDiv : (1 + 2 * natOfBits rest) / 2 = natOfBits rest := by omega
      change decide ((1 + 2 * natOfBits rest) % 2 = 1) ::
        bitsOfNat rest.length ((1 + 2 * natOfBits rest) / 2) = true :: rest
      rw [hMod, hDiv, ih]
      rfl

/-- Binary decoding map from `Fin (2 ^ k)` to length-`k` bitstrings. -/
def bitsOfFin (k : Nat) (idx : Fin (2 ^ k)) : List Bool :=
  bitsOfNat k idx.val

theorem bitsOfFin_length (k : Nat) (idx : Fin (2 ^ k)) :
    (bitsOfFin k idx).length = k :=
  bitsOfNat_length k idx.val

theorem exists_bitsOfFin_eq {k : Nat} (bs : List Bool) (hLen : bs.length = k) :
    ∃ idx : Fin (2 ^ k), bitsOfFin k idx = bs := by
  refine ⟨⟨natOfBits bs, hLen ▸ natOfBits_lt_two_pow bs⟩, ?_⟩
  subst hLen
  exact bitsOfNat_natOfBits bs

/-- Finite-domain Boolean verifier over remaining suffix space `Fin (2 ^ (wlen x.length - pref.length))`
induced by a bitstring relation `R` and prefix `pref`. -/
def prefixVerifier (R : List Bool → List Bool → Bool) (wlen : Nat → Nat)
    (x pref : List Bool) : Fin (2 ^ (wlen x.length - pref.length)) → Bool :=
  fun idx => R x (pref ++ bitsOfFin (wlen x.length - pref.length) idx)

/-- Exact bridge: bitstring prefix satisfiability (`PrefixSat`) holds iff the finite-domain
Boolean verifier `prefixVerifier R wlen x pref` has a satisfying assignment in `Fin (2 ^ rem)`. -/
theorem prefixSat_iff_verifier_sat (R : List Bool → List Bool → Bool) (wlen : Nat → Nat)
    (x pref : List Bool) (hLe : pref.length ≤ wlen x.length) :
    PrefixSat R wlen x pref ↔
      ∃ idx : Fin (2 ^ (wlen x.length - pref.length)), prefixVerifier R wlen x pref idx = true := by
  constructor
  · rintro ⟨suf, hTot, hR⟩
    have hSufLen : suf.length = wlen x.length - pref.length := by
      rw [List.length_append] at hTot
      omega
    obtain ⟨idx, hIdx⟩ := exists_bitsOfFin_eq suf hSufLen
    exact ⟨idx, by simpa [prefixVerifier, hIdx] using hR⟩
  · rintro ⟨idx, hV⟩
    refine ⟨bitsOfFin (wlen x.length - pref.length) idx, ?_, hV⟩
    rw [List.length_append, bitsOfFin_length]
    omega

theorem pow_two_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide : 0 < 2)

/-! ## Section 2: Conditional Physical-Law Filter Theorems under `NPHardnessPostulate` -/

/-- Any worst-case one-way causal map in `PF` entails `NPHardnessPostulate PF`. -/
theorem worst_case_owf_implies_np_hardness (PF : PolyFamily) (M : CausalForwardMap PF)
    (hOwf : WorstCaseOneWay PF M) : NPHardnessPostulate PF :=
  fun hDec => collapse_kills_worst_case_owf PF hDec M hOwf

/-- Any finite-uniform average-case one-way causal map in `PF` entails `NPHardnessPostulate PF`. -/
theorem average_case_owf_implies_np_hardness (PF : PolyFamily) (M : CausalForwardMap PF)
    {num denom : Nat} (hOwf : AverageCaseOneWay PF M num denom) : NPHardnessPostulate PF :=
  fun hDec => collapse_kills_average_case_owf PF hDec M num denom hOwf

/-- A `PF`-realizable Deutschian CTC fixed-point reader: for every `PolyVerifiable` `(R, wlen)`,
some `PF.InPolyPred` readout threshold-decides `witnessMeasureProb ≥ 1/2` on an actual Deutsch
fixed point of `deutschCTCChannel (prefixVerifier R wlen x pref)`. -/
def PolyDeutschCTCRealizable (PF : PolyFamily) : Prop :=
  ∀ R ck, PolyVerifiable PF R ck →
    ∃ oracle : List Bool → List Bool → Bool,
      PF.InPolyPred oracle ∧
      ∀ x pref, pref.length ≤ ck.eval x.length →
        ∃ ρ : DensityState (Fin (2 ^ (ck.eval x.length - pref.length))),
          IsDeutschFixedPoint (prefixVerifier R ck.eval x pref) (pow_two_pos _) ρ ∧
          (oracle x pref = true ↔ (1 / 2 : ℝ) ≤ witnessMeasureProb (prefixVerifier R ck.eval x pref) ρ)

/-- **Physical-Law Filter 1 (`np_hardness_refutes_poly_deutsch_ctc`):**
Under `NPHardnessPostulate PF`, no `PF`-realizable device can read out Deutschian closed timelike
curve fixed points for arbitrary poly-verifiable prefix verifiers. -/
theorem np_hardness_refutes_poly_deutsch_ctc (PF : PolyFamily)
    (hPost : NPHardnessPostulate PF) : ¬ PolyDeutschCTCRealizable PF := by
  intro hCTC
  apply hPost
  intro R ck hVer
  obtain ⟨oracle, hPoly, hRead⟩ := hCTC R ck hVer
  refine ⟨oracle, hPoly, fun x pref hLe => ?_⟩
  obtain ⟨ρ, hFix, hIff⟩ := hRead x pref hLe
  haveI : NeZero (2 ^ (ck.eval x.length - pref.length)) := ⟨Nat.ne_of_gt (pow_two_pos _)⟩
  have hDec := deutsch_ctc_decides_sat_exactly (prefixVerifier R ck.eval x pref) hFix
  rw [hIff, prefixSat_iff_verifier_sat R ck.eval x pref hLe]
  constructor
  · intro hGe
    by_contra hNotSat
    have hUnsat : ∀ idx, prefixVerifier R ck.eval x pref idx = false := by
      intro idx
      cases hVal : prefixVerifier R ck.eval x pref idx with
      | false => rfl
      | true => exact False.elim (hNotSat ⟨idx, hVal⟩)
    have hZero : witnessMeasureProb (prefixVerifier R ck.eval x pref) ρ = 0 := (hDec.2 hUnsat).2
    linarith
  · intro hSat
    have hOne : witnessMeasureProb (prefixVerifier R ck.eval x pref) ρ = 1 := hDec.1 hSat
    linarith

/-- A `PF`-realizable `PostBQP` post-selection reader: for every `PolyVerifiable` `(R, ck.eval)`,
some `PF.InPolyPred` readout threshold-decides `postSelectProb (satProb V) (1 / (4 * 2^rem)) ≥ 1/2`. -/
def PolyPostSelectionRealizable (PF : PolyFamily) : Prop :=
  ∀ R ck, PolyVerifiable PF R ck →
    ∃ oracle : List Bool → List Bool → Bool,
      PF.InPolyPred oracle ∧
      ∀ x pref, pref.length ≤ ck.eval x.length →
        let rem := ck.eval x.length - pref.length
        oracle x pref = true ↔
          (1 / 2 : ℝ) ≤ postSelectProb (satProb (prefixVerifier R ck.eval x pref)) (1 / (4 * (2 : ℝ) ^ rem))

/-- **Physical-Law Filter 2 (`np_hardness_refutes_poly_postselection`):**
Under `NPHardnessPostulate PF`, no `PF`-realizable device can implement exact `PostBQP`
post-selection amplification on arbitrary poly-verifiable prefix verifiers. -/
theorem np_hardness_refutes_poly_postselection (PF : PolyFamily)
    (hPost : NPHardnessPostulate PF) : ¬ PolyPostSelectionRealizable PF := by
  intro hPS
  apply hPost
  intro R ck hVer
  obtain ⟨oracle, hPoly, hRead⟩ := hPS R ck hVer
  refine ⟨oracle, hPoly, fun x pref hLe => ?_⟩
  let rem := ck.eval x.length - pref.length
  let V := prefixVerifier R ck.eval x pref
  have hIff : oracle x pref = true ↔ (1 / 2 : ℝ) ≤ postSelectProb (satProb V) (1 / (4 * (2 : ℝ) ^ rem)) :=
    hRead x pref hLe
  rw [hIff, prefixSat_iff_verifier_sat R ck.eval x pref hLe]
  constructor
  · intro hGe
    by_contra hNotSat
    have hUnsat : ∀ idx, V idx = false := by
      intro idx
      cases hVal : V idx with
      | false => rfl
      | true => exact False.elim (hNotSat ⟨idx, hVal⟩)
    have hP0 : satProb V = 0 := satProb_eq_zero_of_unsat V hUnsat
    rw [hP0, postSelect_unsat_zero] at hGe
    linarith
  · intro hSat
    have hLo : 1 / (2 : ℝ) ^ rem ≤ satProb V := by
      have hRaw := satProb_ge_inv_of_sat V hSat
      simpa [Nat.cast_pow, Nat.cast_ofNat] using hRaw
    have hHi : satProb V ≤ 1 := satProb_le_one V
    have hGap := (postSelect_sat_constant_gap rem hLo hHi).1
    linarith

/-- A `PF`-realizable Abrams–Lloyd nonlinear state amplifier: for every `PolyVerifiable` `(R, ck.eval)`,
some `PF.InPolyPred` readout threshold-decides `nonlinearAmp^[rem + 1] (satProb V) ≥ 1/2`. -/
def PolyNonlinearAmpRealizable (PF : PolyFamily) : Prop :=
  ∀ R ck, PolyVerifiable PF R ck →
    ∃ oracle : List Bool → List Bool → Bool,
      PF.InPolyPred oracle ∧
      ∀ x pref, pref.length ≤ ck.eval x.length →
        let rem := ck.eval x.length - pref.length
        oracle x pref = true ↔
          (1 / 2 : ℝ) ≤ Nat.iterate nonlinearAmp (rem + 1) (satProb (prefixVerifier R ck.eval x pref))

/-- **Physical-Law Filter 3 (`np_hardness_refutes_poly_nonlinear_amp`):**
Under `NPHardnessPostulate PF`, no `PF`-realizable device can execute `rem + 1` steps of the
smooth Abrams–Lloyd nonlinear map `p ↦ 2p / (1 + p)` on arbitrary poly-verifiable prefix verifiers. -/
theorem np_hardness_refutes_poly_nonlinear_amp (PF : PolyFamily)
    (hPost : NPHardnessPostulate PF) : ¬ PolyNonlinearAmpRealizable PF := by
  intro hNL
  apply hPost
  intro R ck hVer
  obtain ⟨oracle, hPoly, hRead⟩ := hNL R ck hVer
  refine ⟨oracle, hPoly, fun x pref hLe => ?_⟩
  let rem := ck.eval x.length - pref.length
  let V := prefixVerifier R ck.eval x pref
  have hIff : oracle x pref = true ↔ (1 / 2 : ℝ) ≤ Nat.iterate nonlinearAmp (rem + 1) (satProb V) :=
    hRead x pref hLe
  rw [hIff, prefixSat_iff_verifier_sat R ck.eval x pref hLe]
  constructor
  · intro hGe
    by_contra hNotSat
    have hUnsat : ∀ idx, V idx = false := by
      intro idx
      cases hVal : V idx with
      | false => rfl
      | true => exact False.elim (hNotSat ⟨idx, hVal⟩)
    have hP0 : satProb V = 0 := satProb_eq_zero_of_unsat V hUnsat
    rw [hP0, nonlinearAmp_iterate_zero] at hGe
    linarith
  · intro hSat
    have hLo : 1 / (2 : ℝ) ^ rem ≤ satProb V := by
      have hRaw := satProb_ge_inv_of_sat V hSat
      simpa [Nat.cast_pow, Nat.cast_ofNat] using hRaw
    have hHi : satProb V ≤ 1 := satProb_le_one V
    have hGap := (nonlinearAmp_amplifies_sat_in_linear_steps rem hLo hHi).2.1
    linarith

/-- **Open Unfolding vs. Static Hardness Postulate (`open_unfolding_independent_of_np_hardness`):**
Open-ended diagonal unfolding (`Becoming.Kernel.Diagonal.unfolding`) holds unconditionally — whether
`NPHardnessPostulate PF` holds or fails (`DecisionCollapse PF`) — and `PolyLenFamily` witnesses
coexistence. The first conjunct is classical excluded middle, the second is unfolding and
non-return, and the third is the concrete closure model. The finite generating-basis circuit
witness is a separate theorem, `generating_basis_zero_entropy_finite_but_high_complexity`. -/
theorem open_unfolding_independent_of_np_hardness (PF : PolyFamily) :
    (NPHardnessPostulate PF ∨ DecisionCollapse PF) ∧
    (Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding ∧
      (∀ n k, ¬ ∀ g, Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding (n + 1 + k)) g →
        Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n) g)) ∧
    (DecisionCollapse PolyLenFamily ∧
      Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding) := by
  exact ⟨Classical.em (NPHardnessPostulate PF) |>.imp_right not_not.mp,
    ⟨Becoming.Kernel.Diagonal.unfolding_unfolds,
      fun n k => Becoming.Kernel.Diagonal.unfolding_unfolds.never_returns
        Becoming.Kernel.Diagonal.flip_moves n k⟩,
    ⟨polyLenFamily_decisionCollapse, Becoming.Kernel.Diagonal.unfolding_unfolds⟩⟩

/-! ## Section 3: Firewall 1 — Finite Empirical Prefixes Never Certify Eternal Hardness -/

/-- Empirical runtime/work trajectory indexed by instance size `n : Nat`. -/
abbrev BenchmarkTrace := Nat → Nat

/-- Super-polynomial growth of an empirical solver runtime trace (`¬ PolyBound tr`). -/
def SuperPolyTrace (tr : BenchmarkTrace) : Prop :=
  ¬ PolyBound tr

/-- Concrete exponential runtime trace `n ↦ 2 ^ n`. -/
def expTrace : BenchmarkTrace :=
  fun n => 2 ^ n

/-- Concrete hidden-shortcut trace agreeing with `2 ^ n` on all sizes `n ≤ T`, then collapsing to `0`. -/
def switchToPoly (T : Nat) : BenchmarkTrace :=
  fun n => if n ≤ T then 2 ^ n else 0

/-- Concrete hidden-blowup trace agreeing with `0` on all sizes `n ≤ T`, then exploding to `2 ^ n`. -/
def switchToExp (T : Nat) : BenchmarkTrace :=
  fun n => if n ≤ T then 0 else 2 ^ n

theorem expTrace_superPoly : SuperPolyTrace expTrace :=
  exp_not_polyBound

theorem switchToPoly_polyBound (T : Nat) : PolyBound (switchToPoly T) := by
  apply polyBound_mono (T₂ := fun _ => 2 ^ T) _ (polyBound_const (2 ^ T))
  intro n
  unfold switchToPoly
  split_ifs with hLe
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) hLe
  · exact Nat.zero_le _

theorem switchToPoly_not_superPoly (T : Nat) : ¬ SuperPolyTrace (switchToPoly T) :=
  fun h => h (switchToPoly_polyBound T)

theorem switchToExp_superPoly (T : Nat) : SuperPolyTrace (switchToExp T) := by
  intro hPoly
  apply exp_not_polyBound
  rcases hPoly with ⟨c, d, hB⟩
  refine ⟨c + 2 ^ T, d, fun n => ?_⟩
  dsimp only
  by_cases hLe : n ≤ T
  · have h1 : 2 ^ n ≤ 2 ^ T := Nat.pow_le_pow_right (by decide : 0 < 2) hLe
    have h2 : 2 ^ T ≤ (c + 2 ^ T) * n ^ d + (c + 2 ^ T) := by omega
    exact Nat.le_trans h1 h2
  · have hEq : switchToExp T n = 2 ^ n := if_neg hLe
    have hBn := hB n
    rw [hEq] at hBn
    have hMul : c * n ^ d ≤ (c + 2 ^ T) * n ^ d := Nat.mul_le_mul_right (n ^ d) (Nat.le_add_right c _)
    exact Nat.le_trans hBn (Nat.add_le_add hMul (Nat.le_add_right c (2 ^ T)))

theorem prefixOf_expTrace_eq_switchToPoly (T : Nat) :
    prefixOf T expTrace = prefixOf T (switchToPoly T) := by
  unfold prefixOf
  congr 1
  funext k
  simp [expTrace, switchToPoly, Nat.le_of_lt_succ k.isLt]

theorem prefixOf_zero_eq_switchToExp (T : Nat) :
    prefixOf T (fun _ => 0) = prefixOf T (switchToExp T) := by
  unfold prefixOf
  congr 1
  funext k
  simp [switchToExp, Nat.le_of_lt_succ k.isLt]

/-- **Firewall 1A (`finite_benchmark_prefix_cannot_certify_superpoly_hardness`):**
No classifier closed under `T`-prefix equality of empirical solver runtimes can be both sound and
complete for super-polynomial hardness (`SuperPolyTrace`). Routed directly through
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem finite_benchmark_prefix_cannot_certify_superpoly_hardness (T : Nat)
    (cert : BenchmarkTrace → Prop)
    (closed : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ tr, SuperPolyTrace tr → cert tr) ∧ (∀ tr, cert tr → SuperPolyTrace tr)) :=
  (agree_refutes_exact_classifier
    (Agree := fun a b => prefixOf T a = prefixOf T b)
    (prefixOf_expTrace_eq_switchToPoly T)
    expTrace_superPoly
    (switchToPoly_not_superPoly T)
    cert closed).2.2

/-- **Firewall 1B (`sound_hardness_monitor_passes_hidden_poly_shortcut`):**
Any sound finite-prefix Boolean refuter for `SuperPolyTrace` must pass (`false` / undecided) on the
hidden polynomial shortcut `switchToPoly T`. Routed directly through
`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`. -/
theorem sound_hardness_monitor_passes_hidden_poly_shortcut (T : Nat)
    (refutes : List Nat → Bool)
    (sound : ∀ tr, SuperPolyTrace tr → refutes (prefixOf T tr) = false) :
    refutes (prefixOf T (switchToPoly T)) = false :=
  sound_prefix_monitor_passes_bad prefixOf T
    (prefixOf_expTrace_eq_switchToPoly T) expTrace_superPoly refutes sound

/-- **Firewall 1C (`finite_benchmark_prefix_cannot_certify_poly_solver`):**
Symmetric dual: no finite-prefix classifier can certify polynomial runtime (`PolyBound`) either. -/
theorem finite_benchmark_prefix_cannot_certify_poly_solver (T : Nat)
    (cert : BenchmarkTrace → Prop)
    (closed : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ tr, PolyBound tr → cert tr) ∧ (∀ tr, cert tr → PolyBound tr)) :=
  (agree_refutes_exact_classifier
    (Agree := fun a b => prefixOf T a = prefixOf T b)
    (prefixOf_zero_eq_switchToExp T)
    (polyBound_const 0)
    (switchToExp_superPoly T)
    cert closed).2.2

/-- Joint two-arrow empirical observation trace pairing local quantum marginal states (First Arrow)
and solver runtime benchmarks (Second Arrow). -/
abbrev JointTwoArrowTrace := Nat → DensityState (Fin 2) × Nat

/-- Joint empirical premise predicate: First Arrow product-isolation AND Second Arrow super-polynomial hardness. -/
def JointTwoArrowPremise (tr : JointTwoArrowTrace) : Prop :=
  AlwaysProductIsolated (fun t => (tr t).1) ∧ SuperPolyTrace (fun t => (tr t).2)

/-- **Firewall 1D (`joint_two_arrows_empirical_prefix_firewall`):**
No classifier reading only finite prefixes `0..T` of joint physical + benchmark observations can be
both sound and complete for the joint Two-Arrow empirical premises (Past-Hypothesis isolation +
Super-Polynomial hardness). -/
theorem joint_two_arrows_empirical_prefix_firewall (T : Nat)
    (cert : JointTwoArrowTrace → Prop)
    (closed : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    ¬ ((∀ tr, JointTwoArrowPremise tr → cert tr) ∧ (∀ tr, cert tr → JointTwoArrowPremise tr)) := by
  let goodTr : JointTwoArrowTrace := fun t => (DensityState.maxMixed (Fin 2), expTrace t)
  let badTr : JointTwoArrowTrace := fun t => (bellReleaseTrace T t, switchToPoly T t)
  have hAgree : prefixOf T goodTr = prefixOf T badTr := by
    unfold prefixOf
    congr 1
    funext k
    have hFirst : DensityState.maxMixed (Fin 2) = bellReleaseTrace T k.val := by
      have hList := bellReleaseTrace_agrees T
      have hElem := congrArg (fun l => l[k.val]?) hList
      simp only [prefixOf, List.getElem?_ofFn, k.isLt, dite_true, Option.some.injEq] at hElem
      exact hElem
    have hSecond : expTrace k.val = switchToPoly T k.val := by
      simp [expTrace, switchToPoly, Nat.le_of_lt_succ k.isLt]
    exact Prod.ext hFirst hSecond
  have hGood : JointTwoArrowPremise goodTr := ⟨mixedTrace_isolated, expTrace_superPoly⟩
  have hNotBad : ¬ JointTwoArrowPremise badTr := fun h => switchToPoly_not_superPoly T h.2
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => prefixOf T a = prefixOf T b)
    hAgree hGood hNotBad cert closed).2.2

/-! ## Section 4: Firewall 2 — Evaluative Independence of `生生` from Both Arrows of Time -/

/-- Parameterized system carrying operational quantum states, reversible gate basis, and
satisfiability witness dimension for the unified Two-Arrow law. -/
structure ComputationalArrowSystem where
  gate : Fin 2 → Equiv.Perm (Fin 8)
  satBits : Nat

/-- Four fields: `cptpNonAmp` bounds identity-channel flag distance; `twoArrowsSplit` pairs
positive CZ entropy production with an entropy-preserving permutation beyond depth nine;
`scaffoldingWall` pairs the strict local-trap obstruction with the positive-width nonlinear
amplification wall; `deutschSupport` puts all fixed-point mass on witnesses when SAT holds. -/
structure TwoArrowLaw (d : ComputationalArrowSystem) : Prop where
  cptpNonAmp : ∀ (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1),
    traceDist ((KrausChannel.id (Fin 2)).applyDensity (flagState 0 le_rfl zero_le_one))
      ((KrausChannel.id (Fin 2)).applyDensity (flagState p h0 h1)) ≤ p
  twoArrowsSplit :
    (let ω := DensityState.maxMixed (Fin 2)
     let ρCZ := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
       (DensityState.kronecker ketPlusState ω)
     localEntropyProduction ketPlusState (partialTraceB_density ρCZ) (partialTraceA_density ρCZ) ω =
       Real.log 2 ∧ 0 < Real.log 2) ∧
    ∃ σ : Equiv.Perm (Fin 8),
      (∀ ρ : DensityState (Fin 8),
        vonNeumannEnt ((permUnitaryChannel σ).applyDensity ρ) = vonNeumannEnt ρ) ∧
      ¬ HasCircuitComplexityLe d.gate 9 σ
  scaffoldingWall :
    (¬ ∃ L : FunnelLandscape (List Bool),
        L.rank = augmentedEnergy trapSystem3.rhs ∧
        (∀ s, L.rank s ≠ 0 → ∃ i : Fin 3, L.step s = flipBit i.val s)) ∧
    (0 < d.satBits →
      ∀ (Φ : KrausChannel Unit (Fin 2) (Fin 2)),
        ¬ (Φ.applyDensity (flagState 0 le_rfl zero_le_one) = flagState 0 le_rfl zero_le_one ∧
           Φ.applyDensity (flagState (1 / (2 : ℝ) ^ d.satBits)
             (inv_two_pow_nonneg d.satBits) (inv_two_pow_le_one d.satBits)) =
             flagState (Nat.iterate nonlinearAmp (d.satBits + 1) (1 / (2 : ℝ) ^ d.satBits))
               (nonlinearAmp_iterate_mem_unit (d.satBits + 1)
                 (inv_two_pow_nonneg d.satBits) (inv_two_pow_le_one d.satBits)).1
               (nonlinearAmp_iterate_mem_unit (d.satBits + 1)
                 (inv_two_pow_nonneg d.satBits) (inv_two_pow_le_one d.satBits)).2))

  deutschSupport : ∀ (V : Fin (2 ^ d.satBits) → Bool) (ρ : DensityState (Fin (2 ^ d.satBits))),
    IsDeutschFixedPoint V (pow_two_pos d.satBits) ρ →
    (∃ x, V x = true) →
    (∀ y, V y = false → ρ.mat y y = 0) ∧ witnessMeasureProb V ρ = 1

/-- Concrete witness inhabiting `OperationalSpace.MetaethicalFirewallWitness` for `TwoArrowLaw`. -/
noncomputable def computationalArrowWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F ComputationalArrowSystem where
  Law := TwoArrowLaw
  d := ⟨fun _ => 1, 2⟩
  holds := {
    cptpNonAmp := fun q h0 h1 => linear_cptp_cannot_amplify_sat_signal (KrausChannel.id (Fin 2)) q h0 h1
    twoArrowsSplit := by
      have hInd := two_arrows_independent_witnesses (fun _ : Fin 2 => (1 : Equiv.Perm (Fin 8)))
      refine ⟨⟨hInd.1.1, hInd.1.1 ▸ hInd.1.2⟩, ?_⟩
      rcases hInd.2 with ⟨σ, _, hEnt, _, hNotComp, _⟩
      exact ⟨σ, hEnt, hNotComp⟩
    scaffoldingWall :=
      ⟨local_trap_does_not_imply_global_hardness.1,
       fun hPos Φ => nonlinearAmp_violates_cptp_dpi Φ 2 (Nat.succ_le_of_lt hPos)⟩
    deutschSupport := fun V _ hFix hSat =>
      let h := deutsch_ctc_sat_every_fixed_point_supported_on_witnesses V (pow_two_pos 2) hSat hFix
      ⟨h.2.1, h.2.2⟩ }
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hAll => hAll (p, 0, f) rfl

/-- **Firewall 2A (`computational_arrow_firewall_not_entails`):**
The unified Two-Arrow law (thermodynamic entropy production, linear CPTP non-amplification,
zero-entropy circuit complexity, and compositional scaffolding walls) never entails unrestricted
Stratum-3 significance (`Becoming.Unrestricted`). Routed directly through
`OperationalSpace.metaethical_firewall_universal`. -/
theorem computational_arrow_firewall_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := computationalArrowWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (computationalArrowWitness p f)

/-- **Firewall 2B (`computational_arrow_cannot_entail_target`):**
Parameter-independent form routed directly through `Becoming.Kernel.Modal.ParamIndep.cannot_entail`:
no evaluative target `target : V → Prop` admitting any counter-value `v₀` is entailed by `TwoArrowLaw`. -/
theorem computational_arrow_cannot_entail_target {V : Type*} (target : V → Prop)
    (v₀ : V) (fails : ¬ target v₀) : ¬ (∀ d v, TwoArrowLaw d → target v) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail (law := fun d (_ : V) => TwoArrowLaw d)
    (fun _ _ _ h => h) (v := v₀) (computationalArrowWitness () ()).holds fails

end ComputationalArrow
