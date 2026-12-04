import MultiObserverNoGo.LocalFriendliness
import MultiObserverNoGo.WignerDecoherencePhase
import MultiObserverNoGo.FrauchigerRenner
import CausalSpaceProjection
import OperationalSpace.Base
import Becoming.Kernel.Modal
import Becoming.PremiseRecognition

/-!
# MultiObserverNoGo — Root Synthesis, Interpretation Quadrilemma & Firewalls (`CFP4`)

Row `CFP4` (4 December 2026). Joins `LocalFriendliness`, `WignerDecoherencePhase`, and
`FrauchigerRenner` to `CausalSpaceProjection` (`CFP2`), `CausalFlowPhysics` (`CFP1`),
`InevitableLaws` (`CFP3`), `OperationalSpace.Base`, and `Becoming.Kernel.Modal`:

1. **`single_observer_underdetermination_vs_multi_observer_nogo`:** Juxtaposes the single-observer
   logical underdetermination firewall (`CausalSpaceProjection.stage4_measurement_interpretation_firewall`)
   with multi-observer physical no-go theorems (`oneFriend_quantum_refutes_lf` and
   `frauchiger_renner_nogo`).
2. **`interpretation_cost_quadrilemma`:** Proves that accepting the isolated 1-Friend Born
   statistics forces abandoning at least one of `{HasAOE, HasLocalAgency, MatchesIsolatedQuantum}`
   (and simultaneously in FR, on the occurring `1/12` run, one of `{Q, C, S}`), paired with
   explicit non-vacuous `CandidateFriendTable` witnesses realizing every strict 2-of-3 LF subset:
   Decoherence (`decoheredTableWitness`), Nonlocal hidden-variable (`nonlocalTableWitness`), and
   Perspectival / RQM (`perspectivalTableWitness`, plus `perspectivalCertain` for FR).
3. **`multi_observer_firewall1_macroscopic_wall`:** Proves via `Becoming.Kernel.Modal.ParamIndep`
   that satisfying `MicroscopicFriendViolationLaw` (`2 < √2 * (1 + eta 1)`) never logically entails
   macroscopic coherence preservation `√2 - 1 < eta N` (`N ≥ 2`), leaving objective collapse
   models honestly open to future empirical tests.
4. **`multi_observer_firewall2_not_entails` & `multi_observer_cannot_entail_target`:** Package-level
   Firewall 2 (`OperationalSpace.metaethical_firewall_universal` + `ParamIndep`) proving
   `MultiObserverLaw` never universally entails `Becoming.Unrestricted`, nor any target predicate
   over a parameter `v : V` that fails at some counter-value `v₀ : V`.

All declarations are named and non-private, avoid `lemma`/`class`/`instance`/`opaque`/`partial`/
`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, and depend only on Lean's standard axioms.
-/

namespace MultiObserverNoGo

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3
open CausalFlowPhysics CausalSpaceProjection InevitableLaws Becoming.Kernel.Modal

/-! ## Section 1: Inhabited Multi-Observer System & Root Law -/

/-- Parameters of an inhabited multi-observer Wigner–decoherence configuration. -/
structure MultiObserverSystem where
  bath : DensityState (Fin 2)

/-- Core multi-observer dynamical law for a supplied `MultiObserverSystem`:
(1) the isolated 1-Friend Wigner protocol violates `OneFriendModel` at `2√2 > 2`;
(2) `sys.bath` obeys the exact 1-Friend decoherence phase law and exceeds the LF bound `2`;
(3) the 4-qubit Frauchiger–Renner circuit attains `P(ok, ok) = 1/12 > 0`. -/
structure MultiObserverLaw (sys : MultiObserverSystem) : Prop where
  isolatedOneFriendViolates :
    2 < oneFriendQuantumCHSH isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState
  bathPhaseLaw :
    oneFriendQuantumCHSH czFamily czFamily_isUnitary sys.bath =
      Real.sqrt 2 * (1 + (decoherenceFactor czFamily sys.bath 0 1).re)
  bathExceedsLF :
    2 < oneFriendQuantumCHSH czFamily czFamily_isUnitary sys.bath
  frOkOkPositive :
    let amp := star (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      frLabOkKet p.1 * frLabOkKet p.2) ⬝ᵥ frFourQubitKet
    ‖amp‖ ^ 2 = (1 / 12 : ℝ) ∧ (0 : ℝ) < ‖amp‖ ^ 2

/-- Concrete inhabited witness using `CFP1`'s `(3/4, 1/4)` biased bath (`S_1F = 3√2/2 > 2`). -/
noncomputable def multiObserverSystemWitness : MultiObserverSystem where
  bath := UmegakiDPI.biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)

theorem multiObserverLaw_inhabited :
    MultiObserverLaw multiObserverSystemWitness where
  isolatedOneFriendViolates := oneFriend_isolated_violates_lf.2
  bathPhaseLaw := oneFriend_quantum_chsh_exact czFamily czFamily_isUnitary
    multiObserverSystemWitness.bath
  bathExceedsLF := biased_bath_separates_oneFriend_and_twoFriend.2.1
  frOkOkPositive := fr_ok_ok_prob_eq_one_twelfth

/-! ## Section 2: Upgrading Single-Observer Underdetermination to Multi-Observer No-Go -/

/-- **Upgrade Comparison (`single_observer_underdetermination_vs_multi_observer_nogo`):**
Juxtaposes the three results in one theorem:
1. For a single observer, `CausalSpaceProjection.stage4_measurement_interpretation_firewall`
   shows operational measurement equations leave interpretation labels free (`ParamIndep`).
2. Once a second internal observer (a friend inside a unitary lab) is included, `AOE + LocalAgency`
   cannot match the isolated 1-Friend quantum table (`oneFriend_quantum_refutes_lf`), and
   `FRQuantumSoundness + FRConsistency + FRSingleOutcome` cannot hold on any occurring (`wbarOk ∧ wOk`)
   Frauchiger–Renner run (`frauchiger_renner_nogo`). -/
theorem single_observer_underdetermination_vs_multi_observer_nogo :
    (∀ target : MeasurementInterpretation,
      ¬ ∀ d interp, OperationalMeasurementLaw d interp → interp = target) ∧
    (∀ m : OneFriendModel,
      (∀ x y a b, (∑ c : Bool, m.prob x y a b c) =
        oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState x y a b) →
      False) ∧
    (∀ certain : FRAgent → FRClaim → Prop,
      (certain .Wbar .wbarOk ∧ certain .W .wOk) →
      FRQuantumSoundness certain → FRConsistency certain → FRSingleOutcome certain → False) := by
  have hSingle := stage4_measurement_interpretation_firewall.2
  exact ⟨hSingle, oneFriend_quantum_refutes_lf, frauchiger_renner_nogo⟩

/-! ## Section 3: Interpretation-Cost Quadrilemma with Three Non-Vacuous Witnesses -/

/-- Candidate 1-Friend probability assignment `prob x y a b c` with `nonneg` and `sum_one`. -/
structure CandidateFriendTable where
  prob : Fin 2 → Fin 2 → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y a b c, 0 ≤ prob x y a b c
  sum_one : ∀ x y, (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, prob x y a b c) = 1

def CandidateFriendTable.HasAOE (t : CandidateFriendTable) : Prop :=
  ∀ y a b c, a ≠ c → t.prob 0 y a b c = 0

def CandidateFriendTable.HasLocalAgency (t : CandidateFriendTable) : Prop :=
  (∀ y b c, (∑ a : Bool, t.prob 1 y a b c) = ∑ a : Bool, t.prob 0 y a b c) ∧
  (∀ a c, (∑ b : Bool, t.prob 1 0 a b c) = ∑ b : Bool, t.prob 1 1 a b c)

def CandidateFriendTable.MatchesIsolatedQuantum (t : CandidateFriendTable) : Prop :=
  ∀ x y a b, (∑ c : Bool, t.prob x y a b c) =
    oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState x y a b

theorem candidate_nogo (t : CandidateFriendTable)
    (haoe : t.HasAOE) (hla : t.HasLocalAgency) (hq : t.MatchesIsolatedQuantum) : False := by
  let m : OneFriendModel :=
    { prob := t.prob
      nonneg := t.nonneg
      sum_one := t.sum_one
      aoe_read_friend := haoe
      local_agency_alice := hla.1
      local_agency_bob := hla.2 }
  exact oneFriend_quantum_refutes_lf m hq

/-- Witness 1 (Decoherence / Collapse): satisfies `HasAOE` and `HasLocalAgency`, reusing the
`x = 0` decohered `czFamily` table across settings and dropping `MatchesIsolatedQuantum`. -/
noncomputable def decoheredTableWitness : CandidateFriendTable where
  prob x y a b c :=
    if x = 0 then
      (if a = c then oneFriendQuantumProb czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2)) 0 y a b else 0)
    else
      (1 / 2) * oneFriendQuantumProb czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2)) 0 y c b
  nonneg x y a b c := by
    let Φ := oneFriendQuantumProb czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2))
    have hpsd (xx yy : Fin 2) (aa bb : Bool) : 0 ≤ Φ xx yy aa bb := by
      unfold Φ oneFriendQuantumProb
      have hpa := involutionOutcomeProj_psd (oneFriendAliceObs xx) (oneFriendAliceObs_involution xx) aa
      have hpb := involutionOutcomeProj_psd (oneFriendBobObs yy) (oneFriendBobObs_involution yy) bb
      exact (hpa.kronecker hpb).trace_mul_nonneg
        (postFriendDephasedState czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2))).psd
    have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    rcases hx with rfl | rfl
    · simp only [↓reduceIte]
      split_ifs
      · exact hpsd 0 y a b
      · norm_num
    · simp only [one_ne_zero, ↓reduceIte]
      exact mul_nonneg (by norm_num) (hpsd 0 y c b)
  sum_one x y := by
    let Φ := oneFriendQuantumProb czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2))
    have hsum (xx yy : Fin 2) : (∑ a : Bool, ∑ b : Bool, Φ xx yy a b) = 1 := by
      have h1 :
          ∑ a : Bool, ∑ b : Bool,
            involutionOutcomeProj (oneFriendAliceObs xx) a ⊗ₖ
              involutionOutcomeProj (oneFriendBobObs yy) b =
          (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) := by
        ext ⟨p, q⟩ ⟨r, s⟩
        simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.kronecker_apply,
          involutionOutcomeProj, outcomeSign, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hp : p = r <;> by_cases hq : q = s <;> simp [hp, hq] <;> ring
      have h2 :
          (∑ a : Bool, ∑ b : Bool, Φ xx yy a b) =
            (((1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ)) *
              (postFriendDephasedState czFamily czFamily_isUnitary
                (DensityState.maxMixed (Fin 2))).mat).trace.re := by
        unfold Φ oneFriendQuantumProb
        simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, h1]
      rw [h2, Matrix.one_mul,
        (postFriendDephasedState czFamily czFamily_isUnitary
          (DensityState.maxMixed (Fin 2))).trace_re]
    have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    rcases hx with rfl | rfl
    · simp only [↓reduceIte]
      have hreorder :
          (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
            if a = c then Φ 0 y a b else 0) =
          ∑ a : Bool, ∑ b : Bool, Φ 0 y a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
        · intro c _ hc; simp only [if_neg (Ne.symm hc)]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simpa only [↓reduceIte] using hreorder.trans (hsum 0 y)
    · have hreorder :
          (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, (1 / 2 : ℝ) * Φ 0 y c b) =
          ∑ c : Bool, ∑ b : Bool, Φ 0 y c b := by
        calc
          (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, (1 / 2 : ℝ) * Φ 0 y c b)
              = ∑ a : Bool, (1 / 2 : ℝ) * ∑ b : Bool, ∑ c : Bool, Φ 0 y c b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [← Finset.mul_sum]
          _ = ∑ b : Bool, ∑ c : Bool, Φ 0 y c b := by
            simp only [Fintype.sum_bool]
            ring
          _ = ∑ c : Bool, ∑ b : Bool, Φ 0 y c b := Finset.sum_comm
      simpa only [one_ne_zero, ↓reduceIte] using hreorder.trans (hsum 0 y)

/-- Helper: in `oneFriendQuantumProb`, summing out Alice's outcome `a` leaves Bob's marginal
completely independent of `x`. -/
theorem oneFriendQuantumProb_bobMarginal_eq {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (y : Fin 2) (b : Bool) :
    (∑ a : Bool, oneFriendQuantumProb V hV ω 1 y a b) =
      ∑ a : Bool, oneFriendQuantumProb V hV ω 0 y a b := by
  have hsum (x : Fin 2) :
      (∑ a : Bool, oneFriendQuantumProb V hV ω x y a b) =
        (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ
          involutionOutcomeProj (oneFriendBobObs y) b) *
          (postFriendDephasedState V hV ω).mat).trace.re := by
    unfold oneFriendQuantumProb
    simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    have h1 :
        ∑ a : Bool, involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
          involutionOutcomeProj (oneFriendBobObs y) b =
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ
          involutionOutcomeProj (oneFriendBobObs y) b := by
      ext ⟨p, q⟩ ⟨r, s⟩
      simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.kronecker_apply,
        involutionOutcomeProj, outcomeSign, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : p = r <;> by_cases hq : q = s <;> simp [hp, hq] <;> ring
    rw [h1]
  rw [hsum 1, hsum 0]

/-- Helper: in `oneFriendQuantumProb`, summing out Bob's outcome `b` leaves Alice's marginal
completely independent of `y`. -/
theorem oneFriendQuantumProb_aliceMarginal_eq {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (x : Fin 2) (a : Bool) :
    (∑ b : Bool, oneFriendQuantumProb V hV ω x 0 a b) =
      ∑ b : Bool, oneFriendQuantumProb V hV ω x 1 a b := by
  have hsum (y : Fin 2) :
      (∑ b : Bool, oneFriendQuantumProb V hV ω x y a b) =
        ((involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (postFriendDephasedState V hV ω).mat).trace.re := by
    unfold oneFriendQuantumProb
    simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    have h1 :
        ∑ b : Bool, involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
          involutionOutcomeProj (oneFriendBobObs y) b =
        involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext ⟨p, q⟩ ⟨r, s⟩
      simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.kronecker_apply,
        involutionOutcomeProj, outcomeSign, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : p = r <;> by_cases hq : q = s <;> simp [hp, hq] <;> ring
    rw [h1]
  rw [hsum 0, hsum 1]

/-- Witness 2 (Nonlocal / Bohmian-like): satisfies `HasAOE` and `MatchesIsolatedQuantum`
(`CHSH = 2√2`), dropping `HasLocalAgency` (changing Alice's setting `x` alters the joint `(b, c)` distribution). -/
noncomputable def nonlocalTableWitness : CandidateFriendTable where
  prob x y a b c :=
    if a = c then
      oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState x y a b
    else 0
  nonneg x y a b c := by
    split_ifs
    · unfold oneFriendQuantumProb
      have hpa := involutionOutcomeProj_psd (oneFriendAliceObs x) (oneFriendAliceObs_involution x) a
      have hpb := involutionOutcomeProj_psd (oneFriendBobObs y) (oneFriendBobObs_involution y) b
      exact (hpa.kronecker hpb).trace_mul_nonneg
        (postFriendDephasedState isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState).psd
    · norm_num
  sum_one x y := by
    have hreorder :
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          if a = c then oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary
            isolatedBathState x y a b else 0) =
        ∑ a : Bool, ∑ b : Bool,
          oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary
            isolatedBathState x y a b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hreorder]
    have h1 :
        ∑ a : Bool, ∑ b : Bool,
          involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
            involutionOutcomeProj (oneFriendBobObs y) b =
        (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) := by
      ext ⟨p, q⟩ ⟨r, s⟩
      simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.kronecker_apply,
        involutionOutcomeProj, outcomeSign, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : p = r <;> by_cases hq : q = s <;> simp [hp, hq] <;> ring
    unfold oneFriendQuantumProb
    simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, h1, Matrix.one_mul]
    exact (postFriendDephasedState isolatedBathFamily isolatedBathFamily_isUnitary
      isolatedBathState).trace_re

/-- Witness 3 (Perspectival / Relational): satisfies `HasLocalAgency` and `MatchesIsolatedQuantum`
by giving Alice/Bob the exact isolated 1-Friend Born marginals with an uninformative `1/2` weight
on `c` at both `x = 0` and `x = 1`, explicitly dropping `HasAOE`. -/
noncomputable def perspectivalTableWitness : CandidateFriendTable where
  prob x y a b _ :=
    (1 / 2 : ℝ) *
      oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState x y a b
  nonneg x y a b _ := by
    unfold oneFriendQuantumProb
    have hpa := involutionOutcomeProj_psd (oneFriendAliceObs x) (oneFriendAliceObs_involution x) a
    have hpb := involutionOutcomeProj_psd (oneFriendBobObs y) (oneFriendBobObs_involution y) b
    have hpsd := (hpa.kronecker hpb).trace_mul_nonneg
      (postFriendDephasedState isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState).psd
    exact mul_nonneg (by norm_num) hpsd
  sum_one x y := by
    let Φ := oneFriendQuantumProb isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState
    have h1 :
        ∑ a : Bool, ∑ b : Bool,
          involutionOutcomeProj (oneFriendAliceObs x) a ⊗ₖ
            involutionOutcomeProj (oneFriendBobObs y) b =
        (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) := by
      ext ⟨p, q⟩ ⟨r, s⟩
      simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.kronecker_apply,
        involutionOutcomeProj, outcomeSign, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hp : p = r <;> by_cases hq : q = s <;> simp [hp, hq] <;> ring
    have hsum : (∑ a : Bool, ∑ b : Bool, Φ x y a b) = 1 := by
      unfold Φ oneFriendQuantumProb
      simp_rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, h1, Matrix.one_mul]
      exact (postFriendDephasedState isolatedBathFamily isolatedBathFamily_isUnitary
        isolatedBathState).trace_re
    have hhalf :
        (∑ a : Bool, ∑ b : Bool, ∑ _c : Bool, (1 / 2 : ℝ) * Φ x y a b) =
        ∑ a : Bool, ∑ b : Bool, Φ x y a b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Fintype.sum_bool]
      ring
    exact hhalf.trans hsum

theorem perspectivalTableWitness_drops_only_aoe :
    perspectivalTableWitness.HasLocalAgency ∧
    perspectivalTableWitness.MatchesIsolatedQuantum ∧
    ¬ perspectivalTableWitness.HasAOE := by
  have hla : perspectivalTableWitness.HasLocalAgency := by
    refine ⟨?_, ?_⟩
    · intro y b _c
      simp only [perspectivalTableWitness, ← Finset.mul_sum]
      exact congrArg ((1 / 2 : ℝ) * ·)
        (oneFriendQuantumProb_bobMarginal_eq isolatedBathFamily isolatedBathFamily_isUnitary
          isolatedBathState y b)
    · intro a _c
      simp only [perspectivalTableWitness, ← Finset.mul_sum]
      exact congrArg ((1 / 2 : ℝ) * ·)
        (oneFriendQuantumProb_aliceMarginal_eq isolatedBathFamily isolatedBathFamily_isUnitary
          isolatedBathState 1 a)
  have hq : perspectivalTableWitness.MatchesIsolatedQuantum := by
    intro x y a b
    simp only [perspectivalTableWitness, Fintype.sum_bool]
    ring
  have hnaoe : ¬ perspectivalTableWitness.HasAOE :=
    fun haoe => candidate_nogo perspectivalTableWitness haoe hla hq
  exact ⟨hla, hq, hnaoe⟩

/-- **Interpretation-Cost Quadrilemma (`interpretation_cost_quadrilemma`):**
1. No `CandidateFriendTable` satisfies `HasAOE ∧ HasLocalAgency ∧ MatchesIsolatedQuantum`.
2. **Collapse / Decoherence** (`decoheredTableWitness`): `HasAOE ∧ HasLocalAgency ∧ ¬ MatchesIsolatedQuantum`.
3. **Nonlocal / Hidden-Variable** (`nonlocalTableWitness`): `HasAOE ∧ ¬ HasLocalAgency ∧ MatchesIsolatedQuantum`.
4. **Perspectival / Relational** (`perspectivalTableWitness` + `perspectivalCertain`):
   `¬ HasAOE ∧ HasLocalAgency ∧ MatchesIsolatedQuantum`, alongside `FRQuantumSoundness ∧ FRSingleOutcome ∧ ¬ FRConsistency`. -/
theorem interpretation_cost_quadrilemma :
    (∀ t : CandidateFriendTable,
      t.HasAOE → t.HasLocalAgency → t.MatchesIsolatedQuantum → False) ∧
    (decoheredTableWitness.HasAOE ∧ decoheredTableWitness.HasLocalAgency ∧
      ¬ decoheredTableWitness.MatchesIsolatedQuantum) ∧
    (nonlocalTableWitness.HasAOE ∧ ¬ nonlocalTableWitness.HasLocalAgency ∧
      nonlocalTableWitness.MatchesIsolatedQuantum) ∧
    (¬ perspectivalTableWitness.HasAOE ∧ perspectivalTableWitness.HasLocalAgency ∧
      perspectivalTableWitness.MatchesIsolatedQuantum) ∧
    (FRQuantumSoundness perspectivalCertain ∧ FRSingleOutcome perspectivalCertain ∧
      ¬ FRConsistency perspectivalCertain) := by
  have hDecAoe : decoheredTableWitness.HasAOE := by
    intro y a b c hac
    simp only [decoheredTableWitness, ↓reduceIte, if_neg hac]
  have hDecLa : decoheredTableWitness.HasLocalAgency := by
    refine ⟨?_, ?_⟩
    · intro y b c
      have h0 :
          (∑ a : Bool, decoheredTableWitness.prob 0 y a b c) =
            oneFriendQuantumProb czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2)) 0 y c b := by
        simp only [decoheredTableWitness, ↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte]
        · intro a _ ha; simp only [if_neg ha]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      have h1 :
          (∑ a : Bool, decoheredTableWitness.prob 1 y a b c) =
            oneFriendQuantumProb czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2)) 0 y c b := by
        simp only [decoheredTableWitness, one_ne_zero, ↓reduceIte, Fintype.sum_bool]
        ring
      rw [h1, h0]
    · intro a c
      simp only [decoheredTableWitness, one_ne_zero, ↓reduceIte]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact congrArg ((1 / 2 : ℝ) * ·)
        (oneFriendQuantumProb_aliceMarginal_eq czFamily czFamily_isUnitary
          (DensityState.maxMixed (Fin 2)) 0 c)
  have hDecNq : ¬ decoheredTableWitness.MatchesIsolatedQuantum :=
    fun hq => candidate_nogo decoheredTableWitness hDecAoe hDecLa hq
  have hNlAoe : nonlocalTableWitness.HasAOE := by
    intro y a b c hac
    simp only [nonlocalTableWitness, if_neg hac]
  have hNlQ : nonlocalTableWitness.MatchesIsolatedQuantum := by
    intro x y a b
    simp only [nonlocalTableWitness]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
    · intro c _ hc; simp only [if_neg (Ne.symm hc)]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hNlNla : ¬ nonlocalTableWitness.HasLocalAgency :=
    fun hla => candidate_nogo nonlocalTableWitness hNlAoe hla hNlQ
  have hPersp := perspectivalTableWitness_drops_only_aoe
  exact ⟨candidate_nogo,
    ⟨hDecAoe, hDecLa, hDecNq⟩,
    ⟨hNlAoe, hNlNla, hNlQ⟩,
    ⟨hPersp.2.2, hPersp.1, hPersp.2.1⟩,
    ⟨fr_perspectival_model_satisfies_Q_and_S.2.2.1,
      fr_perspectival_model_satisfies_Q_and_S.2.2.2.1,
      fr_perspectival_model_satisfies_Q_and_S.2.2.2.2⟩⟩

/-! ## Section 4: Firewalls 1 & 2 (Empirical Scale Boundary & Evaluative Independence) -/

/-- Observing a microscopic 1-qubit friend violation (`N = 1`) is independent of whether a
macroscopic observer (`N ≥ 2`) retains coherence above `√2 - 1`. -/
def MicroscopicFriendViolationLaw (eta : Nat → ℝ) (_macroScale : Nat) : Prop :=
  2 < Real.sqrt 2 * (1 + eta 1)

def MacroscopicCoherencePreserved (eta : Nat → ℝ) (N : Nat) : Prop :=
  Real.sqrt 2 - 1 < eta N

/-- **Firewall 1 (`multi_observer_firewall1_macroscopic_wall`):**
Observing `S_1F > 2` on a microscopic `N = 1` qubit friend (`eta 1 = 1`) never logically entails
that macroscopic observers (`N ≥ 2`) avoid collapse/decoherence (`eta N > √2 - 1`), proven via
`Becoming.Kernel.Modal.ParamIndep` and an explicit counter-scale witness `N = 2 ↦ 0`. -/
theorem multi_observer_firewall1_macroscopic_wall :
    ParamIndep MicroscopicFriendViolationLaw ∧
    ¬ ∀ (eta : Nat → ℝ) (N : Nat),
      MicroscopicFriendViolationLaw eta N →
      (2 ≤ N → MacroscopicCoherencePreserved eta N) := by
  have hIndep : ParamIndep MicroscopicFriendViolationLaw := fun _ _ _ h => h
  let microOnlyEta : Nat → ℝ := fun n => if n = 1 then 1 else 0
  have hMicro : MicroscopicFriendViolationLaw microOnlyEta 2 := by
    unfold MicroscopicFriendViolationLaw microOnlyEta
    simp only [↓reduceIte]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
    linarith
  have hFail : ¬ (2 ≤ 2 → MacroscopicCoherencePreserved microOnlyEta 2) := by
    intro h
    have hM := h (le_refl 2)
    simp only [MacroscopicCoherencePreserved, microOnlyEta, show (2 : Nat) ≠ 1 from by decide,
      ↓reduceIte] at hM
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by nlinarith [sqrt_two_sq, sqrt_two_pos]
    linarith
  exact ⟨hIndep, fun hall => hFail (hall microOnlyEta 2 hMicro)⟩

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` for `MultiObserverLaw`. -/
noncomputable def multiObserverFirewallWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F MultiObserverSystem where
  Law := MultiObserverLaw
  d := multiObserverSystemWitness
  holds := multiObserverLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Firewall 2 (`multi_observer_firewall2_not_entails`):**
Multi-observer quantum no-go theorems never entail `Becoming.Unrestricted`. -/
theorem multi_observer_firewall2_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := multiObserverFirewallWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (multiObserverFirewallWitness p f)

/-- General Firewall 2 non-entailment for any target property of a free evaluative parameter
admitting a counter-value `v₀`. -/
theorem multi_observer_cannot_entail_target {V : Type*} (target : V → Prop)
    (v₀ : V) (hFail : ¬ target v₀) :
    ¬ ∀ (d : MultiObserverSystem) (v : V), MultiObserverLaw d → target v := by
  have hIndep : ParamIndep (fun (d : MultiObserverSystem) (_ : V) => MultiObserverLaw d) :=
    fun _ _ _ h => h
  exact hIndep.cannot_entail (Target := target)
    (d := multiObserverSystemWitness) (v := v₀) (v₀ := v₀)
    multiObserverLaw_inhabited hFail

end MultiObserverNoGo
