import CausalSpaceProjection.ComplexNecessity
import CausalSpaceProjection.RenouNetwork
import CausalSpaceProjection.SpaceHierarchy
import CausalSpaceProjection.ProjectionTaxonomy
import CausalSpaceProjection.SituationalDiscrimination

/-!
# CausalSpaceProjection — Root Entry & Architectural Firewalls (`CFP2`)

Row `CFP2` (3 December 2026). Imports the five mathematical-physics modules answering:
1. `ComplexNecessity` & `RenouNetwork`: why complex numbers are operationally forced under
   composite local tomography and dual-independent-source entanglement swapping (while single-system
   statistics and single-source CHSH `2√2` admit exact real simulations);
2. `SpaceHierarchy`: how causal discard (no-signaling), base-norm operational spaces, purification
   (Hilbert/density vs. classical simplex), and wavefunction coordinate representations relate;
3. `SituationalDiscrimination`: six discriminating situations (four direct `OperationalSituationSplit`
   fiber splits and two direct cross-model comparisons) separating competing substrates and interfaces;
4. `ProjectionTaxonomy`: five distinct projection stages from lossless basis change to partial
   trace, pinching decoherence, Lüders outcome conditioning (+ Measurement-Interpretation Firewall),
   and macroscopic/model/verbal projections.

This root module supplies the package-level **Firewall 1** (finite local prefixes never certify
global model invariance) and **Firewall 2** (evaluative independence via
`OperationalSpace.metaethical_firewall_universal` and `Becoming.Kernel.Modal.ParamIndep` on an
inhabited operational physics system — no sterile tuple-conjunction master theorems).
-/

namespace CausalSpaceProjection

open OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer QuantumMultiBody CausalFlowPhysics Becoming.Kernel.Modal
open scoped Matrix Kronecker

set_option genSizeOfSpec false in
/-- Parameters of an inhabited complex-causal-projection physical configuration. -/
structure CausalSpaceSystem where
  bath : DensityState (Fin 2)
  basisU : Matrix (Fin 2) (Fin 2) ℂ
  basisUnitary : IsUnitary basisU

/-- Concrete dynamical law bundled for an inhabited `CausalSpaceSystem`:
(1) the global 4-qubit complex Renou witness attains `6√2` (strictly beating every real model by
    `renou_complex_strictly_beats_every_real_network`);
(2) `sys.basisU` preserves trace distance losslessly;
(3) controlled-`Z` coupling with `sys.bath` realizes exact idempotent classical `pinch`. -/
structure CausalSpaceProjectionLaw (sys : CausalSpaceSystem) : Prop where
  renouComplexCeiling : renouComplexScore renouComplexWitness = 6 * Real.sqrt 2
  basisLossless : ∀ ρ σ : DensityState (Fin 2),
    traceDist ((basisReprChannel sys.basisU sys.basisUnitary).applyDensity ρ)
      ((basisReprChannel sys.basisU sys.basisUnitary).applyDensity σ) = traceDist ρ σ
  pointerClassicality : ∀ ρ : DensityState (Fin 2),
    (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 sys.bath).applyDensity ρ =
      LayerJoins.pinch.applyDensity ρ

/-- Concrete inhabited witness using the maximally mixed bath and Hadamard basis unitary. -/
noncomputable def causalSpaceSystemWitness : CausalSpaceSystem where
  bath := DensityState.maxMixed (Fin 2)
  basisU := hadamardU
  basisUnitary := hadamardU_isUnitary

theorem causalSpaceProjectionLaw_inhabited :
    CausalSpaceProjectionLaw causalSpaceSystemWitness where
  renouComplexCeiling := renou_complex_network_attains_six_sqrt_two
  basisLossless := fun ρ σ =>
    (wavefunction_basis_lossless_traceDist hadamardU hadamardU_isUnitary ρ σ).2
  pointerClassicality := fun ρ =>
    (orthogonal_records_eq_pinch czFamily czFamily_isUnitary
      (DensityState.maxMixed (Fin 2)) czFamily_orthogonal_on_maxMixed ρ).1

/-- Package-level Firewall 1 (Empirical Correspondence): no sound finite-horizon monitor on local
qubit observations can certify compatibility with eternal isolated local unitary evolution of `I/2`
(`AlwaysProductIsolated`), even when all local finite-prefix checks pass on a Bell-release trace. -/
theorem causal_space_projection_firewall1_prefix_wall (T : Nat)
    (refutes : List (DensityState (Fin 2)) → Bool)
    (hSound : ∀ tr, AlwaysProductIsolated tr → refutes (prefixOf T tr) = false)
    (cert : List (DensityState (Fin 2)) → Prop) :
    refutes (prefixOf T (bellReleaseTrace T)) = false ∧
    ¬ AlwaysProductIsolated (bellReleaseTrace T) ∧
    ¬ ((∀ tr, AlwaysProductIsolated tr → cert (prefixOf T tr)) ∧
       (∀ tr, cert (prefixOf T tr) → AlwaysProductIsolated tr)) := by
  have h := stage5_bell_release_verbal_ceiling T id cert refutes hSound
  exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` for `CausalSpaceProjectionLaw`. -/
noncomputable def causalSpaceFirewallWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F CausalSpaceSystem where
  Law := CausalSpaceProjectionLaw
  d := causalSpaceSystemWitness
  holds := causalSpaceProjectionLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- Package-level Firewall 2 (Evaluative Independence via `OperationalSpace.metaethical_firewall_universal`):
the full complex-causal-projection dynamical law never entails `Becoming.Unrestricted`. -/
theorem causal_space_projection_firewall2_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := causalSpaceFirewallWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (causalSpaceFirewallWitness p f)

/-- General Firewall 2 non-entailment for any target property of a free evaluative parameter
admitting a counter-value `v₀`. -/
theorem causal_space_projection_cannot_entail_target {V : Type*} (target : V → Prop)
    (v₀ : V) (hFail : ¬ target v₀) :
    ¬ ∀ (d : CausalSpaceSystem) (v : V), CausalSpaceProjectionLaw d → target v := by
  have hIndep : ParamIndep (fun (d : CausalSpaceSystem) (_ : V) => CausalSpaceProjectionLaw d) :=
    fun _ _ _ h => h
  exact hIndep.cannot_entail (Target := target)
    (d := causalSpaceSystemWitness) (v := v₀) (v₀ := v₀)
    causalSpaceProjectionLaw_inhabited hFail

end CausalSpaceProjection
