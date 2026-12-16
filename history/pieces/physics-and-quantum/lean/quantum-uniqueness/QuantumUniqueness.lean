import QuantumUniqueness.LocalOrthogonality
import QuantumUniqueness.InformationCausality
import QuantumUniqueness.EntropicObstruction
import QuantumUniqueness.BlochBallUniqueness
import QuantumUniqueness.BoxworldDynamicalTriviality
import Becoming.Kernel.Modal
import ProjectionAudit.Core
import OperationalSpace.Base

/-!
# QuantumUniqueness — Post-Quantum Obstructions, Conditional Bloch-Ball Criterion & Firewalls (`CFP5`)

Row `CFP5` (4 December 2026). Brings together three distinct mathematical-physics components:

1. **Four Post-Quantum Obstructions on `NSBox` / `gbit` / `gbitBip`:**
   - `LocalOrthogonality`: single-copy `PR`-box blindness under `LO₁`, two-copy `PR ⊗ PR`
     refutation (`5 / 4 > 1`) under `LO₂`, isotropic `LO₂` threshold `4 / √5 - 1`, Tsirelson
     compatibility on the 5-event clique `lo2Clique`, and quantum projective `LO` satisfaction.
   - `InformationCausality`: exact `NSBox` bridge to `FrontierB.PostQuantumUniversality.prBoxState`,
     genuine shared-randomness local depolarization to isotropic boxes, nested depth-`n` van Dam
     tree protocol, exact biconditional `SatisfiesDepolarizedVanDamIC p ↔ |chshScore p| ≤ 2√2`,
     and the Allcock et al. (2009) asymmetric counterexample (`allcockBiasedBox`) passing
     depolarized IC while exceeding the Uffink bound (`221/200 > 1`).
   - `BoxworldDynamicalTriviality`: discrete $D_4$ reversible symmetry group on `gbit`, dual-cone
     separability of all 16 bipartite `gbit` product rays, Gross–Müller–Colbeck–Dahlsten collapse
     forbidding reversible entanglement generation (`|CHSH| ≤ 2`), and quantum unitary
     `bellPrepUnitary` contrast (`CHSH = 2√2 > 2`).
   - `EntropicObstruction`: pure-state nonzero measurement entropy (`log 2`) on `prBoxState`,
     Short–Wehner / Barnum et al. `¬ Nonempty ConsistentCausalEntropyOnPRBox`, and explicit
     `ClassicalJointPRDist` refutation.
2. **Conditional $D = 3$ Locally-Tomographic Self-Dual Bloch-Ball EPR Criterion (`BlochBallUniqueness`):**
   - Lorentz-cone self-duality (`ballGPT_self_dual`) and all-pairs Householder pure-state
     transitivity (`ballGPT_orthogonal_pure_transitive`) for all `D`, isometric identifications
     `D = 1` (classical bit), `D = 2` (real rebit), `D = 3` (complex qubit), and
     `selfDual_ansatz_epr_candidate_forces_D_eq_three` / `selfDual_bilinear_epr_forces_D_eq_three`
     forcing `D = 3` under the explicit local-tomography and self-dual EPR normalization ansatz.
3. **`QuantumL3` Reference Witnesses (`EntropicObstruction` & `BoxworldDynamicalTriviality`):**
   - Unitary Bell-state entanglement generation (`bellPrepUnitary`, `CHSH = 2√2 > 2`) and
     Reeb–Wolf / `CZ` einselection entropy balance on `QuantumL3`.

## Honest Scope and What Is Not Proved

- **No `NSBox → BallVec D` or `NSBox → ℂ²` Derivation:** This package does **not** derive Euclidean
  Bloch-ball geometry or finite-dimensional Hilbert space from `NSBox` / device-independent
  axioms alone; `BlochBallUniqueness` takes the Euclidean ball and local-tomographic self-dual EPR
  ansatz (`IsSelfDualAnsatzEPRCandidate`) as explicit inputs.
- **Depolarized IC & Specific 5-Event `LO₂` Clique:** `SatisfiesDepolarizedVanDamIC` characterizes
  the locally depolarized isotropic reduction (`|CHSH| ≤ 2√2`) and is strictly weaker than full
  quantum/IC realizability (witnessed by `allcock_biased_box_passes_depolarized_ic_exceeds_uffink`);
  `tsirelson_satisfies_lo2_clique` checks the specific 5-event clique `lo2Clique`.
- **Logical `ParamIndep` Boundary Schemas (`\tilde{Q} \setminus Q` and `d > 2`):**
  `almost_quantum_static_law_cannot_separate` and `quantum_uniqueness_open_frontier_wall` are the
  two generic **0-axiom** logical `ParamIndep` non-entailment schemas showing that `tag`- or
  `dim`-independent predicates cannot constrain external parameters; the concrete uniform-box
  instantiation `almost_quantum_lo_boundary_firewall` uses standard axioms
  `{Classical.choice, Quot.sound, propext}` (via `uniformBox_satisfies_staticLOAndTsirelson`).
  None of these schemas constructs an actual `\tilde{Q} \setminus Q` non-quantum correlation
  table or a `d > 2` contextuality/Jordan-algebra classification inside Lean.
- **Firewall 1 (Rule 2 Empirical Correspondence):** `EmpiricalPrefixMonitor` inspects finite lists
  of exact `NSBox` tables for `|chshScore b| > 2√2` (not finite-sample statistical error bars,
  `LO₂`, or full tomography), returning `some false` on violation or `none` otherwise, and never
  certifies eternal realization from finite prefixes.
- **Firewall 2 (Evaluative Independence):** `QuantumUniquenessLaw` over `QuantumUniquenessSystem`
  is `ParamIndep` of external normative/evaluative parameters (`quantum_uniqueness_param_indep_firewall`)
  and never entails `Becoming.Unrestricted` or Stratum-3 commitments (`生生`).
-/

namespace QuantumUniqueness

open scoped BigOperators Matrix Kronecker
open OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3
open FrontierB.PostQuantumUniversality QuantumOperatorLayer QuantumMultiBody
open CausalFlowPhysics InevitableLaws Becoming.Kernel.Modal ProjectionAudit UmegakiDPI

/-! ## Section 1: Contingent Uniqueness System, Law & Cross-Pillar Consequences -/

/-- Contingent operational configuration pairing a 2-input 2-output no-signaling box `box : NSBox`,
a bipartite `gbit` state `gbitState` and reversible automorphism `gbitAuto`, and a `ballDim`-
dimensional locally tomographic bipartite Bloch-ball candidate `eprMat : BallBip ballDim`. -/
structure QuantumUniquenessSystem where
  box : NSBox
  gbitState : State gbitBipBaseNormSpace
  gbitAuto : RevAuto gbitBipBaseNormSpace
  ballDim : ℕ
  eprMat : BallBip ballDim

/-- Contingent physical-uniqueness law on `sys : QuantumUniquenessSystem` (zero universal
padding): requires depolarized van Dam IC on `sys.box`, separability of `sys.gbitState`, and the
locally tomographic self-dual EPR ansatz `IsSelfDualAnsatzEPRCandidate` on `sys.eprMat`
(forcing `sys.ballDim = 3` and excluding `D = 4` as well as `prBoxTable`/`prBoxState`). -/
structure QuantumUniquenessLaw (sys : QuantumUniquenessSystem) : Prop where
  depolarizedIC : SatisfiesDepolarizedVanDamIC sys.box
  gbitSeparable : IsSeparableState gbitBipartiteComposite sys.gbitState
  eprSelfDualCandidate : IsSelfDualAnsatzEPRCandidate sys.ballDim sys.eprMat

theorem inv_sqrt_two_abs_le_one : |1 / Real.sqrt 2| ≤ 1 := by
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one hs_pos).mpr hs_ge1

/-- Canonical inhabited system witness at Tsirelson bias `E = 1 / √2`, separable product `gbit`
vertex, identity `gbitBip` automorphism, `ballDim = 3`, and `ballEPRMat 3 1`. -/
noncomputable def quantumUniquenessSystemWitness : QuantumUniquenessSystem where
  box := isotropicBox (1 / Real.sqrt 2) inv_sqrt_two_abs_le_one
  gbitState := gbitBipartiteComposite.prodState (gbitVertex true true) (gbitVertex true true)
  gbitAuto := RevAuto.id gbitBipBaseNormSpace
  ballDim := 3
  eprMat := ballEPRMat 3 1

/-- Constructive inhabitation of `QuantumUniquenessLaw` on `quantumUniquenessSystemWitness`. -/
theorem quantumUniquenessLaw_inhabited :
    QuantumUniquenessLaw quantumUniquenessSystemWitness where
  depolarizedIC := by
    apply (depolarized_vanDam_ic_iff_tsirelson _).mpr
    change |chshScore (isotropicBox (1 / Real.sqrt 2) inv_sqrt_two_abs_le_one)| ≤ 2 * Real.sqrt 2
    rw [isotropicBox_chsh_eq]
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have heq : 4 * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := by
      field_simp [hs_pos.ne']
      nlinarith [hs_sq]
    rw [heq, abs_of_nonneg (by positivity)]
  gbitSeparable :=
    ⟨1, fun _ => 1, fun _ => gbitVertex true true, fun _ => gbitVertex true true,
      fun _ => zero_le_one, by simp, by simp [quantumUniquenessSystemWitness]⟩
  eprSelfDualCandidate := ballEPRMat_D3_is_selfDual_ansatz_candidate

/-- Any `sys` satisfying `QuantumUniquenessLaw sys` must obey the Tsirelson CHSH bound on
`sys.box` AND have Bloch-ball dimension `sys.ballDim = 3`. -/
theorem quantumUniquenessLaw_forces_tsirelson_and_dim (sys : QuantumUniquenessSystem)
    (h : QuantumUniquenessLaw sys) :
    |chshScore sys.box| ≤ 2 * Real.sqrt 2 ∧ sys.ballDim = 3 :=
  ⟨depolarized_ic_implies_chsh_le_tsirelson sys.box h.depolarizedIC,
   selfDual_ansatz_epr_candidate_forces_D_eq_three h.eprSelfDualCandidate⟩

/-- Any `sys` satisfying `QuantumUniquenessLaw sys` keeps the depolarized isotropic reduction of
`sys.box` inside the 5-event `lo2Clique` ceiling (`≤ 1`). -/
theorem quantumUniquenessLaw_iso_lo2_clique (sys : QuantumUniquenessSystem)
    (h : QuantumUniquenessLaw sys) :
    (lo2Clique.map (isoBoxEventProb2 (|chshScore sys.box| / 4))).sum ≤ 1 := by
  have hTsir := depolarized_ic_implies_chsh_le_tsirelson sys.box h.depolarizedIC
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2s : 2 * Real.sqrt 2 / 4 = 1 / Real.sqrt 2 := by
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  have hE_nonneg : 0 ≤ |chshScore sys.box| / 4 := by positivity
  have hE_le : |chshScore sys.box| / 4 ≤ 1 / Real.sqrt 2 := by linarith
  have hMono :
      (lo2Clique.map (isoBoxEventProb2 (|chshScore sys.box| / 4))).sum ≤
        (lo2Clique.map (isoBoxEventProb2 (1 / Real.sqrt 2))).sum := by
    rw [lo2Clique_iso_sum, lo2Clique_iso_sum]
    have h1 : 0 ≤ (1 + |chshScore sys.box| / 4) / 4 := by linarith
    have h2 : (1 + |chshScore sys.box| / 4) / 4 ≤ (1 + 1 / Real.sqrt 2) / 4 := by linarith
    have hsq : ((1 + |chshScore sys.box| / 4) / 4) ^ 2 ≤ ((1 + 1 / Real.sqrt 2) / 4) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    linarith
  exact hMono.trans tsirelson_satisfies_lo2_clique

/-- Under `QuantumUniquenessLaw sys`, reversible automorphism `sys.gbitAuto` preserves separability
of `sys.gbitState`. -/
theorem quantumUniquenessLaw_preserves_gbit_separability (sys : QuantumUniquenessSystem)
    (h : QuantumUniquenessLaw sys) :
    IsSeparableState gbitBipartiteComposite (sys.gbitAuto.fwd.applyState sys.gbitState) :=
  gbitBip_revAuto_preserves_separable sys.gbitAuto h.gbitSeparable

/-- `QuantumUniquenessLaw sys` strictly excludes `sys.ballDim = 4` (closing the `D = 4` loophole). -/
theorem quantumUniquenessLaw_forbids_dim_four (sys : QuantumUniquenessSystem)
    (h : QuantumUniquenessLaw sys) : sys.ballDim ≠ 4 := by
  have h3 := selfDual_ansatz_epr_candidate_forces_D_eq_three h.eprSelfDualCandidate
  omega

/-- `QuantumUniquenessLaw sys` strictly excludes `sys.gbitState = prBoxState`. -/
theorem quantumUniquenessLaw_forbids_prBox_state (sys : QuantumUniquenessSystem)
    (h : QuantumUniquenessLaw sys) : sys.gbitState ≠ prBoxState := by
  intro hEq
  have hSep : IsSeparableState gbitBipartiteComposite prBoxState := by
    rw [← hEq]
    exact h.gbitSeparable
  have hBound := chsh_le_two_of_separable gbitBipartiteComposite prBoxState hSep
    gbitEffX gbitEffY gbitEffX gbitEffY
  rw [prBox_chsh_eq_four] at hBound
  norm_num at hBound

/-- No `sys` satisfying `QuantumUniquenessLaw sys` can instantiate the Popescu–Rohrlich box in
either `sys.box` (`NSBox`) or `sys.gbitState` (`gbitBipBaseNormSpace`). -/
theorem prBox_inadmissible_under_uniqueness_law (sys : QuantumUniquenessSystem)
    (h : QuantumUniquenessLaw sys) :
    sys.box ≠ prBoxTable ∧ sys.gbitState ≠ prBoxState := by
  refine ⟨?_, quantumUniquenessLaw_forbids_prBox_state sys h⟩
  intro hEq
  have hIC := h.depolarizedIC
  rw [hEq] at hIC
  exact prBox_violates_depolarized_ic_at_depth_one hIC

/-- Joint post-quantum PR-box obstruction across depolarized Information Causality and Short–Wehner
causal entropy consistency. -/
theorem prBox_joint_ic_and_entropy_refutation :
    ¬ SatisfiesDepolarizedVanDamIC prBoxTable ∧ ¬ Nonempty ConsistentCausalEntropyOnPRBox :=
  ⟨prBox_violates_depolarized_ic_at_depth_one, no_consistent_causal_entropy_on_prBox⟩

/-! ## Section 2: Firewall 1 — Rule 2 Empirical Correspondence & Logical Boundary Schemas -/

/-- Infinite stream of observed 2-input 2-output no-signaling boxes. -/
abbrev BoxTrace : Type := ℕ → NSBox

/-- Finite length-`T` prefix extracted from an empirical `BoxTrace`. -/
def boxPrefixOf (T : ℕ) (tr : BoxTrace) : List NSBox :=
  List.ofFn (fun k : Fin T => tr k.val)

/-- Eternal compliance predicate: every box along the trace satisfies `SatisfiesDepolarizedVanDamIC`
(equivalently `|chshScore| ≤ 2√2`). -/
def AlwaysDepolarizedIC (tr : BoxTrace) : Prop :=
  ∀ t : ℕ, SatisfiesDepolarizedVanDamIC (tr t)

/-- Constant uniform-random box trace (`E = 0`), eternally satisfying `AlwaysDepolarizedIC`. -/
noncomputable def uniformBoxTrace : BoxTrace :=
  fun _ => isotropicBox 0 (by norm_num)

/-- Trace matching `uniformBoxTrace` on `t < T` and switching to `prBoxTable` at `t ≥ T`. -/
noncomputable def prReleaseTrace (T : ℕ) : BoxTrace :=
  fun t => if t < T then isotropicBox 0 (by norm_num) else prBoxTable

theorem uniformBoxTrace_always_depolarized_ic : AlwaysDepolarizedIC uniformBoxTrace := by
  intro _
  rw [depolarized_vanDam_ic_iff_tsirelson, uniformBoxTrace, isotropicBox_chsh_eq]
  simp

theorem prReleaseTrace_agrees (T : ℕ) :
    boxPrefixOf T (prReleaseTrace T) = boxPrefixOf T uniformBoxTrace := by
  unfold boxPrefixOf
  congr 1
  funext k
  simp [prReleaseTrace, uniformBoxTrace, k.isLt]

theorem prReleaseTrace_not_always_depolarized_ic (T : ℕ) :
    ¬ AlwaysDepolarizedIC (prReleaseTrace T) := by
  intro hAll
  have hT := hAll T
  have hPR : prReleaseTrace T T = prBoxTable := by simp [prReleaseTrace]
  rw [hPR] at hT
  exact prBox_violates_depolarized_ic_at_depth_one hT

/-- Exact-table finite-prefix monitor checking observed `NSBox` CHSH scores against the Tsirelson
ceiling `2√2` (this checks exact `NSBox` probability tables only, not finite-sample statistical
error bars, `LO₂`, or full state tomography). Returns `some false` (refutation) when any box in
the finite prefix violates `2√2`, and returns `none` (undecided) otherwise — NEVER returning
`some true` (eternal certification). -/
noncomputable def EmpiricalPrefixMonitor (samples : List NSBox) : Option Bool :=
  if ∃ b ∈ samples, 2 * Real.sqrt 2 < |chshScore b| then some false else none

/-- **Firewall 1a (`empirical_prefix_monitor_sound_never_certifies`):**
`EmpiricalPrefixMonitor` is sound on exact-box refutations (`some false` implies a prefix box
violates `SatisfiesDepolarizedVanDamIC`), returns `none` (undecided) when all prefix boxes
satisfy `SatisfiesDepolarizedVanDamIC`, and never returns `some true`. -/
theorem empirical_prefix_monitor_sound_never_certifies (samples : List NSBox) :
    (EmpiricalPrefixMonitor samples = some false →
      ¬ ∀ b ∈ samples, SatisfiesDepolarizedVanDamIC b) ∧
    ((∀ b ∈ samples, SatisfiesDepolarizedVanDamIC b) → EmpiricalPrefixMonitor samples = none) ∧
    EmpiricalPrefixMonitor samples ≠ some true := by
  unfold EmpiricalPrefixMonitor
  split_ifs with h
  · refine ⟨fun _ hAll => ?_, fun hAll => ?_, by simp⟩
    · rcases h with ⟨b, hb, hgt⟩
      have hTsir := depolarized_ic_implies_chsh_le_tsirelson b (hAll b hb)
      linarith
    · exfalso
      rcases h with ⟨b, hb, hgt⟩
      have hTsir := depolarized_ic_implies_chsh_le_tsirelson b (hAll b hb)
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro hEq
      cases hEq
    · intro _
      rfl
    · simp

/-- **Firewall 1b (`quantum_uniqueness_firewall1_prefix_wall`):**
No sound finite-horizon prefix refuter `refutes : List NSBox → Bool` can distinguish `uniformBoxTrace`
from `prReleaseTrace T`, and no prefix certificate `cert : List NSBox → Prop` can be both sound
and complete for `AlwaysDepolarizedIC`. -/
theorem quantum_uniqueness_firewall1_prefix_wall (T : ℕ)
    (refutes : List NSBox → Bool)
    (hSound : ∀ tr, AlwaysDepolarizedIC tr → refutes (boxPrefixOf T tr) = false)
    (cert : List NSBox → Prop) :
    refutes (boxPrefixOf T (prReleaseTrace T)) = false ∧
    ¬ AlwaysDepolarizedIC (prReleaseTrace T) ∧
    ¬ ((∀ tr, AlwaysDepolarizedIC tr → cert (boxPrefixOf T tr)) ∧
       (∀ tr, cert (boxPrefixOf T tr) → AlwaysDepolarizedIC tr)) := by
  have hAgree : boxPrefixOf T (prReleaseTrace T) = boxPrefixOf T uniformBoxTrace :=
    prReleaseTrace_agrees T
  have hRef : refutes (boxPrefixOf T (prReleaseTrace T)) = false := by
    rw [hAgree]
    exact hSound uniformBoxTrace uniformBoxTrace_always_depolarized_ic
  have hNot : ¬ AlwaysDepolarizedIC (prReleaseTrace T) :=
    prReleaseTrace_not_always_depolarized_ic T
  have hSit : Situational (boxPrefixOf T) AlwaysDepolarizedIC :=
    ⟨uniformBoxTrace, prReleaseTrace T, hAgree.symm, uniformBoxTrace_always_depolarized_ic, hNot⟩
  have hNoCert :
      ¬ ((∀ tr, AlwaysDepolarizedIC tr → cert (boxPrefixOf T tr)) ∧
         (∀ tr, cert (boxPrefixOf T tr) → AlwaysDepolarizedIC tr)) := by
    rintro ⟨hComp, hCertSound⟩
    exact (situational_not_verbalInvariant hSit)
      ⟨cert, fun tr => ⟨fun h => hCertSound tr h, fun h => hComp tr h⟩⟩
  exact ⟨hRef, hNot, hNoCert⟩

/-- **Logical `ParamIndep` Boundary Schema (`quantum_uniqueness_open_frontier_wall`):**
One of the two generic 0-axiom **logical `ParamIndep` boundary schemas** (alongside
`almost_quantum_static_law_cannot_separate`, whereas the concrete `almost_quantum_lo_boundary_firewall`
instantiation uses `{Classical.choice, Quot.sound, propext}`), showing that:
1. Any `ParamIndep` static device-independent law over `(D, tag : Bool)` (such as
   `StaticLOAndTsirelson`) cannot constrain an external realization tag `tag` to `true`;
2. Any `ParamIndep` law over `(D, d : ℕ)` cannot constrain `d = 2`.
This theorem does **not** construct an actual `\tilde{Q} \setminus Q` non-quantum correlation table
or a `d > 2` Kochen–Specker / Jordan-algebra model inside Lean; external `\tilde{Q} \setminus Q`
constructions come from Navascués et al. (2015) and multi-source real-vs-complex network separation
is formalized separately in `CausalSpaceProjection.RenouNetwork`. -/
theorem quantum_uniqueness_open_frontier_wall {D : Type*}
    (staticLaw : D → Bool → Prop)
    (hIndTag : ParamIndep staticLaw)
    {d0 : D} {tag0 : Bool} (hStatic : staticLaw d0 tag0)
    (qubitBallLaw : D → ℕ → Prop)
    (hIndDim : ParamIndep qubitBallLaw)
    {d1 : D} {hilbDim : ℕ} (hBall : qubitBallLaw d1 hilbDim) :
    ¬ (∀ d' tag', staticLaw d' tag' → tag' = true) ∧
    ¬ (∀ d' dim', qubitBallLaw d' dim' → dim' = 2) :=
  ⟨(almost_quantum_static_law_cannot_separate staticLaw hIndTag hStatic).2,
   hIndDim.cannot_entail (Target := fun n => n = 2) hBall (v₀ := 3) (by decide : ¬ (3 = 2))⟩

/-! ## Section 3: Firewall 2 — Evaluative Independence (`QuantumUniquenessLaw` & `ParamIndep`) -/

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` for the unpadded contingent
`QuantumUniquenessLaw`. -/
noncomputable def quantumUniquenessFirewallWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F QuantumUniquenessSystem where
  Law := QuantumUniquenessLaw
  d := quantumUniquenessSystemWitness
  holds := quantumUniquenessLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Firewall 2a (`quantum_uniqueness_firewall_not_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, the contingent `QuantumUniquenessLaw`
never entails `Becoming.Unrestricted`. -/
theorem quantum_uniqueness_firewall_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := quantumUniquenessFirewallWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (quantumUniquenessFirewallWitness p f)

/-- **Firewall 2b (`quantum_uniqueness_param_indep_firewall`):**
Over the contingent domain law `QuantumUniquenessLaw` on `QuantumUniquenessSystem`, any external
normative or measurement-ontology commitment `target : V → Prop` admitting a counter-value `v₀`
satisfies `ParamIndep` and is never entailed (`¬ ∀ d v, QuantumUniquenessLaw d → target v`). -/
theorem quantum_uniqueness_param_indep_firewall {V : Type*} (target : V → Prop)
    (v₀ : V) (hFail : ¬ target v₀) :
    ParamIndep (fun (d : QuantumUniquenessSystem) (_ : V) => QuantumUniquenessLaw d) ∧
    ¬ (∀ (d : QuantumUniquenessSystem) (v : V), QuantumUniquenessLaw d → target v) := by
  have hInd : ParamIndep (fun (d : QuantumUniquenessSystem) (_ : V) => QuantumUniquenessLaw d) :=
    fun _ _ _ h => h
  exact ⟨hInd,
    hInd.cannot_entail (Target := target) (d := quantumUniquenessSystemWitness)
      (v := v₀) (v₀ := v₀) quantumUniquenessLaw_inhabited hFail⟩

end QuantumUniqueness
