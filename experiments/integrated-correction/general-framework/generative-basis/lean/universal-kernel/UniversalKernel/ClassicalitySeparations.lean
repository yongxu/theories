import UniversalKernel.UniversalLaws
import ObservationalChannels.ObservationalFidelity
import QuantumOperatorLayer
import QuantumOperatorLayer.QuantumL3

/-!
# Four Classicality Separations — Tier +1 Classical/Commutative Separation (`UniversalKernel.ClassicalitySeparations`)

Phase C2 + Wave 1 Core Kernel II Downward Inversion, 27–28 November 2026. Separates
**four distinct Tier +1 predicates** (never conflated via `OR`, since separable quantum states
already satisfy `CHSH ≤ 2` and single-state marginals admit product couplings):

1. **`JointPOVMCompatiblePair`:** Joint positive operator-valued measurement realizing two
   prescribed projective measurements cleanly (`commuting_observables_joint_dist` holds vs.
   `pauli_xz_no_joint_povm` fails for `[X, Z] ≠ 0`). For effect matrices it is the matrix-free
   `OperationalSpace.JointEffectCompatible` (`jointPOVMCompatiblePair_iff_jointEffectCompatible`).
2. **`ProjectiveNonDisturbing`:** Lüders projective instrument preserves all Hermitian observable
   expectations (`luders_nondisturb_iff_commute` characterizes commutation iff non-disturbance).
   It gives the matrix-free `OperationalSpace.InstrumentNonDisturbing` of
   `ludersInstrument P hP` (`instrumentNonDisturbing_of_projectiveNonDisturbing`), so the Pauli-`Z`
   break `l3_pauliZ_not_nondisturbing` is the contrapositive of
   `OperationalSpace.Models.QuantumL3.l3_pauliZ_instrument_disturbs`.
3. **`UniversalBellLocality`:** Every bipartite state in a state family obeys `|CHSH| ≤ 2`
   (holds for classical LHV & diagonal/separable states; violated by `bellPhiPlus` at `2√2 > 2`).
   A family `CHSHBounded` in the operational composite obeys it
   (`universalBellLocality_of_chshBounded`, one way: it fixes one setting), so the separable case
   `l3_separable_bell_local` is a call of `l3_chsh_separable_vs_entangled`.
4. **`UniversalBroadcastable`:** Admissible channel broadcasting every state with exact
   marginals (holds for every classical `FinDist U` via `pushforward (fun x => (x, x))`;
   refuted for `KrausChannel` cloning of non-orthogonal states `|0⟩⟨0|` and `|+⟩⟨+|` by a call of
   `OperationalSpace.Models.QuantumL3.l3_no_cloning_zeroQubit_plusState`, the case of
   `OperationalSpace.no_cloning_of_product_dist_expansion` at that pair).
   `stateBroadcastable_iff_universalBroadcastable`: on an operational channel's marginal maps,
   `UniversalBroadcastable` is `OperationalSpace.StateBroadcastable` on every state.
-/

namespace UniversalKernel

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer

/-! ## Tier +1 Predicate 1: Joint POVM Compatibility -/

/-- Two binary projective pairs `(P₀, P₁)` and `(Q₀, Q₁)` on `ℂ^n` are `JointPOVMCompatiblePair`
when a single 4-outcome positive semidefinite POVM recovers all four operator marginals. -/
def JointPOVMCompatiblePair {n : Type*} [Fintype n] (P₀ P₁ Q₀ Q₁ : Matrix n n ℂ) : Prop :=
  ∃ G : Bool × Bool → Matrix n n ℂ,
    (∀ ab, IsPosSemidef (G ab)) ∧
    G (true, true) + G (true, false) = P₀ ∧
    G (false, true) + G (false, false) = P₁ ∧
    G (true, true) + G (false, true) = Q₀ ∧
    G (true, false) + G (false, false) = Q₁

/-- Any two commuting orthogonal projections admit a joint PSD operator table and exact joint
state marginals on every `ρ`. -/
theorem l3_commuting_joint_compatible {n ι κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [Fintype κ]
    (P : ι → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (Q : κ → Matrix n n ℂ) (hQ : IsOrthoProjFamily Q)
    (hcomm : ∀ a b, P a * Q b = Q b * P a)
    (ρ : DensityState n) :
    ObservationalFidelity.pushforward Prod.fst (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist P hP ρ ∧
    ObservationalFidelity.pushforward Prod.snd (commutingJointDist P hP Q hQ hcomm ρ) =
      orthoProjDist Q hQ ρ :=
  let h := commuting_observables_joint_dist P hP Q hQ hcomm ρ
  ⟨h.1, h.2.1⟩

/-- **Joint POVM table is joint effect compatibility
(`jointPOVMCompatiblePair_iff_jointEffectCompatible`):** for effect matrices `E` and `F`,
`JointPOVMCompatiblePair E (1 - E) F (1 - F)` is `OperationalSpace.JointEffectCompatible` of
their effects on `quantumBaseNormSpace n`: a case of
`OperationalSpace.Models.QuantumL3.jointEffectCompatible_iff_psd_table` through
`rieszHerm_effectOfMatrix`. -/
theorem jointPOVMCompatiblePair_iff_jointEffectCompatible {n : Type*} [Fintype n] [DecidableEq n]
    {E F : Matrix n n ℂ} (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E))
    (hF : IsPosSemidef F) (h1F : IsPosSemidef (1 - F)) :
    JointPOVMCompatiblePair E (1 - E) F (1 - F) ↔
      OperationalSpace.BinaryEffectCompatible
        (OperationalSpace.Models.QuantumL3.quantumBaseNormSpace n)
        (OperationalSpace.Models.QuantumL3.effectOfMatrix E hE h1E)
        (OperationalSpace.Models.QuantumL3.effectOfMatrix F hF h1F) := by
  rw [OperationalSpace.Models.QuantumL3.jointEffectCompatible_iff_psd_table,
    OperationalSpace.Models.QuantumL3.rieszHerm_effectOfMatrix,
    OperationalSpace.Models.QuantumL3.rieszHerm_effectOfMatrix]
  rfl

/-- **Tier +1 Separation 1 (`l3_pauli_not_joint_povm_compatible`):**
Non-commuting Pauli observables `Z` and `X` violate `JointPOVMCompatiblePair`. -/
theorem l3_pauli_not_joint_povm_compatible :
    ¬ JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus :=
  pauli_xz_no_joint_povm

/-! ## Tier +1 Predicate 2: Projective Non-Disturbance -/

/-- A projective family `(P, hP)` is universally `ProjectiveNonDisturbing` when its Lüders
instrument leaves every Hermitian observable's expectation invariant on every state `ρ`. -/
def ProjectiveNonDisturbing {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) : Prop :=
  ∀ (B : Matrix n n ℂ), IsHermitian B → ∀ ρ : DensityState n,
    (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace

/-- A single Hermitian observable `B` is left undisturbed by `P` iff `B` commutes with all `P k`. -/
theorem l3_nondisturb_iff_commutes {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (B : Matrix n n ℂ) (hB : IsHermitian B) :
    (∀ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace) ↔
      (∀ k, P k * B = B * P k) :=
  luders_nondisturb_iff_commute P hP B hB

/-- **Projective non-disturbance gives instrument non-disturbance
(`instrumentNonDisturbing_of_projectiveNonDisturbing`):** if `P`'s Lüders channel leaves every
Hermitian expectation invariant, its operational instrument
`OperationalSpace.Models.QuantumL3.ludersInstrument P hP` is
`OperationalSpace.InstrumentNonDisturbing`: every effect is read through its Riesz matrix
(`rieszHerm_eval`). The converse is recorded as open in the row NPF study note. -/
theorem instrumentNonDisturbing_of_projectiveNonDisturbing {n κ : Type*} [Fintype n]
    [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (h : ProjectiveNonDisturbing P hP) :
    OperationalSpace.InstrumentNonDisturbing
      (OperationalSpace.Models.QuantumL3.quantumBaseNormSpace n)
      (OperationalSpace.Models.QuantumL3.ludersInstrument P hP) := by
  intro e s
  change e.form ((OperationalSpace.Models.QuantumL3.ludersInstrument P hP).totalChannel.map s.val) =
    e.form s.val
  rw [OperationalSpace.Models.QuantumL3.rieszHerm_eval e.form,
    OperationalSpace.Models.QuantumL3.rieszHerm_eval e.form s.val,
    OperationalSpace.Models.QuantumL3.ludersInstrument_totalChannel_apply]
  exact congrArg Complex.re
    (h _ (OperationalSpace.Models.QuantumL3.rieszHerm_isHermitian e.form)
      (OperationalSpace.Models.QuantumL3.stateToDensity s))

/-- **Tier +1 Separation 2 (`l3_pauliZ_not_nondisturbing`):**
Measurement of Pauli `Z` fails `ProjectiveNonDisturbing`: by
`instrumentNonDisturbing_of_projectiveNonDisturbing`, the matrix-free
`OperationalSpace.Models.QuantumL3.l3_pauliZ_instrument_disturbs`. -/
theorem l3_pauliZ_not_nondisturbing :
    ¬ ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily := fun h =>
  OperationalSpace.Models.QuantumL3.l3_pauliZ_instrument_disturbs
    (instrumentNonDisturbing_of_projectiveNonDisturbing _ _ h)

/-! ## Tier +1 Predicate 3: Universal Bell-CHSH ≤ 2 Locality -/

/-- Universal Bell-CHSH `≤ 2` predicate over a designated state predicate `States`. -/
def UniversalBellLocality (States : DensityState (Fin 2 × Fin 2) → Prop) : Prop :=
  ∀ ρ, States ρ → |(ρ.mat * bellChshOp).trace.re| ≤ 2

/-- Classical LHV models satisfy the CHSH `≤ 2` bound for arbitrary finite hidden variables. -/
theorem l2_lhv_bell_local {Λ : Type*} [Fintype Λ]
    (p : ObservationalFidelity.FinDist Λ) (a₀ a₁ b₀ b₁ : Λ → ℝ)
    (ha₀ : ∀ l, |a₀ l| ≤ 1) (ha₁ : ∀ l, |a₁ l| ≤ 1)
    (hb₀ : ∀ l, |b₀ l| ≤ 1) (hb₁ : ∀ l, |b₁ l| ≤ 1) :
    |∑ l : Λ, p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| ≤ 2 :=
  lhv_chsh_le_two p a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁

/-- Diagonal (classical-embedded) bipartite qubit states satisfy `UniversalBellLocality`. -/
theorem l2_diagonal_bell_local :
    UniversalBellLocality (fun ρ => ∃ p : ObservationalFidelity.FinDist (Fin 2 × Fin 2),
      ρ = diagState p) := by
  rintro _ ⟨p, rfl⟩
  exact (diagonal_state_obeys_chsh_two p bellPhiPlus).2.2.1

/-- **`CHSHBounded` gives `UniversalBellLocality` (`universalBellLocality_of_chshBounded`):**
a state family `CHSHBounded` in `quantumBipartiteComposite (Fin 2) (Fin 2)` obeys
`UniversalBellLocality` (a case of `OperationalSpace.Models.QuantumL3.chshBounded_involutions` at
the standard CHSH involutions). One way only: `UniversalBellLocality` fixes one setting. -/
theorem universalBellLocality_of_chshBounded (S : DensityState (Fin 2 × Fin 2) → Prop)
    (h : OperationalSpace.CHSHBounded
      (OperationalSpace.Models.QuantumL3.quantumBipartiteComposite (Fin 2) (Fin 2))
      (fun s => S (OperationalSpace.Models.QuantumL3.stateToDensity s))) :
    UniversalBellLocality S := fun _ hρ =>
  OperationalSpace.Models.QuantumL3.chshBounded_involutions S h
    chshA₀_involution chshA₁_involution chshB₀_involution chshB₁_involution hρ

/-- Even separable quantum states obey `UniversalBellLocality`: a call of
`universalBellLocality_of_chshBounded` with the separable half of
`OperationalSpace.Models.QuantumL3.l3_chsh_separable_vs_entangled`. -/
theorem l3_separable_bell_local :
    UniversalBellLocality IsSeparable :=
  universalBellLocality_of_chshBounded IsSeparable
    OperationalSpace.Models.QuantumL3.l3_chsh_separable_vs_entangled.1

/-- **Tier +1 Separation 3 (`l3_full_quantum_violates_bell_local`):**
Over all bipartite `DensityState (Fin 2 × Fin 2)`, `UniversalBellLocality` fails (`bellPhiPlus`
reaches `2√2 > 2` and is non-separable). -/
theorem l3_full_quantum_violates_bell_local :
    ¬ UniversalBellLocality (fun _ => True) := by
  intro hAll
  have hle : |(bellPhiPlus.mat * bellChshOp).trace.re| ≤ 2 := hAll bellPhiPlus trivial
  have hpos : (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re := bell_chsh_eq_two_sqrt_two.2
  linarith [(abs_le.mp hle).2]

/-! ## Tier +1 Predicate 4: Universal State Broadcasting / Cloning -/

/-- A class of states `S` with marginals `m₁, m₂ : AdmissibleMap Prod S` has an admissible
broadcaster when a single admissible map `clone : AdmissibleMap S Prod` reproduces both
marginals identically on every state `s`. -/
def UniversalBroadcastable {S Prod : Type*}
    (m₁ m₂ : AdmissibleMap Prod S) (clone : AdmissibleMap S Prod) : Prop :=
  (∀ s, m₁.apply (clone.apply s) = s) ∧ (∀ s, m₂.apply (clone.apply s) = s)

/-- Classical finite distributions are universally broadcastable via diagonal pushforward. -/
noncomputable def classicalDiagBroadcast (U : Type*) [Fintype U] [DecidableEq U] :
    AdmissibleMap (ObservationalFidelity.FinDist U) (ObservationalFidelity.FinDist (U × U)) :=
  ⟨fun p => ObservationalFidelity.pushforward (fun x => (x, x)) p⟩

/-- Marginal map `fst` on bipartite finite distributions. -/
noncomputable def finDistMarginalFst (U : Type*) [Fintype U] :
    AdmissibleMap (ObservationalFidelity.FinDist (U × U)) (ObservationalFidelity.FinDist U) :=
  ⟨ObservationalFidelity.pushforward Prod.fst⟩

/-- Marginal map `snd` on bipartite finite distributions. -/
noncomputable def finDistMarginalSnd (U : Type*) [Fintype U] :
    AdmissibleMap (ObservationalFidelity.FinDist (U × U)) (ObservationalFidelity.FinDist U) :=
  ⟨ObservationalFidelity.pushforward Prod.snd⟩

/-- **Tier +1 Positive 4 (`l2_classical_universal_broadcastable`):**
Every finite classical probability distribution admits exact universal broadcasting. -/
theorem l2_classical_universal_broadcastable (U : Type*) [Fintype U] [DecidableEq U] :
    UniversalBroadcastable (finDistMarginalFst U) (finDistMarginalSnd U)
      (classicalDiagBroadcast U) := by
  constructor <;> intro p <;> apply ObservationalFidelity.FinDist.ext <;> intro u <;>
    simp only [finDistMarginalFst, finDistMarginalSnd, classicalDiagBroadcast,
      ObservationalFidelity.pushforward, FiniteProb.pushforward, Fintype.sum_prod_type]
  · rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single u]
      · simp only [Prod.mk.injEq]
        rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro b _ hb
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [Prod.mk.injEq]
        by_cases hxu : x = u
        · subst hxu; simp [Ne.symm hb]
        · simp [hxu]
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ u) h
  · rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, Prod.mk.injEq]
        rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hbu : b = u
      · subst hbu
        simp only [↓reduceIte, Prod.mk.injEq]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa]
      · simp [hbu]
    · intro h; exact absurd (Finset.mem_univ u) h

/-- `UniversalBroadcastable` of the marginal and broadcast maps of an operational channel is
`OperationalSpace.StateBroadcastable` on every state: the two predicates are one. -/
theorem stateBroadcastable_iff_universalBroadcastable {V : Type*} {V₂ : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : OperationalSpace.BaseNormSpace V} {B₂ : OperationalSpace.BaseNormSpace V₂}
    (C : OperationalSpace.BipartiteComposite B B B₂) (Φ : OperationalSpace.OperationalChannel B B₂) :
    OperationalSpace.Broadcasts C (fun _ => True) Φ ↔
      UniversalBroadcastable C.margLeft.toAdmissibleMap C.margRight.toAdmissibleMap
        Φ.toAdmissibleMap :=
  ⟨fun h => ⟨fun s => (h s trivial).1, fun s => (h s trivial).2⟩,
    fun h s _ => ⟨h.1 s, h.2 s⟩⟩

/-- Computational `|0⟩⟨0|` qubit density state (`QuantumOperatorLayer.ket0State`). -/
noncomputable abbrev zeroQubitState : DensityState (Fin 2) :=
  ket0State

/-- Product density state `ρ ⊗ₖ σ` (`QuantumOperatorLayer.DensityState.kronecker`). -/
noncomputable abbrev prodDensity {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ρ : DensityState m) (σ : DensityState n) :
    DensityState (m × n) :=
  DensityState.kronecker ρ σ

/-- **Tier +1 Separation 4 (`l3_no_universal_quantum_cloning`):**
No CPTP `KrausChannel` on qubits can clone even the two pure states `|0⟩⟨0|` and `|+⟩⟨+|`.
A call of `OperationalSpace.Models.QuantumL3.l3_no_cloning_zeroQubit_plusState`, the case of
the matrix-free `OperationalSpace.no_cloning_of_product_dist_expansion` (backed directly by
`OperationalChannel.baseDist_dpi`) at that pair. -/
theorem l3_no_universal_quantum_cloning {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    ¬ (Φ.applyDensity zeroQubitState = prodDensity zeroQubitState zeroQubitState ∧
       Φ.applyDensity plusState = prodDensity plusState plusState) :=
  OperationalSpace.Models.QuantumL3.l3_no_cloning_zeroQubit_plusState Φ

end UniversalKernel
