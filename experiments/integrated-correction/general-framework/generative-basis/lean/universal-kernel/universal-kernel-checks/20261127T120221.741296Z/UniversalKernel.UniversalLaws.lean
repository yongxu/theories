import UniversalKernel.Base

/-!
# Universal Process Kernel — Proved-Once Cross-Substrate Laws (`UniversalKernel.UniversalLaws`)

AI-written (Phase C2, 27 November 2026). Formalizes Tier 0b substrate-independent laws proved
once against `AdmissibleMap`, `Distinguishability`, and `ContractiveTube`, and bridges
`QuantumOperatorLayer` commutant-drain blindness directly onto Tier 0a (`Becoming.Frame`):

1. **Typed Data Processing (`dpi_id`, `dpi_comp`, `dpi_iter`, `contractive_iter`):**
   Non-expansive data processing (`IsNonExpansiveDPI`, `coeff ≤ 1`) composes across arbitrary
   typed carriers and iterates cleanly; strict `α`-contraction iterates at rate `α ^ n`.
2. **Contractive Tube → Inductive Viability Certificate (`ContractiveTube.toViabilityInvariant`,
   `ContractiveTube.toViabilityCertificate`, `ContractiveTube.certifies_kernel`):**
   Builds a genuine `Becoming.Viability.Certificate (detProcess T.step) T.viable` over the
   tube invariant `dist s (ref s) ≤ R` without circularly assuming a certificate.
3. **Genuine `L3` Viability Split & Widening Healing Calling Tier 0a
   (`l3_commutant_drain_viability_split`, `l3_commutant_widening_heals`):**
   Pairs `SubalgebraBoundary.commutant_drain_blind_to_local` with explicit quantum viability
   guard `quantumExpectGuard B ρ := (B * ρ.mat).trace.re = 1`, directly calling
   `Becoming.agree_refutes_factorizing_cert` and `Becoming.widening_heals_pair_breaks_agree`.
4. **Standalone Metaethical Firewall (`metaethical_firewall_universal`):**
   Grounds `MetaethicalFirewallWitness` in `Becoming.MasterSpine.masterSpine_cannot_entail_unrestricted`
   with an explicit inhabited descriptive state and falsifying adverse evaluation.
-/

namespace UniversalKernel

open QuantumOperatorLayer

universe u v w

/-! ## Section 1: Typed Data Processing Composition & Iteration -/

/-- Identity maps obey non-expansive DPI on every `Distinguishability`. -/
theorem dpi_id {S : Type u} (dS : Distinguishability S) :
    IsNonExpansiveDPI dS dS (AdmissibleMap.id S) :=
  fun _ _ => le_rfl

/-- Composition of two non-expansive DPI maps preserves non-expansive DPI across typed carriers. -/
theorem dpi_comp {S : Type u} {T : Type v} {W : Type w}
    {dS : Distinguishability S} {dT : Distinguishability T} {dW : Distinguishability W}
    {g : AdmissibleMap T W} {f : AdmissibleMap S T}
    (hg : IsNonExpansiveDPI dT dW g) (hf : IsNonExpansiveDPI dS dT f) :
    IsNonExpansiveDPI dS dW (g.comp f) :=
  fun x y => (hg (f.apply x) (f.apply y)).trans (hf x y)

/-- `n`-step iteration of a non-expansive self-map preserves non-expansiveness. -/
theorem dpi_iter {S : Type u} {dS : Distinguishability S}
    {f : AdmissibleMap S S} (hf : IsNonExpansiveDPI dS dS f) :
    ∀ (n : ℕ) (x y : S), dS.dist (Nat.iterate f.apply n x) (Nat.iterate f.apply n y) ≤ dS.dist x y
  | 0, _, _ => le_rfl
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hf _ _).trans (dpi_iter hf n x y)

/-- `n`-step iteration of an `α`-contractive self-map scales distinguishability by `α ^ n`. -/
theorem contractive_iter {S : Type u} {dS : Distinguishability S}
    {f : AdmissibleMap S S} {α : ℝ} (hα : 0 ≤ α)
    (hf : IsContractiveMap dS dS α f) :
    ∀ (n : ℕ) (x y : S),
      dS.dist (Nat.iterate f.apply n x) (Nat.iterate f.apply n y) ≤ α ^ n * dS.dist x y
  | 0, x, y => by simp
  | n + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc
      dS.dist (f.apply (Nat.iterate f.apply n x)) (f.apply (Nat.iterate f.apply n y))
          ≤ α * dS.dist (Nat.iterate f.apply n x) (Nat.iterate f.apply n y) := hf _ _
      _ ≤ α * (α ^ n * dS.dist x y) := mul_le_mul_of_nonneg_left (contractive_iter hα hf n x y) hα
      _ = (α * α ^ n) * dS.dist x y := (mul_assoc _ _ _).symm

/-! ## Section 2: Contractive Tube Constructively Certifies Viability -/

/-- Closed metric band `{s | dist s (ref s) ≤ radius}` of a `ContractiveTube`. -/
def ContractiveTube.tubeSet {S : Type u} (T : ContractiveTube S) (s : S) : Prop :=
  T.metric.dist s (T.ref s) ≤ T.radius

/-- The contractive tube band is an inductive invariant of `detProcess T.step`. -/
theorem ContractiveTube.toViabilityInvariant {S : Type u} (T : ContractiveTube S) :
    Becoming.Invariant (detProcess T.step) T.tubeSet := by
  intro s _ t hstep hs
  subst hstep
  unfold ContractiveTube.tubeSet at hs ⊢
  calc
    T.metric.dist (T.step s) (T.ref (T.step s))
        ≤ T.α * T.metric.dist s (T.ref s) + T.ε := T.hStepContract s
    _ ≤ T.α * T.radius + T.ε :=
      add_le_add (mul_le_mul_of_nonneg_left hs T.hAlphaNonneg) le_rfl
    _ ≤ T.radius := T.hRadiusClosed

/-- Constructive `Becoming.Viability.Certificate` built directly from `ContractiveTube`
without assuming any external viability certificate. -/
theorem ContractiveTube.toViabilityCertificate {S : Type u} (T : ContractiveTube S) :
    Becoming.Viability.Certificate (detProcess T.step) T.viable T.tubeSet :=
  ⟨T.hTubeSound, T.toViabilityInvariant⟩

/-- Every state in `T.tubeSet` belongs to the eternal `Becoming.Viability.Kernel` of `detProcess T.step`. -/
theorem ContractiveTube.certifies_kernel {S : Type u} (T : ContractiveTube S)
    {s : S} (hs : T.tubeSet s) :
    Becoming.Viability.Kernel (detProcess T.step) T.viable s :=
  (T.toViabilityCertificate).kernel hs

/-! ## Section 3: Genuine L3 Commutant-Drain Viability Split Calling Tier 0a -/

/-- Local expectation agreement relative to a Type I subalgebra `localSubalgebra I J`. -/
def LocalSubalgebraAgree {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (ρ₁ ρ₂ : DensityState (SectorIdx I J)) : Prop :=
  ∀ A ∈ QuantumOperatorLayer.localSubalgebra I J, (A * ρ₁.mat).trace = (A * ρ₂.mat).trace

/-- Quantum viability guard thresholding a commutant observable `B` at expectation `1`. -/
def quantumExpectGuard {n : Type} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (ρ : DensityState n) : Prop :=
  (B * ρ.mat).trace.re = 1

/-- Widened agreement relation exposing `B` expectation alongside all `localSubalgebra` expectations. -/
def WidenedSubalgebraAgree {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
    (ρ₁ ρ₂ : DensityState (SectorIdx I J)) : Prop :=
  LocalSubalgebraAgree I J ρ₁ ρ₂ ∧ (B * ρ₁.mat).trace = (B * ρ₂.mat).trace

/-- **L3 Commutant-Drain Viability Split (`l3_commutant_drain_viability_split`):**
Whenever a Type I sector has multiplicity `j₀ ≠ j₁`, there exist density states `ρ_safe` and
`ρ_drained` sharing all `localSubalgebra` expectations while splitting `quantumExpectGuard B`,
and **Tier 0a `Becoming.agree_refutes_factorizing_cert`** directly proves no certificate respecting
`LocalSubalgebraAgree` can be both sound and complete on `quantumExpectGuard B`. -/
theorem l3_commutant_drain_viability_split {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA : Type) [Fintype κA] [DecidableEq κA]
    (scale : ℕ) {HA : Matrix (SectorIdx I J) (SectorIdx I J) ℂ}
    (hHA : HA ∈ QuantumOperatorLayer.localSubalgebra I J)
    (warnA : ℕ) (threshA : ℝ) (α₀ : Λ) {j₀ j₁ : J α₀} (hne : j₀ ≠ j₁) :
    ∃ (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
      (ρSafe ρDrained : DensityState (SectorIdx I J)),
      LocalSubalgebraAgree I J ρSafe ρDrained ∧
      quantumExpectGuard B ρSafe ∧
      ¬ quantumExpectGuard B ρDrained ∧
      ∀ (cert : DensityState (SectorIdx I J) → Prop),
        Becoming.Respects (LocalSubalgebraAgree I J) cert →
        ((∀ ρ, cert ρ → quantumExpectGuard B ρ) → ¬ cert ρSafe) ∧
        ((∀ ρ, quantumExpectGuard B ρ → cert ρ) → cert ρDrained) ∧
        ¬ ((∀ ρ, quantumExpectGuard B ρ → cert ρ) ∧
           (∀ ρ, cert ρ → quantumExpectGuard B ρ)) := by
  obtain ⟨B, ρ, Ψ, _, _, _, hLoc, _, _, _, hOne, hZero⟩ :=
    QuantumOperatorLayer.commutant_drain_blind_to_local I J κA scale hHA warnA threshA α₀ hne
  have hAgreePair : LocalSubalgebraAgree I J ρ (Ψ.val.applyDensity ρ) := fun A hA =>
    (hLoc A hA).symm
  have hBadGuard : ¬ quantumExpectGuard B (Ψ.val.applyDensity ρ) := fun hBad => by
    have hBadRe : (B * Ψ.val.apply ρ.mat).trace.re = 1 := hBad
    linarith [hBadRe, hZero]
  refine ⟨B, ρ, Ψ.val.applyDensity ρ, hAgreePair, hOne, hBadGuard, fun cert hResp =>
    Becoming.agree_refutes_factorizing_cert hAgreePair hOne hBadGuard cert hResp⟩

/-- **L3 Boundary Widening Healing (`l3_commutant_widening_heals`):**
Adding `B` into `WidenedSubalgebraAgree` refines `LocalSubalgebraAgree`, respects `quantumExpectGuard B`,
exposes the commutant drain via `Becoming.widening_heals_pair_breaks_agree`, and admits a
pointwise-exact widened certificate via `Becoming.widening_heals_iff`. -/
theorem l3_commutant_widening_heals {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ) :
    (∀ ρ₁ ρ₂, WidenedSubalgebraAgree I J B ρ₁ ρ₂ → LocalSubalgebraAgree I J ρ₁ ρ₂) ∧
    ((∃ cert : DensityState (SectorIdx I J) → Prop,
        Becoming.Respects (WidenedSubalgebraAgree I J B) cert ∧
        ∀ ρ, cert ρ ↔ quantumExpectGuard B ρ) ↔
      Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B)) ∧
    Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B) ∧
    (∀ ρSafe ρDrained,
      quantumExpectGuard B ρSafe →
      ¬ quantumExpectGuard B ρDrained →
      ¬ WidenedSubalgebraAgree I J B ρSafe ρDrained) := by
  have hRef : ∀ ρ₁ ρ₂, WidenedSubalgebraAgree I J B ρ₁ ρ₂ → LocalSubalgebraAgree I J ρ₁ ρ₂ :=
    fun _ _ h => h.1
  have hResp : Becoming.Respects (WidenedSubalgebraAgree I J B) (quantumExpectGuard B) := by
    intro ρ₁ ρ₂ hAgree hOne
    unfold quantumExpectGuard at hOne ⊢
    rw [← hAgree.2]
    exact hOne
  exact ⟨hRef, Becoming.widening_heals_iff hRef, hResp, fun _ _ hYes hNo =>
    Becoming.widening_heals_pair_breaks_agree hYes hNo hResp⟩

/-! ## Section 4: Standalone Metaethical Firewall (`not_entails`) -/

/-- **Standalone Metaethical Firewall (`metaethical_firewall_universal`):**
Any inhabited descriptive/viability law `w.Law w.d` fails to entail `Becoming.Unrestricted sig`
universally across evaluations (`MasterSpine.masterSpine_cannot_entail_unrestricted`), together with
the witness's explicit adverse evaluation falsifying `Becoming.Unrestricted`. -/
theorem metaethical_firewall_universal {Pos F D : Type}
    (w : MetaethicalFirewallWitness Pos F D) :
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  ⟨Becoming.MasterSpine.masterSpine_cannot_entail_unrestricted w.Law w.p w.f w.holds,
   w.notUnrestricted⟩

end UniversalKernel
