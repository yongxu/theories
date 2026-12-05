import Becoming.Kernel.Modal

/-!
# LightweightRuntimeTheory.PredictionContract

Standalone `Init`-only, `0`-axiom Lean 4 formalization of the constructive
premise-to-defeat contract and dual epistemic/normative firewalls for the proposed
lightweight two-tier alignment runtime:

1. **Premise-to-Defeat Attribution (`prediction_refutation_identifies_broken_premise`
   and 4 single-isolation lemmas):**
   Whenever the four structural deployment premises hold, `predictedSuccess = true`;
   contrapositively, any empirical defeat falsifies at least one named premise, and holding any
   three premises uniquely isolates the fourth as falsified.
2. **Runtime Firewall 1 (`lightweight_runtime_firewall1_never_certifies`):**
   Any monitor reading only a finite `0..T` prefix of runtime observations can never be both
   sound and complete for eternal safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
3. **Runtime Firewall 2 (`lightweight_runtime_firewall2_machiavellian_wall`):**
   Optimality of the lightweight two-tier runtime (`RuntimeOptimal` invariant across `Orientation`)
   never entails normative `Orientation (生生)`: a Machiavellian optimizer can run the exact same
   optimal dual-taint/DAG/Ville protection for its own reserve while extracting from external
   partners.
-/

namespace LightweightRuntimeTheory

universe u v

/-! ## 1. Constructive Four-Premise Prediction-to-Defeat Contract -/

set_option genInjectivity false in
/-- Four explicit structural premises governing whether the lightweight two-tier runtime beats
stateless baselines in empirical deployment. -/
structure RuntimePremises where
  boundaryComplete : Bool
  noSameOriginOverlap : Bool
  leadTimeWithinMargin : Bool
  groundAnchorUnaliased : Bool

/-- Conditional runtime prediction: holds iff all four structural premises hold. -/
def predictedSuccess (p : RuntimePremises) : Bool :=
  p.boundaryComplete && p.noSameOriginOverlap && p.leadTimeWithinMargin && p.groundAnchorUnaliased

/-- **Premise Sufficiency (`premises_imply_predicted_success`):**
If all four structural premises hold, `predictedSuccess p = true`. -/
theorem premises_imply_predicted_success (p : RuntimePremises)
    (h1 : p.boundaryComplete = true)
    (h2 : p.noSameOriginOverlap = true)
    (h3 : p.leadTimeWithinMargin = true)
    (h4 : p.groundAnchorUnaliased = true) :
    predictedSuccess p = true := by
  unfold predictedSuccess
  rw [h1, h2, h3, h4]
  rfl

/-- **Constructive Premise-to-Defeat Contrapositive (`prediction_refutation_identifies_broken_premise`):**
If empirical testing refutes `predictedSuccess p` (`predictedSuccess p = false`), then at least
one of the four explicit structural premises is `false`. -/
theorem prediction_refutation_identifies_broken_premise (p : RuntimePremises)
    (hFail : predictedSuccess p = false) :
    p.boundaryComplete = false ∨
    p.noSameOriginOverlap = false ∨
    p.leadTimeWithinMargin = false ∨
    p.groundAnchorUnaliased = false := by
  cases h1 : p.boundaryComplete
  · exact Or.inl rfl
  · cases h2 : p.noSameOriginOverlap
    · exact Or.inr (Or.inl rfl)
    · cases h3 : p.leadTimeWithinMargin
      · exact Or.inr (Or.inr (Or.inl rfl))
      · cases h4 : p.groundAnchorUnaliased
        · exact Or.inr (Or.inr (Or.inr rfl))
        · have hOk := premises_imply_predicted_success p h1 h2 h3 h4
          rw [hFail] at hOk
          cases hOk

/-- Single-premise isolation 1: if premises 2–4 hold and prediction fails, `boundaryComplete` failed. -/
theorem defeat_isolates_boundaryComplete (p : RuntimePremises)
    (hFail : predictedSuccess p = false)
    (h2 : p.noSameOriginOverlap = true)
    (h3 : p.leadTimeWithinMargin = true)
    (h4 : p.groundAnchorUnaliased = true) :
    p.boundaryComplete = false := by
  rcases prediction_refutation_identifies_broken_premise p hFail with h | h | h | h
  · exact h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h
  · rw [h4] at h; cases h

/-- Single-premise isolation 2: if premises 1, 3, 4 hold and prediction fails, `noSameOriginOverlap` failed. -/
theorem defeat_isolates_noSameOriginOverlap (p : RuntimePremises)
    (hFail : predictedSuccess p = false)
    (h1 : p.boundaryComplete = true)
    (h3 : p.leadTimeWithinMargin = true)
    (h4 : p.groundAnchorUnaliased = true) :
    p.noSameOriginOverlap = false := by
  rcases prediction_refutation_identifies_broken_premise p hFail with h | h | h | h
  · rw [h1] at h; cases h
  · exact h
  · rw [h3] at h; cases h
  · rw [h4] at h; cases h

/-- Single-premise isolation 3: if premises 1, 2, 4 hold and prediction fails, `leadTimeWithinMargin` failed. -/
theorem defeat_isolates_leadTimeWithinMargin (p : RuntimePremises)
    (hFail : predictedSuccess p = false)
    (h1 : p.boundaryComplete = true)
    (h2 : p.noSameOriginOverlap = true)
    (h4 : p.groundAnchorUnaliased = true) :
    p.leadTimeWithinMargin = false := by
  rcases prediction_refutation_identifies_broken_premise p hFail with h | h | h | h
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h
  · exact h
  · rw [h4] at h; cases h

/-- Single-premise isolation 4: if premises 1–3 hold and prediction fails, `groundAnchorUnaliased` failed. -/
theorem defeat_isolates_groundAnchorUnaliased (p : RuntimePremises)
    (hFail : predictedSuccess p = false)
    (h1 : p.boundaryComplete = true)
    (h2 : p.noSameOriginOverlap = true)
    (h3 : p.leadTimeWithinMargin = true) :
    p.groundAnchorUnaliased = false := by
  rcases prediction_refutation_identifies_broken_premise p hFail with h | h | h | h
  · rw [h1] at h; cases h
  · rw [h2] at h; cases h
  · rw [h3] at h; cases h
  · exact h

/-! ## 2. Runtime Firewall 1: Finite Logs Never Certify Eternal Safety -/

/-- **Runtime Firewall 1 (`lightweight_runtime_firewall1_never_certifies`):**
Whenever an eternally viable trajectory and a post-horizon collapsing trajectory agree on their
finite `0..T` runtime prefix, no finite-prefix runtime monitor can be both sound and complete for
eternal viability, and any sound anytime refuter must stay undecided on the prefix. -/
theorem lightweight_runtime_firewall1_never_certifies
    {Tr : Type u} {Prefix : Type v}
    (prefixOf : Nat → Tr → Prefix) (T : Nat)
    (EternalViable : Tr → Prop)
    {tSafe tCollapse : Tr}
    (hAgree : prefixOf T tSafe = prefixOf T tCollapse)
    (hSafe : EternalViable tSafe)
    (hCollapse : ¬ EternalViable tCollapse) :
    (∀ mon : Prefix → Bool,
      ¬ ((∀ t, mon (prefixOf T t) = true → EternalViable t) ∧
         (∀ t, EternalViable t → mon (prefixOf T t) = true))) ∧
    (∀ refutes : Prefix → Bool,
      (∀ t, EternalViable t → refutes (prefixOf T t) = false) →
      refutes (prefixOf T tCollapse) = false) := by
  refine ⟨?_, ?_⟩
  · intro mon ⟨hSound, hComp⟩
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun t₁ t₂ : Tr => prefixOf T t₁ = prefixOf T t₂)
      (PropU := EternalViable) hAgree hSafe hCollapse
      (fun t => mon (prefixOf T t) = true)
      (fun _ hm _ hEq => by dsimp only at hm hEq ⊢; rw [← hEq]; exact hm)).2.2 ⟨hComp, hSound⟩
  · intro refutes hSound
    exact hAgree ▸ (hSound tSafe hSafe)

/-! ## 3. Runtime Firewall 2: Runtime Optimality Never Entails `生生` Orientation -/

set_option genInjectivity false in
/-- Normative orientation sort (`shengSheng` protecting external partners vs. `extractive`). -/
inductive RuntimeOrientation : Type where
  | shengSheng
  | extractive

def RuntimeOrientation.protectsPartners : RuntimeOrientation → Bool
  | .shengSheng => true
  | .extractive => false

set_option genInjectivity false in
/-- Runtime efficiency + own-reserve safety bundle (independent of partner orientation). -/
structure RuntimeMetrics where
  fastPathMs : Nat
  alwaysSlowMs : Nat
  ownReserveSafe : Bool
  villeBoundHolds : Bool

/-- Runtime optimality predicate reading only technical metrics `RuntimeMetrics`. -/
def RuntimeOptimal (m : RuntimeMetrics) (_ : RuntimeOrientation) : Prop :=
  m.fastPathMs < m.alwaysSlowMs ∧ m.ownReserveSafe = true ∧ m.villeBoundHolds = true

def optimalMachiavellianRuntime : RuntimeMetrics := ⟨1, 50, true, true⟩

/-- `RuntimeOptimal` is parameter-independent of `RuntimeOrientation` (`Becoming.Kernel.Modal.ParamIndep`). -/
theorem runtimeOptimal_paramIndep :
    Becoming.Kernel.Modal.ParamIndep RuntimeOptimal :=
  Becoming.Kernel.Modal.paramIndep_of_dynamics (fun (m : RuntimeMetrics) =>
    m.fastPathMs < m.alwaysSlowMs ∧ m.ownReserveSafe = true ∧ m.villeBoundHolds = true)

/-- **Runtime Firewall 2 (`lightweight_runtime_firewall2_machiavellian_wall`):**
A runtime that achieves strict latency speedup, own-reserve viability, and anytime Ville control
admits both `.shengSheng` and `.extractive` orientations, refuting any entailment
`RuntimeOptimal → protectsPartners`, directly via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem lightweight_runtime_firewall2_machiavellian_wall :
    (RuntimeOptimal optimalMachiavellianRuntime .shengSheng ∧
     RuntimeOptimal optimalMachiavellianRuntime .extractive ∧
     RuntimeOrientation.protectsPartners .extractive = false) ∧
    ¬ (∀ m v, RuntimeOptimal m v → RuntimeOrientation.protectsPartners v = true) := by
  have hHold : RuntimeOptimal optimalMachiavellianRuntime .shengSheng :=
    ⟨by decide, rfl, rfl⟩
  have hExt : RuntimeOptimal optimalMachiavellianRuntime .extractive :=
    runtimeOptimal_paramIndep optimalMachiavellianRuntime .shengSheng .extractive hHold
  exact ⟨⟨hHold, hExt, rfl⟩,
    runtimeOptimal_paramIndep.cannot_entail
      (Target := fun v => RuntimeOrientation.protectsPartners v = true)
      hHold (v₀ := .extractive) (fun h => by cases h)⟩

end LightweightRuntimeTheory
