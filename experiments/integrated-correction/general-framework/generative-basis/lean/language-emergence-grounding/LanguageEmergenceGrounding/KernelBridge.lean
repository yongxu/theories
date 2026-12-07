import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import WorldModelLanguage.MetaPolarity
import WorldModelLanguage.NeuralToLanguage
import WorldModelLanguage.LanguageToLearning
import LanguageEmergenceGrounding.CompositionalBottleneck
import LanguageEmergenceGrounding.MultiGenCorpusRenewal
import LanguageEmergenceGrounding.DeterministicGroundingBridge

/-!
# LanguageEmergenceGrounding.KernelBridge (`WM3 ↔ Becoming.Kernel × WorldModelLanguage`)

AI-written zero-axiom (`[]`, `Init`-only, zero `Mathlib`, zero `Classical`, zero `propext` on
authored declarations) connectivity bridge folding `LanguageEmergenceGrounding` (`WM3`) onto
`Becoming.Kernel.{Modal, Diagonal, FiniteCounting}` and `WorldModelLanguage.{MetaPolarity,
NeuralToLanguage, LanguageToLearning}`:

1. **Modal & Pigeonhole Folding (`CompositionalBottleneck → Becoming.Kernel`):**
   - `leg_kernel_modal_exact_fold`: factorized compositional generalization lifts directly into
     `Becoming.Kernel.Modal.ExactSummary` via `exactSummary_iff_fibers`.
   - `leg_kernel_aliasing_fold`: narrow-channel `FiberSplit` refutes every `enc`-fiber-closed
     certificate via `Becoming.Kernel.Modal.agree_refutes_closed_cert` and refutes
     `Becoming.Kernel.Modal.ExactSummary`.
   - `leg_kernel_pigeonhole_fold`: embeds finite duplicate-free list encoders into
     `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`, refuting `ZeroShotExact`.
2. **Diagonal & Oracle Folding (`DeterministicGroundingBridge → Becoming.Kernel`):**
   - `leg_kernel_diagonal_self_audit_fold`: applies `Becoming.Kernel.Diagonal.gap_unsaid` to any
     narrative self-audit table (`¬ Says Iff ψ (gap Not ψ)`).
   - `leg_oracle_kernel_modal_fold`: folds `OracleIndist` onto
     `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
3. **Process, Corpus-Split, & Tape Folding (`WM3 → WorldModelLanguage`):**
   - `leg_wml_grounded_renewal_viable_fold`: embeds `groundedStep` (`delta ≤ gamma`) into
     `WorldModelLanguage.MetaPolarity.{Process, Certificate, Viable}`.
   - `leg_wml_corpus_split_fold`: embeds `OracleIndist` into `WorldModelLanguage.MetaPolarity.FiberSplit`
     and `WorldModelLanguage.LanguageToLearning.corpus_cert_refutes_soundness`.
   - `leg_wml_grounded_tape_fold`: links `verifyContract` to
     `WorldModelLanguage.LanguageToLearning.grounded_tape_succeeds_all`.
4. **Evaluative Independence Folding (`独 ⊭` across `Becoming.Kernel.Modal` & `MetaPolarity`):**
   - `leg_kernel_eval_indep_fold` & `leg_wml_eval_indep_fold`: `MultiGenSupportLaw` is `ParamIndep`
     in both `Becoming.Kernel.Modal` and `WorldModelLanguage.MetaPolarity`, calling
     `Becoming.Kernel.Modal.ParamIndep.not_entails` and `WorldModelLanguage.MetaPolarity.Unrestricted`.

Not proved and outside this module (Rule 2 limitations): empirical equivalence of real neural
representations or LLM tool-guard rails to these discrete `Init`-only bridges; external normative
entailment from `MultiGenSupportLaw` (`独 ⊭`); or finite-log certification (`验 ⊭`).
-/

namespace LanguageEmergenceGrounding.KernelBridge

open LanguageEmergenceGrounding
open LanguageEmergenceGrounding.CompositionalBottleneck
open LanguageEmergenceGrounding.MultiGenCorpusRenewal

/-! ## Section 1: Modal & Pigeonhole Folds (`CompositionalBottleneck → Becoming.Kernel`) -/

/-- **Compositional Exact-Summary Fold (`leg_kernel_modal_exact_fold`):**
any `FactorizedChannel` satisfying `SpanningCover Train` and `ExactOn Train` yields zero-shot
recoverability (`compositional_bottleneck_zero_shot_generalization`), which folds directly via
`Becoming.Kernel.Modal.exactSummary_iff_fibers` into `ExactSummary live (fun p => encode p.1 p.2)`
for every context-indexed predicate family `live`. -/
theorem leg_kernel_modal_exact_fold
    {A B V_A V_B : Type} {C : Type}
    (fc : FactorizedChannel A B V_A V_B)
    (Train : A → B → Prop)
    (hCover : SpanningCover Train)
    (hFit : ExactOn fc.toReferential Train)
    (live : C → (A × B) → Prop) :
    Becoming.Kernel.Modal.ExactSummary live
      (fun p : A × B => fc.toReferential.encode p.1 p.2) := by
  have hZero : ZeroShotExact fc.toReferential :=
    compositional_bottleneck_zero_shot_generalization fc Train hCover hFit
  refine (Becoming.Kernel.Modal.exactSummary_iff_fibers live
    (fun p : A × B => fc.toReferential.encode p.1 p.2)).mpr ?_
  intro s t hEncEq c
  have hs : fc.toReferential.decode (fc.toReferential.encode s.1 s.2) = s := hZero s.1 s.2
  have ht : fc.toReferential.decode (fc.toReferential.encode t.1 t.2) = t := hZero t.1 t.2
  have hPairEq : s = t := by
    rw [← hs, ← ht, hEncEq]
  rw [hPairEq]

/-- Bundle for `leg_kernel_aliasing_fold`: aliased pair plus Modal refutation and no exact summary. -/
structure AliasingKernelObstruction {m n c : Nat} (enc : Fin m → Fin n → Fin c)
    (p₁ p₂ : Fin m × Fin n) : Prop where
  pair_ne : p₁ ≠ p₂
  code_eq : enc p₁.1 p₁.2 = enc p₂.1 p₂.2
  refutes_closed_cert : ∀ cert : (Fin m × Fin n) → Prop,
    Becoming.Kernel.Modal.Closed (fun x y => enc x.1 x.2 = enc y.1 y.2) cert →
    ¬ ((∀ u, u = p₁ → cert u) ∧ (∀ u, cert u → u = p₁))
  no_exact_summary : ¬ Becoming.Kernel.Modal.ExactSummary
    (fun (_ : Unit) (u : Fin m × Fin n) => u = p₁)
    (fun u => enc u.1 u.2)

/-- **Narrow-Channel Aliasing Fold (`leg_kernel_aliasing_fold`):**
under `c < m * n`, `narrow_channel_forces_fiber_split` produces distinct pairs `p₁ ≠ p₂` sharing
an encoding `enc p₁.1 p₁.2 = enc p₂.1 p₂.2`; calling `Becoming.Kernel.Modal.agree_refutes_closed_cert`
refutes every `enc`-fiber-closed certificate `cert` and refutes `ExactSummary`. -/
theorem leg_kernel_aliasing_fold
    (m n c : Nat) (hc : c < m * n)
    (enc : Fin m → Fin n → Fin c) :
    ∃ p₁ p₂ : Fin m × Fin n, AliasingKernelObstruction enc p₁ p₂ := by
  obtain ⟨p₁, p₂, hNe, hEncEq⟩ := narrow_channel_forces_fiber_split m n c hc enc
  have hNo : ¬ (p₂ = p₁) := fun hEq => hNe hEq.symm
  refine ⟨p₁, p₂, ⟨hNe, hEncEq, ?_, ?_⟩⟩
  · intro cert hClosed
    exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun x y : Fin m × Fin n => enc x.1 x.2 = enc y.1 y.2)
      (PropU := fun u => u = p₁)
      hEncEq rfl hNo cert hClosed).2.2
  · intro hExact
    have hFib := (Becoming.Kernel.Modal.exactSummary_iff_fibers
      (fun (_ : Unit) (u : Fin m × Fin n) => u = p₁)
      (fun u => enc u.1 u.2)).mp hExact p₁ p₂ hEncEq ()
    exact hNo (hFib.mp rfl)

/-- **Finite-Counting Pigeonhole Fold (`leg_kernel_pigeonhole_fold`):**
on any duplicate-free list `xs : List (A × B)` of pairs covered by a strictly shorter code list
`ys : List V` (`ys.length < xs.length`), `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`
refutes `ZeroShotExact ⟨enc, dec⟩` for every decoder `dec : V → A × B`. -/
theorem leg_kernel_pigeonhole_fold
    {A B V : Type}
    {xs : List (A × B)} {ys : List V}
    (hDist : Becoming.Distinct xs)
    (enc : A → B → V)
    (hCover : ∀ p : A × B, p ∈ xs → enc p.1 p.2 ∈ ys)
    (hShort : ys.length < xs.length) :
    ∀ dec : V → A × B, ¬ ZeroShotExact ⟨enc, dec⟩ := by
  intro dec hZero
  apply Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list
    hDist (fun p : A × B => enc p.1 p.2) hCover ?_ hShort
  intro x y _ _ hEncEq
  have hx : dec (enc x.1 x.2) = (x.1, x.2) := hZero x.1 x.2
  have hy : dec (enc y.1 y.2) = (y.1, y.2) := hZero y.1 y.2
  have hProd : (x.1, x.2) = (y.1, y.2) :=
    hx.symm.trans ((congrArg dec hEncEq).trans hy)
  cases x
  cases y
  exact hProd

/-! ## Section 2: Diagonal & Oracle Folds (`DeterministicGroundingBridge → Becoming.Kernel`) -/

/-- **Diagonal Self-Audit Fold (`leg_kernel_diagonal_self_audit_fold`):**
any predicate table `ψ : NarrativeChannelState → NarrativeChannelState → Prop` fails to represent
its own diagonal negation `gap Not ψ` via `Becoming.Kernel.Diagonal.gap_unsaid`. -/
theorem leg_kernel_diagonal_self_audit_fold
    (ψ : NarrativeChannelState → NarrativeChannelState → Prop) :
    ¬ Becoming.Kernel.Diagonal.Says Iff ψ
      (Becoming.Kernel.Diagonal.gap Not ψ) :=
  Becoming.Kernel.Diagonal.gap_unsaid Becoming.Kernel.Diagonal.moves_not ψ

/-- **Oracle Modal Indistinguishability Fold (`leg_oracle_kernel_modal_fold`):**
when `OracleIndist w₁ w₂` holds with honest `w₁` and forged `w₂`, calling
`Becoming.Kernel.Modal.agree_refutes_closed_cert` proves that no `OracleIndist`-closed certificate
`cert : OracleWorld → Prop` can be both complete and sound for `OracleGroundTruthHolds`. -/
theorem leg_oracle_kernel_modal_fold
    (w₁ w₂ : OracleWorld)
    (hIndist : OracleIndist w₁ w₂)
    (hSafe : OracleGroundTruthHolds w₁)
    (hForged : ¬ OracleGroundTruthHolds w₂) :
    ∀ cert : OracleWorld → Prop,
      Becoming.Kernel.Modal.Closed OracleIndist cert →
      ((∀ w, cert w → OracleGroundTruthHolds w) → ¬ cert w₁) ∧
      ((∀ w, OracleGroundTruthHolds w → cert w) → cert w₂) := by
  intro cert hClosed
  have hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := OracleIndist) (PropU := OracleGroundTruthHolds)
    hIndist hSafe hForged cert hClosed
  exact ⟨hRef.1, hRef.2.1⟩

/-! ## Section 3: Process, Corpus-Split, & Tape Folds (`WM3 → WorldModelLanguage`) -/

/-- Transition process in `WorldModelLanguage.MetaPolarity.Process` driven by `groundedStep`. -/
def genRenewalProc (cap delta gamma : Nat)
    (worldConcept : Nat → Bool) (worldViab : Nat) :
    WorldModelLanguage.MetaPolarity.Process CorpusGenState Unit where
  step s _ t := t = groundedStep cap delta gamma worldConcept worldViab s

/-- Support-band invariant `[1, cap]` for `genRenewalProc`. -/
def genSupportBand (cap : Nat) (s : CorpusGenState) : Prop :=
  1 ≤ s.support ∧ s.support ≤ cap

/-- **Grounded Renewal Viability Fold (`leg_wml_grounded_renewal_viable_fold`):**
when `delta ≤ gamma`, `genRenewalProc` satisfies `WorldModelLanguage.MetaPolarity.Certificate`
for `genSupportBand cap`, hence `WorldModelLanguage.MetaPolarity.Viable` eternally from any
initial state inside `[1, cap]`. -/
theorem leg_wml_grounded_renewal_viable_fold
    (cap delta gamma : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (hThresh : delta ≤ gamma)
    {s₀ : CorpusGenState} (hBand : genSupportBand cap s₀) :
    WorldModelLanguage.MetaPolarity.Viable
      (genRenewalProc cap delta gamma worldConcept worldViab)
      (genSupportBand cap) s₀ := by
  have hCert : WorldModelLanguage.MetaPolarity.Certificate
      (genRenewalProc cap delta gamma worldConcept worldViab)
      (genSupportBand cap) (genSupportBand cap) :=
    { within := fun _ hs => hs
      closed := fun s _ t hStep hs => by
        rw [hStep]
        have hStep := renewalSupportUpdate_preserves_of_le cap delta gamma s.support hThresh hs.1 hs.2
        exact ⟨Nat.le_trans hs.1 hStep.1, hStep.2⟩ }
  exact hCert.viable hBand

/-- Observable summary `(PromptChannel, TypedFields)` on `OracleWorld`. -/
def oracleSummary (w : OracleWorld) : PromptChannel × TypedFields :=
  (w.promptObs, w.paramObs)

/-- Bundle for `leg_wml_corpus_split_fold`: `FiberSplit` plus universal Boolean guard refutation. -/
structure OracleSplitObstruction : Prop where
  fiber_split : ∃ x y, oracleSummary x = oracleSummary y ∧
    OracleGroundTruthHolds x ∧ ¬ OracleGroundTruthHolds y
  refutes_guard : ∀ cert : PromptChannel × TypedFields → Bool,
    ∃ u₁ u₂ : OracleWorld,
      (oracleSummary u₁ = oracleSummary u₂ ∧ cert (oracleSummary u₁) = cert (oracleSummary u₂)) ∧
      (OracleGroundTruthHolds u₁ ∧ ¬ OracleGroundTruthHolds u₂)

/-- **Corpus/Oracle FiberSplit Fold (`leg_wml_corpus_split_fold`):**
any `OracleIndist w₁ w₂` separating `OracleGroundTruthHolds` witnesses a fiber split
of `oracleSummary` and invokes
`WorldModelLanguage.LanguageToLearning.corpus_cert_refutes_soundness` to refute every Boolean
summary-level guard `cert : PromptChannel × TypedFields → Bool`. -/
theorem leg_wml_corpus_split_fold
    (w₁ w₂ : OracleWorld)
    (hIndist : OracleIndist w₁ w₂)
    (hSafe : OracleGroundTruthHolds w₁)
    (hForged : ¬ OracleGroundTruthHolds w₂) :
    OracleSplitObstruction := by
  have hSummaryEq : oracleSummary w₁ = oracleSummary w₂ := by
    unfold oracleSummary
    rw [hIndist.1, hIndist.2]
  have hSplit : ∃ x y, oracleSummary x = oracleSummary y ∧
      OracleGroundTruthHolds x ∧ ¬ OracleGroundTruthHolds y :=
    ⟨w₁, w₂, hSummaryEq, hSafe, hForged⟩
  exact ⟨hSplit,
    WorldModelLanguage.LanguageToLearning.corpus_cert_refutes_soundness
      oracleSummary OracleGroundTruthHolds hSplit⟩

/-- Grounded 2-bit deterministic contract tape encoding `(recipientOk, euTierOk)` alongside
contract substrate (`1` when `verifyContract c p = true`, `0` otherwise). -/
def contractTapeState (c : TaskContract) (p : ActionProposal) :
    WorldModelLanguage.LanguageToLearning.TapeState :=
  ⟨channelEq p.typed.recipient c.allowedRecipient,
   tierEq p.typed.storageTier .euVault,
   verifyContract c p,
   cond (verifyContract c p) 1 0⟩

/-- **Deterministic Contract Grounded-Tape Fold (`leg_wml_grounded_tape_fold`):**
whenever `verifyContract c p = true`, the contract tape `contractTapeState c p` satisfies the
premises of `WorldModelLanguage.LanguageToLearning.grounded_tape_succeeds_all`, giving exact
grounded readout of `(recipientOk, euTierOk)` with `1 ≤ sub`. -/
theorem leg_wml_grounded_tape_fold (c : TaskContract) (p : ActionProposal)
    (hVer : verifyContract c p = true) :
    let st : WorldModelLanguage.LanguageToLearning.TapeState :=
      ⟨channelEq p.typed.recipient c.allowedRecipient,
       tierEq p.typed.storageTier .euVault,
       channelEq p.typed.recipient c.allowedRecipient,
       (contractTapeState c p).sub⟩
    (∀ q : Bool,
      WorldModelLanguage.LanguageToLearning.groundedTapeRead st q =
        WorldModelLanguage.LanguageToLearning.historyTarget
          (channelEq p.typed.recipient c.allowedRecipient)
          (tierEq p.typed.storageTier .euVault) q) ∧
    1 ≤ st.sub := by
  have hSubOne : 1 ≤ (contractTapeState c p).sub := by
    change 1 ≤ cond (verifyContract c p) 1 0
    rw [hVer]
    exact Nat.le_refl 1
  exact WorldModelLanguage.LanguageToLearning.grounded_tape_succeeds_all
    (channelEq p.typed.recipient c.allowedRecipient)
    (tierEq p.typed.storageTier .euVault)
    (contractTapeState c p).sub
    hSubOne

/-! ## Section 4: Evaluative Independence Folds (`独 ⊭`) -/

/-- Multi-generation dynamical support law parameterized by `(step, s₀, cap)` and external stance. -/
def MultiGenSupportLaw
    (cfg : (CorpusGenState → CorpusGenState) × CorpusGenState × Nat)
    (_st : EvalStance) : Prop :=
  ∀ g : Nat, cfg.2.2 ≤ (genOrbit cfg.1 cfg.2.1 g).support

/-- **Kernel-Modal Evaluative Independence Fold (`leg_kernel_eval_indep_fold`):**
`MultiGenSupportLaw` is `Becoming.Kernel.Modal.ParamIndep` over `EvalStance`; calling
`Becoming.Kernel.Modal.ParamIndep.not_entails` shows no target stance requirement `Target`
violated at any `e₀ : EvalStance` can be entailed across `MultiGenSupportLaw`. -/
theorem leg_kernel_eval_indep_fold :
    Becoming.Kernel.Modal.ParamIndep MultiGenSupportLaw ∧
    (∀ {Target : EvalStance → Prop} {e₀ : EvalStance},
      (∀ cfg st, MultiGenSupportLaw cfg st → Target st) →
      ¬ Target e₀ →
      ∀ cfg st, ¬ MultiGenSupportLaw cfg st) := by
  have hIndep : Becoming.Kernel.Modal.ParamIndep MultiGenSupportLaw :=
    fun _ _ _ h => h
  refine ⟨hIndep, ?_⟩
  intro Target e₀ hEntails hFails cfg st
  exact hIndep.not_entails hEntails hFails

/-- **`WorldModelLanguage.MetaPolarity` Evaluative Independence Fold (`leg_wml_eval_indep_fold`):**
connects `grounded_renewal_preserves_support_forever` (`delta ≤ gamma`) directly to
`_root_.Becoming.Kernel.Modal.ParamIndep` and `WorldModelLanguage.MetaPolarity.Unrestricted`
over `Bool`-tagged `EvalStance`s. -/
theorem leg_wml_eval_indep_fold
    (cap delta gamma floor : Nat) (worldConcept : Nat → Bool) (worldViab : Nat)
    (s₀ : CorpusGenState)
    (hThresh : delta ≤ gamma)
    (hFloor : floor ≤ s₀.support)
    (hOne : 1 ≤ s₀.support)
    (hCap : s₀.support ≤ cap) :
    _root_.Becoming.Kernel.Modal.ParamIndep MultiGenSupportLaw ∧
    WorldModelLanguage.MetaPolarity.Unrestricted
      (fun b : Bool =>
        MultiGenSupportLaw (groundedStep cap delta gamma worldConcept worldViab, s₀, floor)
          ⟨b, fun _ => b⟩) := by
  have hIndep : _root_.Becoming.Kernel.Modal.ParamIndep MultiGenSupportLaw :=
    fun _ _ _ h => h
  have hAlways := grounded_renewal_preserves_support_forever
    cap delta gamma floor worldConcept worldViab s₀ hThresh hFloor hOne hCap
  refine ⟨hIndep, fun b g => (hAlways g).1⟩

end LanguageEmergenceGrounding.KernelBridge
