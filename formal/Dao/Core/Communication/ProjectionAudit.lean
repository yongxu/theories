/-!
# Dual-Projection Loss, Discourse Seams & Attribution

**Main theorem.** `modelFiberSplitRefutesEveryVerbalRefinement`: when the modeling map merges two real worlds with opposite outcomes, no refinement of the verbal map inside the model can yield a sound and complete verbal certificate for reality.

Formalization of the forward dual-projection
structure (`World —πModel→ Full —πLang→ Verbal`) introduced in `T1-20` (`PRC3`).

Scope and honest boundaries:
- Gives small facts about predicates on a given `Full` and a map to `Verbal`: a wording that merges
  two states with different answers; a state after one step that misses the premise of the next, so
  the steps are not aligned; a turn (`转折`) whose two sides share one wording. No text is analysed.
- Separates two distinct failure sources via `twoProjectionAttributionDichotomy`:
  a failed formal premise (including one hidden in `Ker(πLang)`) versus a `Ker(πModel)`
  empirical defeat where every formal premise holds yet reality fails.
- Proves `modelFiberSplitRefutesEveryVerbalRefinement`: when `πModel` itself merges two
  real worlds with opposite outcomes, *no* refinement of `πLang` inside `Full` can make a
  verbal rule both sound and complete for reality.
- Does **not** address unmodeled variables omitted by *both* `πModel` and `πLang`, nor does
  it certify free natural-language extraction.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Dao.Core.Communication.ProjectionAudit

universe u v w

/-! ## 1. Verbal Fiber Splits & Compression Loss (`πLang : Full → Verbal`) -/

/-- A predicate `P` on full formal states is invariant under verbal projection `πLang`
when any two states with the same verbal expression have the same truth value for `P`. -/
def VerbalInvariant {Full : Type u} {Verbal : Type v}
    (πLang : Full → Verbal) (P : Full → Prop) : Prop :=
  ∀ x₁ x₂ : Full, πLang x₁ = πLang x₂ → (P x₁ ↔ P x₂)

/-- Two full states share the exact same verbal expression yet disagree on `P`. -/
def VerbalFiberSplit {Full : Type u} {Verbal : Type v}
    (πLang : Full → Verbal) (P : Full → Prop) : Prop :=
  ∃ x₁ x₂ : Full, πLang x₁ = πLang x₂ ∧ P x₁ ∧ ¬ P x₂

/-- A single verbal fiber split rules out every verbal certificate `cert : Verbal → Prop`
that claims to be both sound and complete for `P`. -/
theorem verbalFiberSplitRefutesCert {Full : Type u} {Verbal : Type v}
    (πLang : Full → Verbal) (P : Full → Prop)
    (hSplit : VerbalFiberSplit πLang P)
    (cert : Verbal → Prop) :
    ¬ ((∀ x : Full, cert (πLang x) → P x) ∧ (∀ x : Full, P x → cert (πLang x))) := by
  intro ⟨hSound, hComplete⟩
  rcases hSplit with ⟨x₁, x₂, hEq, hYes, hNo⟩
  have hCert₁ : cert (πLang x₁) := hComplete x₁ hYes
  have hCert₂ : cert (πLang x₂) := hEq ▸ hCert₁
  exact hNo (hSound x₂ hCert₂)

/-- A sound-and-complete verbal certificate implies verbal invariance (forward direction;
invariance itself constructively suffices for an exact certificate, cf. `FiniteLog.exactCertIffFibers`,
whereas double-negation stability is needed only for the no-split → invariance converse,
cf. `FiniteLog.exactRange`). -/
theorem verbalCertImpliesInvariant {Full : Type u} {Verbal : Type v}
    (πLang : Full → Verbal) (P : Full → Prop)
    (cert : Verbal → Prop)
    (hSound : ∀ x : Full, cert (πLang x) → P x)
    (hComplete : ∀ x : Full, P x → cert (πLang x)) :
    VerbalInvariant πLang P := by
  intro x₁ x₂ hEq
  constructor
  · intro h₁
    exact hSound x₂ (hEq ▸ hComplete x₁ h₁)
  · intro h₂
    exact hSound x₁ (hEq.symm ▸ hComplete x₂ h₂)

/-! ## 2. Multi-Step Discourse Seams & Structural Turns (`转折`) -/

/-- One individually sound reasoning step over full formal specifications. -/
structure ReasoningStep (Full : Type u) where
  pre : Full → Prop
  post : Full → Prop
  sound : ∀ x : Full, pre x → post x

/-- Adjacent seam alignment: every state fulfilling `s₁.post` discharges `s₂.pre`,
including coordinates hidden by verbal compression. -/
def SeamAligned {Full : Type u} (s₁ s₂ : ReasoningStep Full) : Prop :=
  ∀ x : Full, s₁.post x → s₂.pre x

/-- Seam-aligned steps compose into a sound step. -/
def composeStep {Full : Type u} (s₁ s₂ : ReasoningStep Full)
    (hAligned : SeamAligned s₁ s₂) : ReasoningStep Full where
  pre := s₁.pre
  post := s₂.post
  sound x hPre := s₂.sound x (hAligned x (s₁.sound x hPre))

/-- A seam leak witnesses a full state meeting `s₁.post` while violating `s₂.pre`. -/
def SeamLeak {Full : Type u} (s₁ s₂ : ReasoningStep Full) : Prop :=
  ∃ x : Full, s₁.post x ∧ ¬ s₂.pre x

/-- Any seam leak directly refutes exact seam alignment between two sound steps. -/
theorem seamLeakRefutesAlignment {Full : Type u}
    (s₁ s₂ : ReasoningStep Full)
    (hLeak : SeamLeak s₁ s₂) :
    ¬ SeamAligned s₁ s₂ := by
  intro hAligned
  rcases hLeak with ⟨x, hPost, hNotPre⟩
  exact hNotPre (hAligned x hPost)

/-- A structural discourse turn (`转折`) separates opposite conclusions `Q` and `¬ Q`
on the same verbal trunk via an explicit regime gate `gate : Full → Prop`. -/
structure StructuralTurn {Full : Type u} {Verbal : Type v}
    (πLang : Full → Verbal) (Q : Full → Prop) where
  gate : Full → Prop
  branchPos : ∀ x : Full, gate x → Q x
  branchNeg : ∀ x : Full, ¬ gate x → ¬ Q x
  witnessPos : Full
  witnessNeg : Full
  sameVerbal : πLang witnessPos = πLang witnessNeg
  posHolds : gate witnessPos
  negHolds : ¬ gate witnessNeg

/-- Every genuine structural turn induces a verbal fiber split on `Q`. -/
theorem structuralTurnInducesVerbalSplit {Full : Type u} {Verbal : Type v}
    {πLang : Full → Verbal} {Q : Full → Prop}
    (turn : StructuralTurn πLang Q) :
    VerbalFiberSplit πLang Q :=
  ⟨turn.witnessPos, turn.witnessNeg, turn.sameVerbal,
    turn.branchPos turn.witnessPos turn.posHolds,
    turn.branchNeg turn.witnessNeg turn.negHolds⟩

/-- Opposite conclusions asserted at the *same* state without a separating gate are
directly contradictory. -/
theorem unscopedContradictoryTurnRefuted {Full : Type u}
    (Q : Full → Prop) (x : Full) (hPos : Q x) (hNeg : ¬ Q x) : False :=
  hNeg hPos

/-! ## 3. Two-Projection Attribution (`πModel : World → Full` vs `πLang : Full → Verbal`) -/

/-- Constructive failure-attribution dichotomy: when a formal theorem is sound and reality
fails at `ω`, either (left) a formal premise fails at `πModel ω` (implicating verbal loss
only if that premise was hidden in `Ker(πLang)`), or (right) every formal premise and
`ModelHolds` hold yet reality fails, refuting the model-to-world prediction. -/
theorem twoProjectionAttributionDichotomy {World : Type u} {Full : Type v}
    (πModel : World → Full)
    (ModelPrem ModelHolds : Full → Prop)
    (RealHolds : World → Prop)
    (hSound : ∀ x : Full, ModelPrem x → ModelHolds x)
    (ω : World) (hFail : ¬ RealHolds ω)
    (decPrem : Decidable (ModelPrem (πModel ω))) :
    (¬ ModelPrem (πModel ω)) ∨
    (ModelPrem (πModel ω) ∧ ModelHolds (πModel ω) ∧ ¬ RealHolds ω ∧
      ¬ (∀ w : World, ModelHolds (πModel w) → RealHolds w)) :=
  match decPrem with
  | isFalse hNotPrem => Or.inl hNotPrem
  | isTrue hPrem =>
    let hModel : ModelHolds (πModel ω) := hSound (πModel ω) hPrem
    Or.inr ⟨hPrem, hModel, hFail, fun hCorr => hFail (hCorr ω hModel)⟩

/-- **Model-Collapse Ceiling (`modelFiberSplitRefutesEveryVerbalRefinement`):**
If `πModel : World → Full` merges two real situations `ω₁, ω₂` with opposite real outcomes,
then for *every* language projection `πLang : Full → Verbal` and *every* verbal rule
`cert : Verbal → Prop`, `cert (πLang (πModel ·))` cannot be both sound and complete for
`RealHolds`. No verbal elaboration inside `Full` can repair a collapsed `πModel`. -/
theorem modelFiberSplitRefutesEveryVerbalRefinement
    {World : Type u} {Full : Type v} {Verbal : Type w}
    (πModel : World → Full) (πLang : Full → Verbal)
    (RealHolds : World → Prop)
    {ω₁ ω₂ : World} (hModelEq : πModel ω₁ = πModel ω₂)
    (hYes : RealHolds ω₁) (hNo : ¬ RealHolds ω₂)
    (cert : Verbal → Prop) :
    ¬ ((∀ w : World, cert (πLang (πModel w)) → RealHolds w) ∧
       (∀ w : World, RealHolds w → cert (πLang (πModel w)))) := by
  apply verbalFiberSplitRefutesCert (fun w => πLang (πModel w)) RealHolds
  exact ⟨ω₁, ω₂, congrArg πLang hModelEq, hYes, hNo⟩

end Dao.Core.Communication.ProjectionAudit
