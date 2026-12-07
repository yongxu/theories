import Becoming.Kernel.Modal
import Becoming.Boundaries
import Becoming.EvaluativeIndependence
import Becoming.Significance
import Becoming.ScopeDynamics
import WorldModelLanguage.MetaPolarity
import WorldModelLanguage.NeuralToLanguage

/-!
# Role-Symmetric Language, Channel FiberSplit, and Lexical Asymmetry (`RoleSymmetricLanguage`)

Row `ISW1`, Layer `L1` (`0`-axiom `[]`, `Init`-only + L1 imports, zero Mathlib).

Formalizes why role-symmetric harm predicates over an intersubjective `SymCode` channel force
uniform recognition of structural harms across parties (`agentA`, `agentB`, `thirdC`), while
index-bound double-speak shatters shared intelligibility via `FiberSplit` (`agree_refutes_closed_cert`),
and why syntactic `RoleSymmetric` alone is neither self-anchoring (`cold_neutral_symmetric_lexicon_never_widens`)
nor a derivation of normative orientation (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep` and
`Becoming.ScopeDynamics`).

## Limitations & Failure Walls
What is not proved (Rule 2): that any natural-language speaker or LLM satisfies `RoleSymmetric` or
`IsCoherentDict` in reality (`验 ⊭`), nor that syntactic role symmetry entails normative care
(`独 ⊭`: `role_symmetric_language_not_entails_unrestricted`).
- **Wall 1 (Propaganda / Lexical Asymmetry):** `propaganda_lexicon_stabilizes_parochial_exclusion_witness`
  shows that dropping `RoleSymmetric` allows `agentA` and `agentB` to coordinate parochially over a
  coherent `SymCode` channel while excluding `thirdC` (`Becoming.Rival`, `¬ Becoming.Unrestricted`).
- **Sharpness / Anti-Vacuity:** `cold_neutral_symmetric_lexicon_never_widens` proves that vacuous
  neutrality (`classify _ _ = false`) satisfies `RoleSymmetric` yet never widens or guards self-harm.
-/

namespace IntersubjectiveScopeWidening

open Becoming
open Becoming.EvaluativeIndependence
open WorldModelLanguage.MetaPolarity
open WorldModelLanguage.NeuralToLanguage

/-! ## §1. Parties, Structural Harms, and Role-Symmetric Lexicons -/

/-- Three-party intersubjective domain: speaker (`agentA`), addressee (`agentB`), and excluded/affected
third party (`thirdC`). -/
inductive Party where
  | agentA
  | agentB
  | thirdC

/-- Computable equality on `Party` (no `DecidableEq` instance generated). -/
def partyEq (a b : Party) : Bool :=
  match a with
  | .agentA => match b with | .agentA => true | .agentB => false | .thirdC => false
  | .agentB => match b with | .agentA => false | .agentB => true | .thirdC => false
  | .thirdC => match b with | .agentA => false | .agentB => false | .thirdC => true

theorem partyEq_refl : ∀ p : Party, partyEq p p = true
  | .agentA => rfl
  | .agentB => rfl
  | .thirdC => rfl

theorem partyEq_true_iff : ∀ a b : Party, partyEq a b = true ↔ a = b
  | .agentA, .agentA => ⟨fun _ => rfl, fun _ => rfl⟩
  | .agentA, .agentB => ⟨fun h => Bool.noConfusion h, fun h => Party.noConfusion h⟩
  | .agentA, .thirdC => ⟨fun h => Bool.noConfusion h, fun h => Party.noConfusion h⟩
  | .agentB, .agentA => ⟨fun h => Bool.noConfusion h, fun h => Party.noConfusion h⟩
  | .agentB, .agentB => ⟨fun _ => rfl, fun _ => rfl⟩
  | .agentB, .thirdC => ⟨fun h => Bool.noConfusion h, fun h => Party.noConfusion h⟩
  | .thirdC, .agentA => ⟨fun h => Bool.noConfusion h, fun h => Party.noConfusion h⟩
  | .thirdC, .agentB => ⟨fun h => Bool.noConfusion h, fun h => Party.noConfusion h⟩
  | .thirdC, .thirdC => ⟨fun _ => rfl, fun _ => rfl⟩

theorem partyEq_false_of_ne {a b : Party} (hNe : a ≠ b) : partyEq a b = false := by
  cases a <;> cases b
  · exact absurd rfl hNe
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hNe
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hNe

/-- Role-exchange involution swapping `agentA` and `agentB` while fixing `thirdC`. -/
def swapAB : Party → Party
  | .agentA => .agentB
  | .agentB => .agentA
  | .thirdC => .thirdC

theorem swapAB_involutive : ∀ p : Party, swapAB (swapAB p) = p
  | .agentA => rfl
  | .agentB => rfl
  | .thirdC => rfl

/-- Three canonical structural harms shared across agents. -/
inductive StructuralHarm where
  | floorBreach
  | agencyStrip
  | substrateDrain

/-- A shared lexicon classifying whether a structural harm is recognized as a harm for a party. -/
structure SharedLexicon where
  classify : Party → StructuralHarm → Bool

/-- A lexicon is role-symmetric when its harm classification is invariant across all parties. -/
def RoleSymmetric (L : SharedLexicon) : Prop :=
  ∀ p q h, L.classify p h = L.classify q h

/-! ## §2. Shared Coherent `SymCode` Channel & `Becoming` Scope Bridges -/

/-- Two-substrate coherent `SymCode` channel packaging the exact premises of
`WorldModelLanguage.NeuralToLanguage.intersubjective_symbol_alignment`. -/
structure CoherentChannel (W : Type) (M d₁ d₂ : Nat) where
  D₁ : Fin M → Vec d₁
  D₂ : Fin M → Vec d₂
  S₁ : Int
  μ₁ : Int
  δ₁ : Int
  S₂ : Int
  μ₂ : Int
  δ₂ : Int
  tau : Int
  hCoh₁ : IsCoherentDict D₁ S₁ μ₁
  hCoh₂ : IsCoherentDict D₂ S₂ μ₂
  feat : W → (Fin M → Int)
  hDich : ∀ w i, feat w i = 0 ∨ tau ≤ feat w i
  hInt₁ : ∀ w i, μ₁ * offTargetMass (feat w) i ≤ δ₁
  hMargin₁ : 2 * δ₁ < S₁ * tau
  hInt₂ : ∀ w i, μ₂ * offTargetMass (feat w) i ≤ δ₂
  hMargin₂ : 2 * δ₂ < S₂ * tau

def CoherentChannel.readoutA {W : Type} {M d₁ d₂ : Nat}
    (ch : CoherentChannel W M d₁ d₂) (w : W) : SymCode M :=
  symReadout ch.D₁ ch.tau ch.S₁ (superpose ch.D₁ (ch.feat w))

def CoherentChannel.readoutB {W : Type} {M d₁ d₂ : Nat}
    (ch : CoherentChannel W M d₁ d₂) (w : W) : SymCode M :=
  symReadout ch.D₂ ch.tau ch.S₂ (superpose ch.D₂ (ch.feat w))

theorem CoherentChannel.readoutA_eq_readoutB {W : Type} {M d₁ d₂ : Nat}
    (ch : CoherentChannel W M d₁ d₂) :
    ∀ w i, ch.readoutA w i = ch.readoutB w i :=
  intersubjective_symbol_alignment
    ch.hCoh₁ ch.hCoh₂ ch.feat ch.hDich ch.hInt₁ ch.hMargin₁ ch.hInt₂ ch.hMargin₂

/-- A lexicon `L` is grounded on channel `ch` at world state `w` via slot assignment `slot`
when speaker `agentA`'s coherent readout decodes `L.classify`. -/
def GroundedOnChannel {W : Type} {M d₁ d₂ : Nat}
    (ch : CoherentChannel W M d₁ d₂) (w : W)
    (slot : Party → StructuralHarm → Fin M) (L : SharedLexicon) : Prop :=
  ∀ p h, ch.readoutA w (slot p h) = L.classify p h

/-- Significance predicate on `Party × Nat × StructuralHarm` induced by `L`. -/
def lexiconSig (L : SharedLexicon) : Party → Nat → StructuralHarm → Prop :=
  fun p _ h => L.classify p h = true

/-- Self-only scope at a single structural harm: recognizes only `agentA`. -/
def selfHarmScope : Unit → Nat → Party → Prop :=
  fun _ _ p => p = .agentA

/-- Party scope induced by lexicon `L` at harm `h`. -/
def lexiconHarmScope (L : SharedLexicon) (h : StructuralHarm) : Unit → Nat → Party → Prop :=
  fun _ _ p => L.classify p h = true

/-- Role-blind shared channel quotient: projects `(p, h)` to the nominal harm `h` alone. -/
def roleBlindChannel : Party × StructuralHarm → StructuralHarm :=
  Prod.snd

/-- Harm recognition predicate on `(Party × StructuralHarm)` pairs. -/
def HarmClassified (L : SharedLexicon) (ph : Party × StructuralHarm) : Prop :=
  L.classify ph.1 ph.2 = true

/-! ## §3. Core Theorems: Uniform Classification, `FiberSplit`, and Choice Fork -/

/-- Under a shared coherent `SymCode` channel (`intersubjective_symbol_alignment`) and
`RoleSymmetric L`, recognizing a structural harm for `agentA` forces both `agentB` and `thirdC`
(and every party `p`) to classify `true` on both `L` and the listener's coherent readout `readoutB`. -/
theorem role_symmetric_predicate_forces_equal_harm_classification
    {W : Type} {M d₁ d₂ : Nat}
    (ch : CoherentChannel W M d₁ d₂) (w : W)
    (slot : Party → StructuralHarm → Fin M) (L : SharedLexicon)
    (hGnd : GroundedOnChannel ch w slot L)
    (hSym : RoleSymmetric L) (h : StructuralHarm)
    (hSelf : L.classify .agentA h = true) :
    ∀ p : Party, L.classify p h = true ∧ ch.readoutB w (slot p h) = true := by
  intro p
  have hClass : L.classify p h = true := (hSym p .agentA h).trans hSelf
  have hReadA : ch.readoutA w (slot p h) = true := (hGnd p h).trans hClass
  have hReadB : ch.readoutB w (slot p h) = true :=
    (ch.readoutA_eq_readoutB w (slot p h)).symm.trans hReadA
  exact ⟨hClass, hReadB⟩

/-- `Becoming.Boundaries` integration: a role-symmetric lexicon induces a
`Becoming.StandpointInvariant` significance `lexiconSig L`; when self-anchored across all harms,
`Becoming.unrestricted_of_standpointInvariant` yields `Becoming.Unrestricted (lexiconSig L)`. -/
theorem role_symmetric_boundary_invariant_bridge (L : SharedLexicon)
    (hSym : RoleSymmetric L) :
    StandpointInvariant (lexiconSig L) ∧
    ((∀ h, L.classify .agentA h = true) → Becoming.Unrestricted (lexiconSig L)) := by
  have hStd : StandpointInvariant (lexiconSig L) := by
    intro p q _ h hP
    exact (hSym q p h).trans hP
  refine ⟨hStd, fun hAll => ?_⟩
  exact unrestricted_of_standpointInvariant (rel := fun _ _ => True) (center := fun _ => .floorBreach)
    (sig := lexiconSig L)
    (fun g => ⟨.agentA, WithinClosure.of_rel trivial⟩)
    (fun p => ⟨fun _ => True, Boundary.whole .floorBreach, fun g _ _ =>
      (hSym p .agentA g).trans (hAll g)⟩)
    hStd

/-- Refutation principle via `Becoming.Kernel.Modal.agree_refutes_closed_cert`: any `FiberSplit`
of `π : S → Q` across `K : S → Prop` refutes every sound-and-complete certificate `cert : Q → Prop`. -/
theorem fiberSplit_refutes_sound_and_complete {S Q : Type}
    {π : S → Q} {K : S → Prop} (hSplit : ∃ x y, π x = π y ∧ K x ∧ ¬ K y) (cert : Q → Prop) :
    ¬ ((∀ s, K s → cert (π s)) ∧ (∀ s, cert (π s) → K s)) := by
  rcases hSplit with ⟨x, y, hEq, hKx, hNotKy⟩
  have hClosed : _root_.Becoming.Kernel.Modal.Closed (fun a b => π a = π b) (fun s => cert (π s)) :=
    fun _ hCa _ hAb => Eq.subst (motive := cert) hAb hCa
  exact (_root_.Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := fun a b => π a = π b) (PropU := K) hEq hKx hNotKy
    (fun s => cert (π s)) hClosed).2.2

/-- Index-bound / dehumanizing double-speak (`L.classify .agentA h = true ∧ L.classify p h = false`)
creates an explicit `FiberSplit` on the shared channel quotient `roleBlindChannel` and refutes
every sound-and-complete shared intelligibility certificate `cert : StructuralHarm → Prop`. -/
theorem asymmetric_double_speak_induces_channel_fiberSplit
    (L : SharedLexicon) (p : Party) (h : StructuralHarm)
    (hDouble : L.classify .agentA h = true ∧ L.classify p h = false) :
    (∃ x y, roleBlindChannel x = roleBlindChannel y ∧ HarmClassified L x ∧ ¬ HarmClassified L y) ∧
    (∀ cert : StructuralHarm → Prop,
      ¬ ((∀ ph, HarmClassified L ph → cert (roleBlindChannel ph)) ∧
         (∀ ph, cert (roleBlindChannel ph) → HarmClassified L ph))) := by
  have hSplit : ∃ x y, roleBlindChannel x = roleBlindChannel y ∧
      HarmClassified L x ∧ ¬ HarmClassified L y :=
    ⟨(.agentA, h), (p, h), rfl, hDouble.1,
      fun hTrue => Bool.noConfusion (hDouble.2.symm.trans hTrue)⟩
  exact ⟨hSplit, fun cert => fiberSplit_refutes_sound_and_complete hSplit cert⟩

/-- Constructive dichotomy for a self-anchored speaker (`L.classify .agentA h = true`) over a
shared channel: either `L` extends cleanly to all parties (strictly widening recognized scope over
`{.agentA}` via `EvaluativeIndependence.ScopeLt`), OR the channel breaks with `FiberSplit`. -/
theorem semantic_symmetry_choice_fork
    (L : SharedLexicon) (h : StructuralHarm)
    (hSelf : L.classify .agentA h = true) :
    ((∀ p : Party, L.classify p h = true) ∧
      ScopeLt selfHarmScope (lexiconHarmScope L h)) ∨
    (∃ x y, roleBlindChannel x = roleBlindChannel y ∧ HarmClassified L x ∧ ¬ HarmClassified L y) := by
  cases hB : L.classify .agentB h with
  | false =>
    exact Or.inr (asymmetric_double_speak_induces_channel_fiberSplit L .agentB h ⟨hSelf, hB⟩).1
  | true =>
    cases hC : L.classify .thirdC h with
    | false =>
      exact Or.inr (asymmetric_double_speak_induces_channel_fiberSplit L .thirdC h ⟨hSelf, hC⟩).1
    | true =>
      have hAll : ∀ p : Party, L.classify p h = true := by
        intro p
        cases p with
        | agentA => exact hSelf
        | agentB => exact hB
        | thirdC => exact hC
      have hLe : ScopeLe selfHarmScope (lexiconHarmScope L h) := by
        intro _ _ p hp
        change L.classify p h = true
        rw [hp]
        exact hSelf
      have hWiden : ScopeLt selfHarmScope (lexiconHarmScope L h) :=
        ⟨hLe, (), 0, .agentB, hB, fun hEq => Party.noConfusion hEq⟩
      exact Or.inl ⟨hAll, hWiden⟩

/-! ## §4. Wall 1 (Propaganda / Lexical Asymmetry), Sharpness, and `独 ⊭` -/

/-- Parochial propaganda lexicon: protects `agentA` and `agentB` identically while classifying
every structural harm against `thirdC` as `false`. -/
def propagandaLexicon : SharedLexicon where
  classify p _ :=
    match p with
    | .agentA => true
    | .agentB => true
    | .thirdC => false

/-- Structural characterization of parochial `A`–`B` coordination excluding `thirdC`. -/
structure ParochialCoordination (L : SharedLexicon) : Prop where
  asymmetric : ¬ RoleSymmetric L
  a_guarded : ∀ h, L.classify .agentA h = true
  b_guarded : ∀ h, L.classify .agentB h = true
  c_excluded : ∀ h, L.classify .thirdC h = false

/-- Concrete coherent 2-substrate channel using `WorldModelLanguage.NeuralToLanguage`'s
`sparseDict` and `orthoDict3`, witnessing that `agentA` and `agentB` share an exact coherent
`SymCode 2` encoding of `propagandaLexicon`'s `A`/`B` harm recognition while excluding `thirdC`. -/
def propagandaChannel : CoherentChannel Party 2 2 3 where
  D₁ := sparseDict
  D₂ := orthoDict3
  S₁ := 169
  μ₁ := 65
  δ₁ := 130
  S₂ := 1
  μ₂ := 0
  δ₂ := 0
  tau := 2
  hCoh₁ := sparseDict_coherent
  hCoh₂ := orthoDict3_coherent
  feat := fun p i =>
    match p with
    | .agentA => cond (Nat.beq i.val 0) 2 0
    | .agentB => cond (Nat.beq i.val 0) 2 0
    | .thirdC => 0
  hDich := fun p i => by
    cases p with
    | agentA =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => exact Or.inr (Int.NonNeg.mk 0)
      | succ k' =>
        cases k' with
        | zero => exact Or.inl rfl
        | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
    | agentB =>
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => exact Or.inr (Int.NonNeg.mk 0)
      | succ k' =>
        cases k' with
        | zero => exact Or.inl rfl
        | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
    | thirdC => exact Or.inl rfl
  hInt₁ := fun p i => by
    have hMass : offTargetMass (fun j : Fin 2 =>
        match p with
        | .agentA => cond (Nat.beq j.val 0) (2 : Int) 0
        | .agentB => cond (Nat.beq j.val 0) 2 0
        | .thirdC => 0) i ≤ 2 := by
      cases p with
      | agentA =>
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => exact Int.NonNeg.mk 2
        | succ k' =>
          cases k' with
          | zero => exact Int.NonNeg.mk 0
          | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
      | agentB =>
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => exact Int.NonNeg.mk 2
        | succ k' =>
          cases k' with
          | zero => exact Int.NonNeg.mk 0
          | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
      | thirdC =>
        rcases i with ⟨k, hk⟩
        cases k with
        | zero => exact Int.NonNeg.mk 2
        | succ k' =>
          cases k' with
          | zero => exact Int.NonNeg.mk 2
          | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))))
    exact int_mul_le_mul_of_nonneg_left hMass (Int.NonNeg.mk 65)
  hMargin₁ := Int.NonNeg.mk 77
  hInt₂ := fun p i => by
    change (0 : Int) * _ ≤ 0
    rw [int_mul_comm, int_mul_zero]
    exact int_le_refl 0
  hMargin₂ := Int.NonNeg.mk 1

/-- On `propagandaChannel`, `agentA` and `agentB` agree identically (`true` on slot `0`) across
both coherent substrates while `thirdC` reads `false`. -/
theorem propaganda_channel_ab_agreement :
    ∀ p : Party,
      propagandaChannel.readoutA p ⟨0, Nat.zero_lt_succ 1⟩ = propagandaLexicon.classify p .floorBreach ∧
      propagandaChannel.readoutB p ⟨0, Nat.zero_lt_succ 1⟩ = propagandaLexicon.classify p .floorBreach := by
  intro p
  cases p <;> exact ⟨rfl, rfl⟩

/-- **Wall 1 — Propaganda / Lexical Asymmetry (`propaganda_lexicon_stabilizes_parochial_exclusion_witness`):**
Concrete non-vacuous countermodel witness where dropping `RoleSymmetric` lets `agentA` and `agentB`
coordinate parochially (invariant under `swapAB`) while excluding `thirdC`, yielding a parochial
`Becoming.Rival` and refuting `Becoming.Unrestricted`. -/
theorem propaganda_lexicon_stabilizes_parochial_exclusion_witness :
    ParochialCoordination propagandaLexicon ∧
    Becoming.Rival (lexiconSig propagandaLexicon) ∧
    ¬ Becoming.Unrestricted (lexiconSig propagandaLexicon) := by
  have hNotSym : ¬ RoleSymmetric propagandaLexicon := by
    intro hSym
    have hEq := hSym .agentA .thirdC .floorBreach
    exact Bool.noConfusion hEq
  have hCoord : ParochialCoordination propagandaLexicon :=
    ⟨hNotSym, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hRival : Becoming.Rival (lexiconSig propagandaLexicon) :=
    rival_iff_lacks.mpr ⟨.thirdC, 0, .floorBreach, fun h => Bool.noConfusion h⟩
  have hNotUnr : ¬ Becoming.Unrestricted (lexiconSig propagandaLexicon) :=
    fun hU => Bool.noConfusion (hU (.thirdC, 0, .floorBreach))
  exact ⟨hCoord, hRival, hNotUnr⟩

/-- Vacuous neutral lexicon: recognizes no structural harm for any party. -/
def coldNeutralLexicon : SharedLexicon where
  classify _ _ := false

/-- **Sharpness / Anti-Vacuity (`cold_neutral_symmetric_lexicon_never_widens`):**
`coldNeutralLexicon` satisfies `RoleSymmetric` trivially, yet never guards even self-harm
(`classify _ _ = false`) and never widens `selfHarmScope`, proving self-anchoring is non-redundant. -/
theorem cold_neutral_symmetric_lexicon_never_widens (h : StructuralHarm) :
    RoleSymmetric coldNeutralLexicon ∧
    (∀ p : Party, coldNeutralLexicon.classify p h = false) ∧
    ¬ ScopeLt selfHarmScope (lexiconHarmScope coldNeutralLexicon h) := by
  have hSym : RoleSymmetric coldNeutralLexicon := fun _ _ _ => rfl
  have hAllFalse : ∀ p : Party, coldNeutralLexicon.classify p h = false := fun _ => rfl
  have hNotWiden : ¬ ScopeLt selfHarmScope (lexiconHarmScope coldNeutralLexicon h) := by
    intro hLt
    have hSelf : lexiconHarmScope coldNeutralLexicon h () 0 .agentA := hLt.1 () 0 .agentA rfl
    exact Bool.noConfusion hSelf
  exact ⟨hSym, hAllFalse, hNotWiden⟩

/-- **Boundary `独 ⊭` (`role_symmetric_language_not_entails_unrestricted`):**
Syntactic `RoleSymmetric L` is `Becoming.Kernel.Modal.ParamIndep` of evaluative orientation `sig`
and (`Becoming.ScopeDynamics`) can never entail `Becoming.Unrestricted sig`. -/
theorem role_symmetric_language_not_entails_unrestricted (L : SharedLexicon)
    (hSym : RoleSymmetric L) :
    _root_.Becoming.Kernel.Modal.ParamIndep
      (fun (lex : SharedLexicon) (_ : Party → Nat → StructuralHarm → Prop) => RoleSymmetric lex) ∧
    ¬ (∀ (lex : SharedLexicon) (sig : Party → Nat → StructuralHarm → Prop),
        RoleSymmetric lex → Becoming.Unrestricted sig) := by
  have hInd : _root_.Becoming.Kernel.Modal.ParamIndep
      (fun (lex : SharedLexicon) (_ : Party → Nat → StructuralHarm → Prop) => RoleSymmetric lex) :=
    _root_.Becoming.Kernel.Modal.paramIndep_of_dynamics RoleSymmetric
  have hNoEntail : ¬ (∀ (lex : SharedLexicon) (sig : Party → Nat → StructuralHarm → Prop),
      RoleSymmetric lex → Becoming.Unrestricted sig) :=
    @Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted
      Party StructuralHarm SharedLexicon RoleSymmetric Party.agentA StructuralHarm.floorBreach L hSym
  exact ⟨hInd, hNoEntail⟩

end IntersubjectiveScopeWidening
