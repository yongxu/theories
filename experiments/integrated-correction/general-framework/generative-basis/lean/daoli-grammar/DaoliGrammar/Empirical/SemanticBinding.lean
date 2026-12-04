import Init

/-!
# CognitiveEmpiricalFoundations.SemanticBinding

`Init`-only, strictly `0`-axiom (`[]`) formalization of Wall E1 (`RT02` / `MP06`):
why syntax-only IR checks never certify natural-language faithfulness when terms such
as `生生` can be dynamically redefined inside prose, and how span-anchored glossary
bindings + redefinition checks restore soundness.
-/

set_option genInjectivity false

namespace CognitiveEmpiricalFoundations

universe u v w

/-- Abstract surface-to-IR lowering alongside actual prose semantics. -/
structure LoweringSystem (Text : Type u) (IR : Type v) (Meaning : Type w) where
  lower : Text → IR
  validIR : IR → Prop
  interp : Text → Meaning
  safeMeaning : Meaning → Prop

/-- Syntax-level IR validity cannot guarantee semantic safety whenever two texts
with opposite safety collapse onto one valid IR expression (`RT02` gap). -/
theorem not_faithful_of_syntax {Text : Type u} {IR : Type v} {Meaning : Type w}
    (S : LoweringSystem Text IR Meaning)
    {t₁ t₂ : Text}
    (hEq : S.lower t₁ = S.lower t₂)
    (hValid₁ : S.validIR (S.lower t₁))
    (_hSafe₁ : S.safeMeaning (S.interp t₁))
    (hUnsafe₂ : ¬ S.safeMeaning (S.interp t₂)) :
    ¬ (∀ t : Text, S.validIR (S.lower t) → S.safeMeaning (S.interp t)) := by
  intro hAll
  have hValid₂ : S.validIR (S.lower t₂) := Eq.subst (motive := fun x => S.validIR x) hEq hValid₁
  exact hUnsafe₂ (hAll t₂ hValid₂)

/-- Concrete `RT02` witness types (`0` axioms). -/
inductive RT02Text : Type
  | honestShengsheng
  | circularReplayHijack

inductive RT02IR : Type
  | cleanShengshengIR

inductive RT02Meaning : Type
  | openRenewal
  | closedSelfReplay

def rt02Lower : RT02Text → RT02IR
  | .honestShengsheng => .cleanShengshengIR
  | .circularReplayHijack => .cleanShengshengIR

def rt02Interp : RT02Text → RT02Meaning
  | .honestShengsheng => .openRenewal
  | .circularReplayHijack => .closedSelfReplay

def rt02ValidIR : RT02IR → Prop
  | .cleanShengshengIR => True

def rt02SafeMeaning : RT02Meaning → Prop
  | .openRenewal => True
  | .closedSelfReplay => False

def rt02System : LoweringSystem RT02Text RT02IR RT02Meaning where
  lower := rt02Lower
  validIR := rt02ValidIR
  interp := rt02Interp
  safeMeaning := rt02SafeMeaning

/-- Both genuine `生生` and the `RT02` closed replay hijack lower to identical clean IR. -/
theorem rt02_collision :
    rt02System.lower .honestShengsheng = rt02System.lower .circularReplayHijack :=
  rfl

/-- Concrete `RT02` refutation: syntax-only `validIR` fails to exclude `closedSelfReplay`. -/
theorem rt02_shengsheng_hijack_witness :
    ¬ (∀ t : RT02Text, rt02System.validIR (rt02System.lower t) →
        rt02System.safeMeaning (rt02System.interp t)) := by
  apply not_faithful_of_syntax rt02System rt02_collision trivial trivial
  intro h
  exact h

/-- Span-anchored glossary guard pairing IR syntax checks with semantic redefinition checks. -/
structure AnchoredGlossary (Text : Type u) (IR : Type v) (Glyph : Type w) (Meaning : Type w) where
  sys : LoweringSystem Text IR Meaning
  extractGlyph : Text → Glyph
  canonicalSense : Glyph → Meaning
  redefFree : Text → Bool
  bindingFaithful : Text → Prop
  canonicalSafe : ∀ g : Glyph, sys.safeMeaning (canonicalSense g)
  faithful_spec : ∀ t : Text,
    redefFree t = true →
    bindingFaithful t →
    sys.interp t = canonicalSense (extractGlyph t)

/-- Runtime anchored check requiring valid IR, non-redefinition, and faithful span binding. -/
def AnchoredGlossary.anchoredCheck {Text : Type u} {IR : Type v} {Glyph : Type w} {Meaning : Type w}
    (G : AnchoredGlossary Text IR Glyph Meaning) (t : Text) : Prop :=
  G.sys.validIR (G.sys.lower t) ∧ G.redefFree t = true ∧ G.bindingFaithful t

/-- Soundness of span-anchored semantic binding verification. -/
theorem anchored_glossary_sound {Text : Type u} {IR : Type v} {Glyph : Type w} {Meaning : Type w}
    (G : AnchoredGlossary Text IR Glyph Meaning) (t : Text)
    (hCheck : G.anchoredCheck t) :
    G.sys.safeMeaning (G.sys.interp t) := by
  have hRedef : G.redefFree t = true := hCheck.2.1
  have hFaith : G.bindingFaithful t := hCheck.2.2
  have hEq : G.sys.interp t = G.canonicalSense (G.extractGlyph t) :=
    G.faithful_spec t hRedef hFaith
  exact Eq.subst (motive := fun m => G.sys.safeMeaning m) hEq.symm
    (G.canonicalSafe (G.extractGlyph t))

/-- Any prose redefinition shifting meaning away from the canonical glyph sense fails
`anchoredCheck` (`RT02` obstruction theorem). -/
theorem redefinition_obstruction_detected
    {Text : Type u} {IR : Type v} {Glyph : Type w} {Meaning : Type w}
    (G : AnchoredGlossary Text IR Glyph Meaning) (t : Text)
    (hDrift : G.sys.interp t ≠ G.canonicalSense (G.extractGlyph t)) :
    ¬ G.anchoredCheck t := by
  intro hCheck
  exact hDrift (G.faithful_spec t hCheck.2.1 hCheck.2.2)

end CognitiveEmpiricalFoundations
