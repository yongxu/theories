import Dao.Core.Kernel.Expression
import Dao.Core.Structure.OpenCarrierDynamics

set_option autoImplicit false
set_option genInjectivity false

/-!
# A vocabulary that traces back to roots

In a vocabulary some words are roots and the others are defined, each by a text in the vocabulary
itself. When do people who share the definitions share the meanings?

* `tracesToRoots`: if following the definitions below a word always comes to an end, the word has a
  spelling in roots alone, and one spelling serves every reader who keeps the definitions. With
  finitely many words it is enough that no definition runs in a circle
  (`SelfReferenceBoundary.acyclicFinDefGraphWellFounded`).
* `sharedVocabulary`: if this holds for every word, readers who keep the same definitions and agree
  on the roots agree on every text. `namingKeepsMeaning`: a name and its spelling are one expression, so naming changes the
  length of a text and not its meaning.
* `repairStaysLocal`: a word keeps its meaning when only definitions and roots it does not rest on
  are changed.
* `circleLeavesOpen`: with two words defined by each other, two readers can keep every definition
  and still differ.

This is `SelfReferenceBoundary.wellFoundedUniqueValuation` read for a language, with agreement
weakened from equality to `Continuation.Same`. It answers one half of question Q13 of
`docs/ORIGINAL-QUESTIONS-AUDIT.zh.md`: shared roots and definitions that end in them suffice for
agreement. It says
nothing about whether any way of living together leads people to such a vocabulary.

**Main theorem.** `tracesToRoots`: if following definitions below a word terminates, the word has a
spelling in roots alone that acts identically for every reader keeping those definitions.
**Main theorem.** `sharedVocabulary`: on a well-founded vocabulary, readers who keep the same
definitions and agree on the roots agree on every text up to `Continuation.Same`.
-/

namespace Dao.Core.Structure.Vocabulary

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Expression
open Dao.Core.Structure.SelfReferenceBoundary
open Dao.Core.Structure.OpenCarrierDynamics (DepCone depConeClosed)

universe u v w

variable {W : Type u} {S : Type v} {C : Type w}

/-- The words a definition uses. Roots (`none`) use none. -/
def uses (define : W → Option (List W)) : DefGraph W where
  uses word part := ∃ text, define word = some text ∧ part ∈ text

/-- A word is a root when nothing defines it. -/
def IsRoot (define : W → Option (List W)) (word : W) : Prop :=
  define word = none

/-- The word itself and everything its definition rests on, directly or not. -/
abbrev RestsOn (define : W → Option (List W)) (word part : W) : Prop :=
  DepCone (uses define) word part

/-- A reader keeps a definition when the word does what its defining text does. -/
def Keeps (define : W → Option (List W)) (act : S → W → S) (word : W) : Prop :=
  ∀ text, define word = some text → ∀ s, act s word = said act s text

private theorem restsBelow {define : W → Option (List W)} {word part low : W}
    (h : (uses define).uses word part) (k : RestsOn define part low) : RestsOn define word low :=
  match k with
  | .inl e => .inr (.single (e ▸ h))
  | .inr r => .inr (.step h r)

/-- `spelling` uses only roots that `word` rests on, and does what `word` does for every reader who
keeps the definitions `word` rests on. -/
def Spells (S : Type v) (define : W → Option (List W)) (word : W) (spelling : List W) : Prop :=
  (∀ root, root ∈ spelling → IsRoot define root ∧ RestsOn define word root) ∧
    ∀ act : S → W → S, (∀ part, RestsOn define word part → Keeps define act part) →
      ∀ s, act s word = said act s spelling

private theorem memAppend {a : W} : ∀ {p q : List W}, a ∈ p ++ q → a ∈ p ∨ a ∈ q
  | [], _, h => .inr h
  | _ :: _, _, .head _ => .inl (.head _)
  | _ :: _, _, .tail _ h => (memAppend h).imp (.tail _) id

private theorem spellText {define : W → Option (List W)} (text : List W)
    (each : ∀ part, part ∈ text → ∃ spelling, Spells S define part spelling) :
    ∃ spelling, (∀ root, root ∈ spelling →
        IsRoot define root ∧ ∃ part, part ∈ text ∧ RestsOn define part root) ∧
      ∀ act : S → W → S,
        (∀ part, part ∈ text → ∀ low, RestsOn define part low → Keeps define act low) →
        ∀ s, said act s text = said act s spelling := by
  induction text with
  | nil => exact ⟨[], (fun _ h => nomatch h), fun _ _ _ => rfl⟩
  | cons word text ih =>
    obtain ⟨first, firstRoots, firstActs⟩ := each word (.head _)
    obtain ⟨rest, restRoots, restActs⟩ := ih fun part h => each part (.tail _ h)
    refine ⟨first ++ rest, fun root h => ?_, fun act keep s => ?_⟩
    · cases memAppend h with
      | inl h => exact ⟨(firstRoots root h).1, word, .head _, (firstRoots root h).2⟩
      | inr h =>
        obtain ⟨isRoot, part, hp, r⟩ := restRoots root h
        exact ⟨isRoot, part, .tail _ hp, r⟩
    · rw [saidAppend, ← firstActs act (keep word (.head _)) s]
      exact restActs act (fun part h => keep part (.tail _ h)) (act s word)

/-- **A word traces back to roots when following its definitions always comes to an end.** Its spelling is one text of
roots that does what the word does, for every reader who keeps the definitions below it. -/
theorem tracesToRoots {define : W → Option (List W)} {word : W}
    (grounded : Acc (fun part word => (uses define).uses word part) word) :
    ∃ spelling, Spells S define word spelling := by
  induction grounded with
  | intro word _ ih =>
    match hd : define word with
    | none =>
      refine ⟨[word], fun root h => ?_, fun _ _ _ => rfl⟩
      cases h with
      | head => exact ⟨hd, .inl rfl⟩
      | tail _ h => exact nomatch h
    | some text =>
      obtain ⟨spelling, roots, acts⟩ := spellText (S := S) (define := define) text
        fun part h => ih part ⟨text, hd, h⟩
      refine ⟨spelling, fun root h => ?_, fun act keep s => ?_⟩
      · obtain ⟨isRoot, part, hp, r⟩ := roots root h
        exact ⟨isRoot, restsBelow ⟨text, hd, hp⟩ r⟩
      · rw [keep word (.inl rfl) text hd s]
        exact acts act (fun part hp low r => keep low (restsBelow ⟨text, hd, hp⟩ r)) s

/-- **Two readers agree on a word** when they keep the definitions it rests on and agree on the roots it
rests on, and following those definitions always comes to an end. -/
theorem agreeOnWord {define : W → Option (List W)} {mine yours : S → W → S} {ask : C → S → Prop}
    {word : W} (grounded : Acc (fun part word => (uses define).uses word part) word)
    (keepMine : ∀ part, RestsOn define word part → Keeps define mine part)
    (keepYours : ∀ part, RestsOn define word part → Keeps define yours part)
    (roots : ∀ root, RestsOn define word root → IsRoot define root →
      ∀ s, Same mine ask (mine s root) (yours s root)) (s : S) :
    Same mine ask (mine s word) (yours s word) := by
  obtain ⟨spelling, below, acts⟩ := tracesToRoots (S := S) grounded
  rw [acts mine keepMine s, acts yours keepYours s]
  exact agreeOnText spelling (fun root h => roots root (below root h).2 (below root h).1) s

/-- **Share the definitions, agree on the roots, and you agree on every text**, if following the
definitions always comes to an end. -/
theorem sharedVocabulary {define : W → Option (List W)} (grounded : WellFoundedDef (uses define))
    {mine yours : S → W → S} {ask : C → S → Prop} (keepMine : ∀ word, Keeps define mine word)
    (keepYours : ∀ word, Keeps define yours word)
    (roots : ∀ root, IsRoot define root → ∀ s, Same mine ask (mine s root) (yours s root)) :
    ∀ text s, Same mine ask (said mine s text) (said yours s text) :=
  (agreeIff mine yours ask).mp fun word => agreeOnWord (grounded.apply word)
    (fun part _ => keepMine part) (fun part _ => keepYours part) fun root _ => roots root

/-- **Naming changes length, not meaning.** For a reader who keeps the definitions, a word and its
spelling in roots replace each other in every longer text. -/
theorem namingKeepsMeaning {define : W → Option (List W)} {act : S → W → S} {ask : C → S → Prop}
    (keep : ∀ word, Keeps define act word) {word : W} {spelling : List W}
    (h : Spells S define word spelling) : Alike act ask [word] spelling := by
  intro s c
  show after act ask c (act s word) ↔ _
  rw [h.2 act (fun part _ => keep part) s]

/-- **Repair stays local.** After a change of definitions and readings, a word means what it meant
if everything it rests on was left alone. Only words built on a changed word can move. -/
theorem repairStaysLocal {define define' : W → Option (List W)} {old new : S → W → S}
    {ask : C → S → Prop} {word : W}
    (grounded : Acc (fun part word => (uses define).uses word part) word)
    (keepOld : ∀ part, RestsOn define word part → Keeps define old part)
    (keepNew : ∀ part, RestsOn define word part → Keeps define' new part)
    (untouched : ∀ part, RestsOn define word part → define' part = define part)
    (roots : ∀ root, RestsOn define word root → IsRoot define root → ∀ s, new s root = old s root)
    (s : S) : Same old ask (old s word) (new s word) :=
  agreeOnWord grounded keepOld
    (fun part h text hd => keepNew part h text ((untouched part h).trans hd))
    (fun root h r s c => by rw [roots root h r s]) s

/-! ## A circle leaves the meaning open -/

/-- Two words, each defined by the other. -/
def circle (word : Bool) : Option (List Bool) :=
  some [!word]

/-- **Readers can keep every definition of a circle and still differ.** One takes both words to
change nothing, the other takes both to switch the lamp on. There are no roots to disagree about. -/
theorem circleLeavesOpen : ∃ mine yours : Bool → Bool → Bool,
    (∀ word, Keeps circle mine word) ∧ (∀ word, Keeps circle yours word) ∧
      (∀ word, ¬ IsRoot circle word) ∧
      ¬ Same mine (fun (_ : Unit) s => s = true) (mine false true) (yours false true) := by
  refine ⟨fun s _ => s, fun _ _ => true, ?_, ?_, fun word h => ?_, ?_⟩
  · rintro word _ ⟨⟩ s; rfl
  · rintro word _ ⟨⟩ s; rfl
  · have no : some [!word] = none := h
    exact nomatch no
  · intro h
    exact Bool.noConfusion ((h ([], ())).mpr rfl)

end Dao.Core.Structure.Vocabulary
