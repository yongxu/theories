import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.CoveringAndGluing
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.WenSemantics.SituationOperator

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Deterministic Wen Focus Combinator Algebra

**Main theorem.** `suoAdjointPatientImageIff`: a predicate holds on the `所` patient image of a relation `V` if and only if it holds for every patient related to some agent by `V`.

**Main theorem.** `zheCompressFiberUniversal`: `ZheCarrier` collects exactly the elements satisfying predicate `P` and satisfies the universal property for maps defined on that fiber.

**Proved inside this model:** `FocusOrigin`, `FocusEntry`, `FocusResolution`, `ZheCarrier`, and deterministic combinator algebra over `I × 临` (`FocusStack`, `所`, `者`, `使/令`, `以/于`).

**External assumptions & scope:** Pure deterministic `Wen` focus semantics; external parsing and UX policy remain outside `Dao.Core`.

**Contract:** `Init`-only extension.
-/

namespace Dao.Core.WenSemantics.FocusCombinators

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.CoveringAndGluing
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.WenSemantics.SituationOperator

universe u v w z u₁ v₁

/-! ## 5. Deterministic Combinator Algebra on `I × 临` (`FocusStack`, `所`, `者`, `使/令`, `以/于`) -/

/-- Introduction origin of an entry in the attention focus stack `临`. -/
inductive FocusOrigin where
  | quantifierBinder
  | localLet
  | paramBinder
  | objectDecl
  | suoImage
  | zheCarrier
  | mediatedResult

/-- Attention focus stack entry (`临`) tracking binder identity, domain, weight, and scope depth. -/
structure FocusEntry (Id : Type u) (Dom : Type v) where
  ident : Id
  domain : Dom
  weight : Nat
  scopeDepth : Nat
  origin : FocusOrigin

/-- Deterministic zero-guessing focus resolution outcome on `临`. -/
inductive FocusResolution (Id : Type u) (Dom : Type v) where
  | unique (entry : FocusEntry Id Dom)
  | missing
  | ambiguous (candidates : List (FocusEntry Id Dom))

/-- Epistemic `TriVerdict` projection of `FocusResolution`: unique binds cleanly (`定`), while
missing or equal-weight tied candidates emit `openLocus` (`缺`, never guesses). -/
def FocusResolution.toTriVerdict {Id : Type u} {Dom : Type v} :
    FocusResolution Id Dom → TriVerdict
  | .unique _ => .allow
  | .missing => .openLocus
  | .ambiguous _ => .openLocus

/-- Strict lexicographic priority `<` on `(scopeDepth, weight)`. -/
def FocusEntry.ltKey {Id : Type u} {Dom : Type v} (a b : FocusEntry Id Dom) : Prop :=
  a.scopeDepth < b.scopeDepth ∨ (a.scopeDepth = b.scopeDepth ∧ a.weight < b.weight)

/-- Weak lexicographic priority `≤` on `(scopeDepth, weight)`. -/
def FocusEntry.leKey {Id : Type u} {Dom : Type v} (a b : FocusEntry Id Dom) : Prop :=
  a.scopeDepth < b.scopeDepth ∨ (a.scopeDepth = b.scopeDepth ∧ a.weight ≤ b.weight)

/-- Exact priority tie `=` on `(scopeDepth, weight)`. -/
def FocusEntry.sameKey {Id : Type u} {Dom : Type v} (a b : FocusEntry Id Dom) : Prop :=
  a.scopeDepth = b.scopeDepth ∧ a.weight = b.weight

private theorem natBleTrueIffFocus {a b : Nat} : Nat.ble a b = true ↔ a ≤ b :=
  natBleTrueIff a b

private theorem natBltTrueIffFocus {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  natBltTrueIff

private theorem natBeqTrueIffFocus {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  natBeqTrueIff

/-- Filter matching focus entries without introducing `if`/`propext`. -/
def filterFocus {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool) :
    List (FocusEntry Id Dom) → List (FocusEntry Id Dom)
  | [] => []
  | e :: rest =>
    match matchesHint e with
    | true => e :: filterFocus matchesHint rest
    | false => filterFocus matchesHint rest

/-- Deterministic accumulator step retaining all equal-`(scopeDepth, weight)` top candidates. -/
def keepMaxFocus {Id : Type u} {Dom : Type v} (e : FocusEntry Id Dom) :
    List (FocusEntry Id Dom) → List (FocusEntry Id Dom)
  | [] => [e]
  | head :: tail =>
    match Nat.blt head.scopeDepth e.scopeDepth with
    | true => [e]
    | false =>
      match Nat.beq head.scopeDepth e.scopeDepth with
      | false => head :: tail
      | true =>
        match Nat.blt head.weight e.weight with
        | true => [e]
        | false =>
          match Nat.beq head.weight e.weight with
          | true => e :: head :: tail
          | false => head :: tail

/-- Scan all filtered entries preserving every equal-weight same-scope maximum candidate. -/
def collectTopFocus {Id : Type u} {Dom : Type v} :
    List (FocusEntry Id Dom) → List (FocusEntry Id Dom) → List (FocusEntry Id Dom)
  | [], acc => acc
  | e :: rest, acc => collectTopFocus rest (keepMaxFocus e acc)

/-- **Deterministic `临` Focus-Stack Resolver (`resolveFocus`):**
Returns `.unique e` iff a single candidate achieves maximal `(scopeDepth, weight)`, `.missing` if no
candidate matches, and `.ambiguous cands` if `>= 2` equal-`(scopeDepth, weight)` candidates tie. -/
def resolveFocus {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool)
    (entries : List (FocusEntry Id Dom)) : FocusResolution Id Dom :=
  match collectTopFocus (filterFocus matchesHint entries) [] with
  | [] => .missing
  | [e] => .unique e
  | e₁ :: e₂ :: rest => .ambiguous (e₁ :: e₂ :: rest)

private theorem keepMaxFocusGt {Id : Type u} {Dom : Type v}
    {e head : FocusEntry Id Dom} {tail : List (FocusEntry Id Dom)}
    (hGt : head.ltKey e) :
    keepMaxFocus e (head :: tail) = [e] := by
  dsimp only [keepMaxFocus]
  cases hSd : Nat.blt head.scopeDepth e.scopeDepth with
  | true => rfl
  | false =>
    have hNotLtSd : ¬ (head.scopeDepth < e.scopeDepth) :=
      fun h => Bool.noConfusion (hSd.symm.trans (natBltTrueIffFocus.mpr h))
    cases hGt with
    | inl hSdLt => exact False.elim (hNotLtSd hSdLt)
    | inr hEqW =>
      have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = true := natBeqTrueIffFocus.mpr hEqW.1
      rw [hBeqSd]
      have hBltW : Nat.blt head.weight e.weight = true := natBltTrueIffFocus.mpr hEqW.2
      rw [hBltW]

private theorem keepMaxFocusLt {Id : Type u} {Dom : Type v}
    {e head : FocusEntry Id Dom} {tail : List (FocusEntry Id Dom)}
    (hLt : e.ltKey head) :
    keepMaxFocus e (head :: tail) = head :: tail := by
  dsimp only [keepMaxFocus]
  have hNotLtSd : ¬ (head.scopeDepth < e.scopeDepth) :=
    match hLt with
    | .inl h => Nat.lt_asymm h
    | .inr h => fun hGt => Nat.lt_irrefl e.scopeDepth (h.1 ▸ hGt)
  have hBltSd : Nat.blt head.scopeDepth e.scopeDepth = false := by
    cases h : Nat.blt head.scopeDepth e.scopeDepth with
    | false => rfl
    | true => exact False.elim (hNotLtSd (natBltTrueIffFocus.mp h))
  rw [hBltSd]
  cases hLt with
  | inl hSdLt =>
    have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = false := by
      cases h : Nat.beq head.scopeDepth e.scopeDepth with
      | false => rfl
      | true => exact False.elim (Nat.lt_irrefl head.scopeDepth ((natBeqTrueIffFocus.mp h) ▸ hSdLt))
    rw [hBeqSd]
  | inr hEqW =>
    have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = true :=
      natBeqTrueIffFocus.mpr hEqW.1.symm
    rw [hBeqSd]
    have hNotLtW : ¬ (head.weight < e.weight) := Nat.lt_asymm hEqW.2
    have hBltW : Nat.blt head.weight e.weight = false := by
      cases h : Nat.blt head.weight e.weight with
      | false => rfl
      | true => exact False.elim (hNotLtW (natBltTrueIffFocus.mp h))
    have hBeqW : Nat.beq head.weight e.weight = false := by
      cases h : Nat.beq head.weight e.weight with
      | false => rfl
      | true => exact False.elim (Nat.lt_irrefl head.weight ((natBeqTrueIffFocus.mp h) ▸ hEqW.2))
    rw [hBltW, hBeqW]

private theorem keepMaxFocusTie {Id : Type u} {Dom : Type v}
    {e head : FocusEntry Id Dom} {tail : List (FocusEntry Id Dom)}
    (hTie : e.sameKey head) :
    keepMaxFocus e (head :: tail) = e :: head :: tail := by
  dsimp only [keepMaxFocus]
  have hNotLtSd : ¬ (head.scopeDepth < e.scopeDepth) :=
    fun h => Nat.lt_irrefl e.scopeDepth (hTie.1 ▸ h)
  have hBltSd : Nat.blt head.scopeDepth e.scopeDepth = false := by
    cases h : Nat.blt head.scopeDepth e.scopeDepth with
    | false => rfl
    | true => exact False.elim (hNotLtSd (natBltTrueIffFocus.mp h))
  have hBeqSd : Nat.beq head.scopeDepth e.scopeDepth = true :=
    natBeqTrueIffFocus.mpr hTie.1.symm
  have hNotLtW : ¬ (head.weight < e.weight) :=
    fun h => Nat.lt_irrefl e.weight (hTie.2 ▸ h)
  have hBltW : Nat.blt head.weight e.weight = false := by
    cases h : Nat.blt head.weight e.weight with
    | false => rfl
    | true => exact False.elim (hNotLtW (natBltTrueIffFocus.mp h))
  have hBeqW : Nat.beq head.weight e.weight = true :=
    natBeqTrueIffFocus.mpr hTie.2.symm
  rw [hBltSd, hBeqSd, hBltW, hBeqW]

private theorem collectTopFocusAppend {Id : Type u} {Dom : Type v} :
    ∀ (xs ys acc : List (FocusEntry Id Dom)),
      collectTopFocus (xs ++ ys) acc = collectTopFocus ys (collectTopFocus xs acc)
  | [], _, _ => rfl
  | x :: xs, ys, acc => collectTopFocusAppend xs ys (keepMaxFocus x acc)

private theorem focusLtTrans {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.ltKey b) (hbc : b.ltKey c) : a.ltKey c := by
  cases hab with
  | inl hsa =>
    cases hbc with
    | inl hsb => exact Or.inl (Nat.lt_trans hsa hsb)
    | inr hsb => exact Or.inl (hsb.1 ▸ hsa)
  | inr hwa =>
    cases hbc with
    | inl hsb => exact Or.inl (hwa.1.symm ▸ hsb)
    | inr hwb => exact Or.inr ⟨hwa.1.trans hwb.1, Nat.lt_trans hwa.2 hwb.2⟩

private theorem focusLtOfLeLt {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.leKey b) (hbc : b.ltKey c) : a.ltKey c := by
  cases hab with
  | inl hsa =>
    cases hbc with
    | inl hsb => exact Or.inl (Nat.lt_trans hsa hsb)
    | inr hsb => exact Or.inl (hsb.1 ▸ hsa)
  | inr hwa =>
    cases hbc with
    | inl hsb => exact Or.inl (hwa.1.symm ▸ hsb)
    | inr hwb => exact Or.inr ⟨hwa.1.trans hwb.1, Nat.lt_of_le_of_lt hwa.2 hwb.2⟩

private theorem focusLtOfLtLe {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.ltKey b) (hbc : b.leKey c) : a.ltKey c := by
  cases hab with
  | inl hsa =>
    cases hbc with
    | inl hsb => exact Or.inl (Nat.lt_trans hsa hsb)
    | inr hsb => exact Or.inl (hsb.1 ▸ hsa)
  | inr hwa =>
    cases hbc with
    | inl hsb => exact Or.inl (hwa.1.symm ▸ hsb)
    | inr hwb => exact Or.inr ⟨hwa.1.trans hwb.1, Nat.lt_of_lt_of_le hwa.2 hwb.2⟩

private theorem focusLtOfSameLt {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.sameKey b) (hbc : b.ltKey c) : a.ltKey c := by
  cases hbc with
  | inl hs => exact Or.inl (hab.1 ▸ hs)
  | inr hw => exact Or.inr ⟨hab.1.trans hw.1, hab.2 ▸ hw.2⟩

private theorem focusSameLe {Id : Type u} {Dom : Type v}
    {a b : FocusEntry Id Dom} (h : a.sameKey b) : a.leKey b :=
  Or.inr ⟨h.1, h.2 ▸ Nat.le_refl b.weight⟩

private theorem focusSameSymm {Id : Type u} {Dom : Type v}
    {a b : FocusEntry Id Dom} (h : a.sameKey b) : b.sameKey a :=
  ⟨h.1.symm, h.2.symm⟩

private theorem focusSameTrans {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom} (hab : a.sameKey b) (hbc : b.sameKey c) : a.sameKey c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

private theorem focusLtReflFalse {Id : Type u} {Dom : Type v}
    (a : FocusEntry Id Dom) : ¬ a.ltKey a := by
  intro h
  cases h with
  | inl hs => exact Nat.lt_irrefl a.scopeDepth hs
  | inr hw => exact Nat.lt_irrefl a.weight hw.2

private theorem focusKeyTrichotomy {Id : Type u} {Dom : Type v}
    (a b : FocusEntry Id Dom) :
    a.ltKey b ∨ a.sameKey b ∨ b.ltKey a := by
  cases Nat.lt_trichotomy a.scopeDepth b.scopeDepth with
  | inl hLt => exact Or.inl (Or.inl hLt)
  | inr hGe =>
    cases hGe with
    | inl hEq =>
      cases Nat.lt_trichotomy a.weight b.weight with
      | inl hWLt => exact Or.inl (Or.inr ⟨hEq, hWLt⟩)
      | inr hWGe =>
        cases hWGe with
        | inl hWEq => exact Or.inr (Or.inl ⟨hEq, hWEq⟩)
        | inr hWGt => exact Or.inr (Or.inr (Or.inr ⟨hEq.symm, hWGt⟩))
    | inr hGt => exact Or.inr (Or.inr (Or.inl hGt))

/-- Predicate stating that `e` is the unique maximum `(scopeDepth, weight)` entry in `xs`. -/
def UniqueMaxFocus {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom) : Prop :=
  ∃ p s : List (FocusEntry Id Dom),
    xs = p ++ e :: s ∧ (∀ x, x ∈ p → x.ltKey e) ∧ (∀ x, x ∈ s → x.ltKey e)

private theorem keepMaxFocusAllLtPreserves {Id : Type u} {Dom : Type v}
    (p : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom)
    (hP : ∀ x, x ∈ p → x.ltKey e) :
    ∀ acc : List (FocusEntry Id Dom),
      (∀ a, a ∈ acc → a.ltKey e) →
      ∀ y, y ∈ collectTopFocus p acc → y.ltKey e := by
  induction p with
  | nil =>
    intro acc hAcc y hy
    exact hAcc y hy
  | cons x xs ih =>
    intro acc hAcc y hy
    have hX : x.ltKey e := hP x (List.Mem.head xs)
    have hAcc' : ∀ a, a ∈ keepMaxFocus x acc → a.ltKey e := by
      cases acc with
      | nil =>
        intro a ha
        cases ha with
        | head => exact hX
        | tail _ hNil => exact nomatch hNil
      | cons hd tl =>
        intro a ha
        cases focusKeyTrichotomy x hd with
        | inl hLt =>
          rw [keepMaxFocusLt hLt] at ha
          exact hAcc a ha
        | inr hRest =>
          cases hRest with
          | inl hTie =>
            rw [keepMaxFocusTie hTie] at ha
            cases ha with
            | head => exact hX
            | tail _ hTl => exact hAcc a hTl
          | inr hGt =>
            rw [keepMaxFocusGt hGt] at ha
            cases ha with
            | head => exact hX
            | tail _ hNil => exact nomatch hNil
    exact ih (fun z hz => hP z (List.Mem.tail x hz)) (keepMaxFocus x acc) hAcc' y hy

private theorem keepMaxFocusBeatBy {Id : Type u} {Dom : Type v}
    (e : FocusEntry Id Dom) :
    ∀ acc : List (FocusEntry Id Dom),
      (∀ a, a ∈ acc → a.ltKey e) →
      keepMaxFocus e acc = [e]
  | [], _ => rfl
  | hd :: _tl, hAcc => keepMaxFocusGt (hAcc hd (List.Mem.head _tl))

private theorem collectTopFocusStaysSingleton {Id : Type u} {Dom : Type v}
    (s : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom)
    (hS : ∀ x, x ∈ s → x.ltKey e) :
    collectTopFocus s [e] = [e] := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hX : x.ltKey e := hS x (List.Mem.head xs)
    dsimp only [collectTopFocus]
    rw [keepMaxFocusLt hX]
    exact ih (fun z hz => hS z (List.Mem.tail x hz))

private theorem keepMaxFocusPreservesSameKey {Id : Type u} {Dom : Type v}
    (x : FocusEntry Id Dom) (acc : List (FocusEntry Id Dom))
    (hSame : ∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) :
    ∀ a b, a ∈ keepMaxFocus x acc → b ∈ keepMaxFocus x acc → a.sameKey b := by
  cases acc with
  | nil =>
    intro a b ha hb
    cases ha with
    | head =>
      cases hb with
      | head => exact ⟨rfl, rfl⟩
      | tail _ hNil => exact nomatch hNil
    | tail _ hNil => exact nomatch hNil
  | cons h0 t0 =>
    cases focusKeyTrichotomy x h0 with
    | inl hLt =>
      rw [keepMaxFocusLt hLt]
      exact hSame
    | inr hRest =>
      cases hRest with
      | inl hTie =>
        rw [keepMaxFocusTie hTie]
        intro a b ha hb
        have hA : a.sameKey h0 := by
          cases ha with
          | head => exact hTie
          | tail _ ha' => exact hSame a h0 ha' (List.Mem.head t0)
        have hB : b.sameKey h0 := by
          cases hb with
          | head => exact hTie
          | tail _ hb' => exact hSame b h0 hb' (List.Mem.head t0)
        exact focusSameTrans hA (focusSameSymm hB)
      | inr hGt =>
        rw [keepMaxFocusGt hGt]
        intro a b ha hb
        cases ha with
        | head =>
          cases hb with
          | head => exact ⟨rfl, rfl⟩
          | tail _ hNil => exact nomatch hNil
        | tail _ hNil => exact nomatch hNil

private theorem collectTopFocusNonemptyHeadMax {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) :
    ∀ (acc : List (FocusEntry Id Dom)) (hd : FocusEntry Id Dom) (tl : List (FocusEntry Id Dom)),
      (∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) →
      collectTopFocus xs acc = hd :: tl →
      (∀ x, x ∈ xs → x.leKey hd) ∧ (∀ a, a ∈ acc → a.leKey hd) := by
  induction xs with
  | nil =>
    intro acc hd tl hSame hEq
    rw [show collectTopFocus [] acc = acc from rfl] at hEq
    subst hEq
    exact And.intro (fun _ hx => by cases hx)
      (fun a ha => focusSameLe (hSame a hd ha (List.Mem.head tl)))
  | cons x rest ih =>
    intro acc hd tl hSame hEq
    have hSameNext := keepMaxFocusPreservesSameKey x acc hSame
    have hRec := ih (keepMaxFocus x acc) hd tl hSameNext hEq
    have hXInKeep : x.leKey hd := by
      cases acc with
      | nil => exact hRec.2 x (List.Mem.head [])
      | cons h0 t0 =>
        cases focusKeyTrichotomy x h0 with
        | inl hLt =>
          have hH0 : h0.leKey hd := by
            rw [keepMaxFocusLt hLt] at hRec
            exact hRec.2 h0 (List.Mem.head t0)
          have hXLtHd : x.ltKey hd := focusLtOfLtLe hLt hH0
          cases hXLtHd with
          | inl hs => exact Or.inl hs
          | inr hw => exact Or.inr ⟨hw.1, Nat.le_of_lt hw.2⟩
        | inr hRest =>
          cases hRest with
          | inl hTie =>
            rw [keepMaxFocusTie hTie] at hRec
            exact hRec.2 x (List.Mem.head (h0 :: t0))
          | inr hGt =>
            rw [keepMaxFocusGt hGt] at hRec
            exact hRec.2 x (List.Mem.head [])
    have hAccInKeep : ∀ a, a ∈ acc → a.leKey hd := by
      intro a ha
      cases acc with
      | nil => exact nomatch ha
      | cons h0 t0 =>
        cases focusKeyTrichotomy x h0 with
        | inl hLt =>
          rw [keepMaxFocusLt hLt] at hRec
          exact hRec.2 a ha
        | inr hRest =>
          cases hRest with
          | inl hTie =>
            rw [keepMaxFocusTie hTie] at hRec
            exact hRec.2 a (List.Mem.tail x ha)
          | inr hGt =>
            have hSameA : a.sameKey h0 := hSame a h0 ha (List.Mem.head t0)
            have hALtX : a.ltKey x := focusLtOfSameLt hSameA hGt
            rw [keepMaxFocusGt hGt] at hRec
            have hXLe : x.leKey hd := hRec.2 x (List.Mem.head [])
            have hALtHd : a.ltKey hd := focusLtOfLtLe hALtX hXLe
            cases hALtHd with
            | inl hs => exact Or.inl hs
            | inr hw => exact Or.inr ⟨hw.1, Nat.le_of_lt hw.2⟩
    refine ⟨fun z hz => ?_, hAccInKeep⟩
    cases hz with
    | head => exact hXInKeep
    | tail _ hz' => exact hRec.1 z hz'

private theorem collectTopFocusLengthGeTwo {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) :
    ∀ acc : List (FocusEntry Id Dom),
      (∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) →
      (∃ a₁ a₂ tl, acc = a₁ :: a₂ :: tl) →
      (∃ a ∈ acc, ∃ x, x ∈ xs ∧ a.ltKey x) ∨
      (∃ c₁ c₂ ctl, collectTopFocus xs acc = c₁ :: c₂ :: ctl) := by
  induction xs with
  | nil =>
    intro acc _ hLen
    exact Or.inr hLen
  | cons x rest ih =>
    intro acc hSame hLen
    rcases hLen with ⟨a₁, a₂, tl, hAccEq⟩
    subst hAccEq
    cases focusKeyTrichotomy x a₁ with
    | inl hLt =>
      have hStep : keepMaxFocus x (a₁ :: a₂ :: tl) = a₁ :: a₂ :: tl := keepMaxFocusLt hLt
      dsimp only [collectTopFocus]
      rw [hStep]
      match ih (a₁ :: a₂ :: tl) hSame ⟨a₁, a₂, tl, rfl⟩ with
      | Or.inl hBeat =>
        rcases hBeat with ⟨a, ha, y, hy, haLt⟩
        exact Or.inl ⟨a, ha, y, List.Mem.tail x hy, haLt⟩
      | Or.inr hTwo => exact Or.inr hTwo
    | inr hRest =>
      cases hRest with
      | inl hTie =>
        have hStep : keepMaxFocus x (a₁ :: a₂ :: tl) = x :: a₁ :: a₂ :: tl := keepMaxFocusTie hTie
        dsimp only [collectTopFocus]
        rw [hStep]
        have hSame' := keepMaxFocusPreservesSameKey x (a₁ :: a₂ :: tl) hSame
        rw [hStep] at hSame'
        match ih (x :: a₁ :: a₂ :: tl) hSame' ⟨x, a₁, a₂ :: tl, rfl⟩ with
        | Or.inl hBeat =>
          rcases hBeat with ⟨a, ha, y, hy, haLt⟩
          cases ha with
          | head =>
            have hA1Lt : a₁.ltKey y := focusLtOfSameLt (focusSameSymm hTie) haLt
            exact Or.inl ⟨a₁, List.Mem.head (a₂ :: tl), y, List.Mem.tail x hy, hA1Lt⟩
          | tail _ ha' =>
            exact Or.inl ⟨a, ha', y, List.Mem.tail x hy, haLt⟩
        | Or.inr hTwo => exact Or.inr hTwo
      | inr hGt =>
        exact Or.inl ⟨a₁, List.Mem.head (a₂ :: tl), x, List.Mem.head rest, hGt⟩

private theorem singletonSameKey {Id : Type u} {Dom : Type v} :
    ∀ (x : FocusEntry Id Dom) (a b : FocusEntry Id Dom),
      a ∈ [x] → b ∈ [x] → a.sameKey b
  | _, _, _, .head _, .head _ => ⟨rfl, rfl⟩
  | _, _, _, .tail _ h, _ => nomatch h
  | _, _, _, _, .tail _ h => nomatch h

private theorem focusLtOfLtSame {Id : Type u} {Dom : Type v}
    {a b c : FocusEntry Id Dom}
    (hab : a.ltKey b) (hbc : b.sameKey c) : a.ltKey c := by
  cases hab with
  | inl hs => exact Or.inl (hbc.1 ▸ hs)
  | inr hw => exact Or.inr ⟨hw.1.trans hbc.1, hbc.2 ▸ hw.2⟩

private theorem collectTopFocusSingletonAux {Id : Type u} {Dom : Type v}
    (rest : List (FocusEntry Id Dom)) (x e : FocusEntry Id Dom)
    (hEq : collectTopFocus rest [x] = [e])
    (hRec : (∃ p s, rest = p ++ e :: s ∧ (∀ z, z ∈ p → z.ltKey e) ∧ (∀ z, z ∈ s → z.ltKey e)) ∨
            ([x] = [e] ∧ ∀ z, z ∈ rest → z.ltKey e)) :
    ∃ p s, (x :: rest) = p ++ e :: s ∧ (∀ z, z ∈ p → z.ltKey e) ∧ (∀ z, z ∈ s → z.ltKey e) := by
  cases hRec with
  | inl hSplit =>
    rcases hSplit with ⟨p, s, hRestEq, hP, hS⟩
    have hMax := collectTopFocusNonemptyHeadMax rest [x] e [] (singletonSameKey x) hEq
    have hXLeE : x.leKey e := hMax.2 x (List.Mem.head [])
    have hXLtE : x.ltKey e := by
      cases focusKeyTrichotomy x e with
      | inl hLt => exact hLt
      | inr hOr =>
        cases hOr with
        | inl hTie =>
          have hPSub : ∀ z, z ∈ p → z.ltKey x :=
            fun z hz => focusLtOfLtSame (hP z hz) (focusSameSymm hTie)
          have hColP : collectTopFocus p [x] = [x] := collectTopFocusStaysSingleton p x hPSub
          have hColMid : collectTopFocus (p ++ e :: s) [x] =
              collectTopFocus s (keepMaxFocus e [x]) := by
            rw [collectTopFocusAppend p (e :: s) [x], hColP]
            rfl
          rw [hRestEq] at hEq
          rw [hColMid, keepMaxFocusTie (focusSameSymm hTie)] at hEq
          have hSameEX : ∀ a b, a ∈ [e, x] → b ∈ [e, x] → a.sameKey b := by
            intro a b ha hb
            have haE : a.sameKey e := by
              cases ha with
              | head => exact ⟨rfl, rfl⟩
              | tail _ ha' =>
                cases ha' with
                | head => exact hTie
                | tail _ hNil => exact nomatch hNil
            have hbE : b.sameKey e := by
              cases hb with
              | head => exact ⟨rfl, rfl⟩
              | tail _ hb' =>
                cases hb' with
                | head => exact hTie
                | tail _ hNil => exact nomatch hNil
            exact focusSameTrans haE (focusSameSymm hbE)
          cases collectTopFocusLengthGeTwo s [e, x] hSameEX ⟨e, x, [], rfl⟩ with
          | inl hBeat =>
            rcases hBeat with ⟨a, ha, y, hy, haLt⟩
            have hYLt : y.ltKey e := hS y hy
            have hALt : a.ltKey e := focusLtTrans haLt hYLt
            have hAE : a.sameKey e := by
              cases ha with
              | head => exact ⟨rfl, rfl⟩
              | tail _ ha' =>
                cases ha' with
                | head => exact hTie
                | tail _ hNil => exact nomatch hNil
            exact False.elim (focusLtReflFalse e (focusLtOfSameLt (focusSameSymm hAE) hALt))
          | inr hLen2 =>
            rcases hLen2 with ⟨c₁, c₂, ctl, hLenEq⟩
            rw [hEq] at hLenEq
            cases hLenEq
        | inr hGt => exact False.elim (focusLtReflFalse x (focusLtOfLeLt hXLeE hGt))
    exact ⟨x :: p, s, congrArg (x :: ·) hRestEq,
      fun z hz => by
        cases hz with
        | head => exact hXLtE
        | tail _ hz' => exact hP z hz',
      hS⟩
  | inr hAccEq =>
    rcases hAccEq with ⟨hXe, hRestLt⟩
    have hXe1 : x = e := (List.cons.inj hXe).1
    subst hXe1
    refine ⟨[], rest, rfl, ?_, hRestLt⟩
    intro _ hz
    cases hz

private theorem collectTopFocusSingletonDecomp {Id : Type u} {Dom : Type v}
    (xs : List (FocusEntry Id Dom)) :
    ∀ (acc : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom),
      (∀ a b, a ∈ acc → b ∈ acc → a.sameKey b) →
      collectTopFocus xs acc = [e] →
      (∃ p s, xs = p ++ e :: s ∧ (∀ x, x ∈ p → x.ltKey e) ∧ (∀ x, x ∈ s → x.ltKey e)) ∨
      (acc = [e] ∧ ∀ x, x ∈ xs → x.ltKey e) := by
  induction xs with
  | nil =>
    intro acc e _ hEq
    rw [show collectTopFocus [] acc = acc from rfl] at hEq
    exact Or.inr ⟨hEq, fun _ hx => nomatch hx⟩
  | cons x rest ih =>
    intro acc e hSame hEq
    have hSameNext := keepMaxFocusPreservesSameKey x acc hSame
    have hRec := ih (keepMaxFocus x acc) e hSameNext hEq
    cases acc with
    | nil =>
      dsimp only [keepMaxFocus] at hRec hEq
      exact Or.inl (collectTopFocusSingletonAux rest x e hEq hRec)
    | cons h0 t0 =>
      cases focusKeyTrichotomy x h0 with
      | inl hLt =>
        rw [keepMaxFocusLt hLt] at hRec
        dsimp only [collectTopFocus] at hEq
        rw [keepMaxFocusLt hLt] at hEq
        have hMax := collectTopFocusNonemptyHeadMax rest (h0 :: t0) e [] hSame hEq
        have hXLtE : x.ltKey e := focusLtOfLtLe hLt (hMax.2 h0 (List.Mem.head t0))
        cases hRec with
        | inl hSplit =>
          rcases hSplit with ⟨p, s, hRestEq, hP, hS⟩
          exact Or.inl ⟨x :: p, s, congrArg (x :: ·) hRestEq,
            fun z hz => by
              cases hz with
              | head => exact hXLtE
              | tail _ hz' => exact hP z hz',
            hS⟩
        | inr hAccEq =>
          rcases hAccEq with ⟨hAcc1, hRestLt⟩
          exact Or.inr ⟨hAcc1, fun z hz => by
            cases hz with
            | head => exact hXLtE
            | tail _ hz' => exact hRestLt z hz'⟩
      | inr hRest =>
        cases hRest with
        | inl hTie =>
          rw [keepMaxFocusTie hTie] at hRec
          dsimp only [collectTopFocus] at hEq
          rw [keepMaxFocusTie hTie] at hEq
          cases hRec with
          | inl hSplit =>
            rcases hSplit with ⟨p, s, hRestEq, hP, hS⟩
            have hSameTie := keepMaxFocusPreservesSameKey x (h0 :: t0) hSame
            rw [keepMaxFocusTie hTie] at hSameTie
            have hXLtE : x.ltKey e := by
              cases collectTopFocusLengthGeTwo rest (x :: h0 :: t0) hSameTie ⟨x, h0, t0, rfl⟩ with
              | inl hBeat =>
                rcases hBeat with ⟨a, ha, y, hy, haLt⟩
                have hXA : x.sameKey a := hSameTie x a (List.Mem.head (h0 :: t0)) ha
                have hXY : x.ltKey y := focusLtOfSameLt hXA haLt
                have hMax := collectTopFocusNonemptyHeadMax rest (x :: h0 :: t0) e [] hSameTie hEq
                exact focusLtOfLtLe hXY (hMax.1 y hy)
              | inr hLen2 =>
                rcases hLen2 with ⟨c₁, c₂, ctl, hLenEq⟩
                rw [hEq] at hLenEq
                cases hLenEq
            exact Or.inl ⟨x :: p, s, congrArg (x :: ·) hRestEq,
              fun z hz => by
                cases hz with
                | head => exact hXLtE
                | tail _ hz' => exact hP z hz',
              hS⟩
          | inr hAccEq =>
            cases hAccEq.1
        | inr hGt =>
          dsimp only [collectTopFocus] at hEq
          rw [keepMaxFocusGt hGt] at hRec hEq
          exact Or.inl (collectTopFocusSingletonAux rest x e hEq hRec)

/-- **Unique Focus Resolution Characterization (`focusResolveUniqueIff`, `0` axioms):**
`resolveFocus` binds `.unique e` iff `e` is the unique strict `(scopeDepth, weight)` maximum
among matching candidates in `entries`. -/
theorem focusResolveUniqueIff {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool)
    (entries : List (FocusEntry Id Dom)) (e : FocusEntry Id Dom) :
    resolveFocus matchesHint entries = .unique e ↔
      UniqueMaxFocus (filterFocus matchesHint entries) e := by
  constructor
  · intro hRes
    unfold resolveFocus at hRes
    cases hCol : collectTopFocus (filterFocus matchesHint entries) [] with
    | nil => rw [hCol] at hRes; cases hRes
    | cons c cs =>
      cases cs with
      | nil =>
        rw [hCol] at hRes
        cases hRes
        have hDecomp := collectTopFocusSingletonDecomp
          (filterFocus matchesHint entries) [] e (fun _ _ ha _ => by cases ha) hCol
        cases hDecomp with
        | inl hUnique => exact hUnique
        | inr hAcc => cases hAcc.1
      | cons c₂ cs₂ => rw [hCol] at hRes; cases hRes
  · rintro ⟨p, s, hEq, hP, hS⟩
    unfold resolveFocus
    have hColP : ∀ y, y ∈ collectTopFocus p [] → y.ltKey e :=
      keepMaxFocusAllLtPreserves p e hP [] (fun _ h => nomatch h)
    have hKeepE : keepMaxFocus e (collectTopFocus p []) = [e] :=
      keepMaxFocusBeatBy e (collectTopFocus p []) hColP
    have hColAll : collectTopFocus (p ++ e :: s) [] = [e] := by
      rw [collectTopFocusAppend p (e :: s) []]
      dsimp only [collectTopFocus]
      rw [hKeepE]
      exact collectTopFocusStaysSingleton s e hS
    rw [hEq, hColAll]

private theorem appendTripleAssoc {α : Type u} :
    ∀ (p : List α) (e₁ : α) (m t : List α),
      (p ++ e₁ :: m) ++ t = p ++ (e₁ :: (m ++ t))
  | [], _, _, _ => rfl
  | hd :: tl, e₁, m, t => congrArg (hd :: ·) (appendTripleAssoc tl e₁ m t)

/-- **Equal-Weight Focus Tie Emits `缺` (`focusResolveAmbiguousEmitsQue`, `0` axioms):**
Whenever two matching entries `e₁` and `e₂` tie at the maximal `(scopeDepth, weight)` key,
`resolveFocus` never guesses via introduction order: it returns `.ambiguous` and emits
`TriVerdict.openLocus` (`缺`). -/
theorem focusResolveAmbiguousEmitsQue {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool)
    (entries : List (FocusEntry Id Dom))
    (p m s : List (FocusEntry Id Dom))
    (e₁ e₂ : FocusEntry Id Dom)
    (hFilter : filterFocus matchesHint entries = p ++ e₁ :: m ++ e₂ :: s)
    (hTie : e₁.sameKey e₂)
    (hMaxP : ∀ x, x ∈ p → x.ltKey e₁)
    (hMaxM : ∀ x, x ∈ m → x.leKey e₁)
    (hMaxS : ∀ x, x ∈ s → x.leKey e₁) :
    ∃ cands : List (FocusEntry Id Dom),
      resolveFocus matchesHint entries = .ambiguous cands ∧
      (resolveFocus matchesHint entries).toTriVerdict = .openLocus := by
  have hColP : ∀ y, y ∈ collectTopFocus p [] → y.ltKey e₁ :=
    keepMaxFocusAllLtPreserves p e₁ hMaxP [] (fun _ h => nomatch h)
  have hKeepE1 : keepMaxFocus e₁ (collectTopFocus p []) = [e₁] :=
    keepMaxFocusBeatBy e₁ (collectTopFocus p []) hColP
  have hMidPres : ∀ (xs : List (FocusEntry Id Dom)) (acc : List (FocusEntry Id Dom)),
      (∀ x, x ∈ xs → x.leKey e₁) →
      (∀ a, a ∈ acc → a.sameKey e₁) →
      (∃ hd tl, acc = hd :: tl) →
      (∀ a, a ∈ collectTopFocus xs acc → a.sameKey e₁) ∧
      (∃ hd tl, collectTopFocus xs acc = hd :: tl) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hSame hNE
      exact ⟨hSame, hNE⟩
    | cons x rest ih =>
      intro acc hLe hSame hNE
      rcases hNE with ⟨hd, tl, hAccEq⟩
      subst hAccEq
      have hXLe : x.leKey e₁ := hLe x (List.Mem.head rest)
      have hHdSame : hd.sameKey e₁ := hSame hd (List.Mem.head tl)
      have hNotGt : ¬ hd.ltKey x := fun hGt =>
        focusLtReflFalse e₁ (focusLtOfSameLt (focusSameSymm hHdSame) (focusLtOfLtLe hGt hXLe))
      cases focusKeyTrichotomy x hd with
      | inl hLt =>
        dsimp only [collectTopFocus]
        rw [keepMaxFocusLt hLt]
        exact ih (hd :: tl) (fun z hz => hLe z (List.Mem.tail x hz)) hSame ⟨hd, tl, rfl⟩
      | inr hOr =>
        cases hOr with
        | inl hTieXHd =>
          dsimp only [collectTopFocus]
          rw [keepMaxFocusTie hTieXHd]
          have hSame' : ∀ a, a ∈ x :: hd :: tl → a.sameKey e₁ := by
            intro a ha
            cases ha with
            | head => exact focusSameTrans hTieXHd hHdSame
            | tail _ ha' => exact hSame a ha'
          exact ih (x :: hd :: tl) (fun z hz => hLe z (List.Mem.tail x hz)) hSame' ⟨x, hd :: tl, rfl⟩
        | inr hGt => exact False.elim (hNotGt hGt)
  have hMRes := hMidPres m [e₁] hMaxM (fun a ha => by
    cases ha with
    | head => exact ⟨rfl, rfl⟩
    | tail _ h => exact nomatch h) ⟨e₁, [], rfl⟩
  rcases hMRes with ⟨hSameM, hdM, tlM, hEqM⟩
  have hHdSameE1 : hdM.sameKey e₁ := hSameM hdM (hEqM ▸ List.Mem.head tlM)
  have hE2SameHd : e₂.sameKey hdM := focusSameTrans (focusSameSymm hTie) (focusSameSymm hHdSameE1)
  have hAfterE2 : keepMaxFocus e₂ (hdM :: tlM) = e₂ :: hdM :: tlM := keepMaxFocusTie hE2SameHd
  have hSameAfterE2 : ∀ a b, a ∈ e₂ :: hdM :: tlM → b ∈ e₂ :: hdM :: tlM → a.sameKey b := by
    intro a b ha hb
    have hAE1 : a.sameKey e₁ := by
      cases ha with
      | head => exact focusSameSymm hTie
      | tail _ ha' => exact hSameM a (hEqM ▸ ha')
    have hBE1 : b.sameKey e₁ := by
      cases hb with
      | head => exact focusSameSymm hTie
      | tail _ hb' => exact hSameM b (hEqM ▸ hb')
    exact focusSameTrans hAE1 (focusSameSymm hBE1)
  have hNoBeatS : ¬ ∃ a ∈ e₂ :: hdM :: tlM, ∃ x, x ∈ s ∧ a.ltKey x := by
    rintro ⟨a, ha, x, hx, haLt⟩
    have hAE1 : a.sameKey e₁ := by
      cases ha with
      | head => exact focusSameSymm hTie
      | tail _ ha' => exact hSameM a (hEqM ▸ ha')
    exact focusLtReflFalse e₁ (focusLtOfLtLe (focusLtOfSameLt (focusSameSymm hAE1) haLt) (hMaxS x hx))
  cases collectTopFocusLengthGeTwo s (e₂ :: hdM :: tlM) hSameAfterE2 ⟨e₂, hdM, tlM, rfl⟩ with
  | inl hBeat => exact False.elim (hNoBeatS hBeat)
  | inr hTwo =>
    rcases hTwo with ⟨c₁, c₂, ctl, hColS⟩
    have hColFull : collectTopFocus (filterFocus matchesHint entries) [] = c₁ :: c₂ :: ctl := by
      rw [hFilter, appendTripleAssoc p e₁ m (e₂ :: s)]
      rw [collectTopFocusAppend p (e₁ :: (m ++ e₂ :: s)) []]
      dsimp only [collectTopFocus]
      rw [hKeepE1, collectTopFocusAppend m (e₂ :: s) [e₁], hEqM]
      dsimp only [collectTopFocus]
      rw [hAfterE2]
      exact hColS
    refine ⟨c₁ :: c₂ :: ctl, ?_, ?_⟩
    · unfold resolveFocus
      rw [hColFull]
    · unfold resolveFocus
      rw [hColFull]
      rfl

/-- **`所` Patient Image Domain (`suoPatientImage`):**
Adjoint transpose transforming relation `V : Agent → Patient → Prop` to its patient image `Im(V)`. -/
def suoPatientImage {Agent : Type u} {Patient : Type v} (V : Agent → Patient → Prop) : Patient → Prop :=
  fun y => ∃ x : Agent, V x y

/-- **Adjoint Transpose Equivalence for `所` (`suoAdjointPatientImageIff`, `0` axioms):**
Every patient predicate `Q` holds on the `所`-transposed image domain `Im(V)` iff `V` factors
through `Q` across all agents (`Σ_π ⊣ π*`). -/
theorem suoAdjointPatientImageIff {Agent : Type u} {Patient : Type v}
    (V : Agent → Patient → Prop) (Q : Patient → Prop) :
    (∀ y : Patient, suoPatientImage V y → Q y) ↔ (∀ (x : Agent) (y : Patient), V x y → Q y) :=
  ⟨fun hIm x y hV => hIm y ⟨x, hV⟩,
   fun hAll y ⟨x, hV⟩ => hAll x y hV⟩

/-- **`者` Subset Compression Carrier (`ZheCarrier`):**
Constructive sigma subtype condensing predicate fiber `P : X → Prop` into a new carrier. -/
structure ZheCarrier (X : Type u) (P : X → Prop) where
  val : X
  sat : P val

/-- **Universal Property & Anti-Monotone Refinement of `者` (`zheCompressFiberUniversal`, `0` axioms):**
1. Canonical projection `c ↦ c.val` surjects onto `{ x : X | P x }`;
2. A map `f` out of `ZheCarrier X P` agrees with a given dependent `g` on every carrier element iff
   it agrees with `g` at every `x` with a proof of `P x`;
3. Adding `P` to any base `PrecondFiber X` refines it (`base.and P ⊑ base`), not always strictly. -/
theorem zheCompressFiberUniversal {X : Type u} {Y : Type v}
    (base : PrecondFiber X) (P : X → Prop)
    (f : ZheCarrier X P → Y) (g : (x : X) → P x → Y) :
    (∀ c : ZheCarrier X P, P c.val) ∧
    (∀ x : X, P x → ∃ c : ZheCarrier X P, c.val = x) ∧
    ((∀ c : ZheCarrier X P, f c = g c.val c.sat) ↔
      ∀ (x : X) (hx : P x), f ⟨x, hx⟩ = g x hx) ∧
    (base.and ⟨P⟩).refines base :=
  ⟨fun c => c.sat,
   fun x hx => ⟨⟨x, hx⟩, rfl⟩,
   ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩,
   precondFiberAddConstraintRefines base ⟨P⟩⟩

/-- **`使`/`令` Causative Lift (`causativeLiftDo`):**
Lifts a target channel and surgical mechanism into `SurgicalIntervention.doStep`. -/
def causativeLiftDo {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (target : Idx) (liftMech : Mech) : S → S :=
  doStep M sys target liftMech

/-- **`使`/`令` on a Write-Isolated System (`causativeLiftOnIsolatedSystem`, `0` axioms):**
Premises: the mechanism `liftMech` is admitted (`hInI`), it enforces `effectPred` on `target`
(`hEnforces`), and the system is write-isolated (`hIso`). Then `effectPred` holds on `target` after
the lift, which is `hEnforces` itself, and every channel `j` outside its scope
(`¬ CausalScope target j`) reads as it does under passive evolution. -/
theorem causativeLiftOnIsolatedSystem
    {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (target : Idx) (liftMech : Mech) (effectPred : Val target → Prop)
    (hIso : ModularWriteIsolated M sys CausalScope I)
    (hInI : I target liftMech)
    (hEnforces : ∀ s : S, effectPred (M.channel target (doStep M sys target liftMech s))) :
    (∀ s : S, effectPred (M.channel target (causativeLiftDo M sys target liftMech s))) ∧
    (∀ (j : Idx) (s : S), ¬ CausalScope target j →
      M.channel j (causativeLiftDo M sys target liftMech s) = M.channel j (passiveStep M sys s)) :=
  ⟨hEnforces, fun j s hOut => hIso.2 target liftMech j s hInI hOut⟩

/-- **`以`/`于` Mediator Binding & Carrier Anchor Restoration (`yiBindMediatorRestoresComp`, `0` axioms):**
Given a map `med` (`以`) that sends `im₁` into `dom₂` (`hLift`) and keeps `anchor` (`于`) fixed on
`im₁` (`hAnchor`), both hold at any single `s` in `im₁`. -/
theorem yiBindMediatorRestoresComp {I : Type u} {Anchor : Type v}
    {im₁ dom₂ : I → Prop}
    (med : I → I) (hLift : ∀ s : I, im₁ s → dom₂ (med s))
    (anchor : I → Anchor) (hAnchor : ∀ s : I, im₁ s → anchor (med s) = anchor s)
    (s : I) (hIn : im₁ s) :
    dom₂ (med s) ∧ anchor (med s) = anchor s :=
  ⟨missingMediatorRestoresComp med hLift s hIn, hAnchor s hIn⟩

end Dao.Core.WenSemantics.FocusCombinators
