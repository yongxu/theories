import OrderBasis
import OrderedReceipt

set_option autoImplicit false

/-!
Online summary of an unordered, deduplicated set of received messages, updated
one message at a time before any candidate action is proposed.

`Store.word` is the representation of finite received-message sets; actual
execution starts from the empty-set word and folds `Store.push`.
`Merges J` characterizes the exact equivalence relation forced on every `Store`
that respects a designer's requested merges `J`.
-/

namespace Intrinsic.Repair.Receipt

universe u

variable {M V : Type u}

/-- Online memory updating a state `V` by one received message `M` at a time,
represented on finite message sets via `word`. -/
structure Store (M V : Type u) where
  word : (M → Prop) → V
  push : V → M → V
  update : ∀ X m, FinitePred X → word (add X m) = push (word X) m

/-- A store respects a requested merge relation `J` when `word` identifies every
pair in `J`. -/
def Respects (mem : Store M V) (J : (M → Prop) → (M → Prop) → Prop) : Prop :=
  ∀ X Y, J X Y → mem.word X = mem.word Y

/-- Smallest equivalence relation containing `J` and closed under receiving any
further message `m` on finite histories. -/
inductive Merges (J : (M → Prop) → (M → Prop) → Prop) : (M → Prop) → (M → Prop) → Prop
  | same (X) : Merges J X X
  | requested {X Y} : J X Y → Merges J X Y
  | rev {X Y} : Merges J X Y → Merges J Y X
  | chain {X Y Z} : Merges J X Y → Merges J Y Z → Merges J X Z
  | later {X Y} : Merges J X Y → FinitePred X → FinitePred Y → ∀ m, Merges J (add X m) (add Y m)

variable {J : (M → Prop) → (M → Prop) → Prop}

/-- Adding a single message preserves finiteness of a predicate. -/
theorem finite_add {X : M → Prop} (h : FinitePred X) (m : M) : FinitePred (add X m) := by
  rcases h with ⟨xs, hxs⟩
  refine ⟨m :: xs, fun x hx => ?_⟩
  cases hx with
  | inl hxX => exact List.Mem.tail m (hxs x hxX)
  | inr hmx =>
    cases hmx
    exact List.Mem.head xs

/-- Every store respecting `J` must identify every pair in `Merges J`. -/
theorem Respects.forced {mem : Store M V} (h : Respects mem J) {X Y : M → Prop}
    (g : Merges J X Y) : mem.word X = mem.word Y := by
  induction g with
  | same => rfl
  | requested hJ => exact h _ _ hJ
  | rev _ ih => exact ih.symm
  | chain _ _ ih1 ih2 => exact ih1.trans ih2
  | later _ hX hY m ih =>
    rw [mem.update _ m hX, mem.update _ m hY, ih]

/-- Universal quotient store identifying exactly the pairs in `Merges J`. -/
def quotientStore (J : (M → Prop) → (M → Prop) → Prop) : Store M ((M → Prop) → Prop) where
  word := Merges J
  push := fun c m Z => ∃ U, c U ∧ FinitePred U ∧ Merges J (add U m) Z
  update := by
    intro X m hX
    funext Z
    apply propext
    constructor
    · intro h
      exact ⟨X, Merges.same X, hX, h⟩
    · intro ⟨U, hXU, hU, hUZ⟩
      exact Merges.chain (Merges.later hXU hX hU m) hUZ

/-- The quotient store identifies `X` and `Y` if and only if `Merges J X Y`. -/
theorem quotient_iff (J : (M → Prop) → (M → Prop) → Prop) (X Y : M → Prop) :
    (quotientStore J).word X = (quotientStore J).word Y ↔ Merges J X Y := by
  constructor
  · intro h
    exact Eq.mpr (congrFun h Y) (Merges.same Y)
  · intro h
    funext Z
    apply propext
    exact ⟨fun hXZ => Merges.chain (Merges.rev h) hXZ,
           fun hYZ => Merges.chain h hYZ⟩

/-- The quotient store respects `J`. -/
theorem quotient_respects (J : (M → Prop) → (M → Prop) → Prop) :
    Respects (quotientStore J) J :=
  fun X Y hJ => (quotient_iff J X Y).mpr (Merges.requested hJ)

private theorem fold_from (mem : Store M V) (ms : List M) :
    ∀ U : M → Prop, FinitePred U →
      ms.foldl mem.push (mem.word U) = mem.word (fun m => U m ∨ m ∈ ms) := by
  induction ms with
  | nil =>
    intro U _
    change mem.word U = mem.word (fun m => U m ∨ m ∈ ([] : List M))
    apply congrArg mem.word
    funext m
    exact propext ⟨Or.inl, fun h => match h with
      | Or.inl hU => hU
      | Or.inr hm => nomatch hm⟩
  | cons a tl ih =>
    intro U hU
    change tl.foldl mem.push (mem.push (mem.word U) a) = mem.word (fun m => U m ∨ m ∈ a :: tl)
    rw [← mem.update U a hU, ih (add U a) (finite_add hU a)]
    apply congrArg mem.word
    funext m
    apply propext
    constructor
    · intro h
      cases h with
      | inl hadd =>
        cases hadd with
        | inl hUm => exact Or.inl hUm
        | inr ham =>
          cases ham
          exact Or.inr (List.Mem.head tl)
      | inr htl => exact Or.inr (List.Mem.tail a htl)
    · intro h
      cases h with
      | inl hUm => exact Or.inl (Or.inl hUm)
      | inr hmem =>
        cases hmem with
        | head => exact Or.inl (Or.inr rfl)
        | tail _ htl => exact Or.inr htl

/-- Folding `push` from the empty-set word computes the word of the received message set. -/
theorem Store.folds (mem : Store M V) (ms : List M) :
    ms.foldl mem.push (mem.word (fun _ => False)) = mem.word (fun m => m ∈ ms) := by
  have hEmpty : FinitePred (fun _ : M => False) := ⟨[], fun _ h => False.elim h⟩
  rw [fold_from mem ms (fun _ => False) hEmpty]
  apply congrArg mem.word
  funext m
  exact propext ⟨fun h => match h with
    | Or.inl hf => False.elim hf
    | Or.inr hm => hm,
    Or.inr⟩

end Intrinsic.Repair.Receipt
