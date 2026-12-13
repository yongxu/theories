import WenBridges.ExactSummaryIffFibers
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Which distinctions survive a change of permissions?  An event is supported
by a set of names.  The reader chooses an allowed deletion after the report
was written and asks whether any support remains.  Names may denote sources
or distinct rules.  The histories need not realize all sets of names.
-/

namespace Revocable

open Dao.Core.Observation Finset
open WenBridges.ExactSummaryIffFibers (daoFromWen)

variable {I S M : Type} [Fintype I]

/-- Permission to remove a group includes permission to remove any subgroup. -/
def Down (allowed : Finset I → Prop) : Prop :=
  ∀ ⦃a b⦄, a ⊆ b → allowed b → allowed a

def survives (allowed : Finset I → Prop) (active : S → Finset I)
    (d : Subtype allowed) (s : S) : Prop := ¬ active s ⊆ d.val

/-- If no permitted loss can remove every support, answer yes to every
query. The full set is a representative of this case. -/
def key (allowed : Finset I → Prop) [DecidablePred allowed] (a : Finset I) :=
  if allowed a then a else univ

variable {L : Finset I → Prop} [DecidablePred L]

/-- Intersect all permitted losses which cover a. An empty family has
intersection univ. This also handles permissions to withdraw only in blocs. -/
noncomputable def closure (allowed : Finset I → Prop) (a : Finset I) : Finset I := by
  classical
  exact univ.filter fun i => ∀ d : Subtype allowed, a ⊆ d.val → i ∈ d.val

theorem memClosure {allowed : Finset I → Prop} {a : Finset I} {i : I} :
    i ∈ closure allowed a ↔ ∀ d : Subtype allowed, a ⊆ d.val → i ∈ d.val := by
  simp [closure]

theorem project {allowed : Finset I → Prop} (a : Finset I) (d : Subtype allowed) :
    closure allowed a ⊆ d.val ↔ a ⊆ d.val := by
  constructor
  · exact fun h _ mem => h (memClosure.mpr (fun _ sub => sub mem))
  · exact fun sub _ mem => memClosure.mp mem d sub

theorem closureIff (allowed : Finset I → Prop) (a b : Finset I) :
    closure allowed a = closure allowed b ↔
      ∀ d : Subtype allowed, (¬ a ⊆ d.val) ↔ (¬ b ⊆ d.val) := by
  constructor
  · intro h d
    rw [← project a d, h, project b d]
  · intro same
    ext i
    rw [memClosure, memClosure]
    exact forall_congr' fun d => imp_congr (not_iff_not.mp (same d)) Iff.rfl

theorem arbitrary (allowed : Finset I → Prop) (active : S → Finset I) (say : S → M) :
    ExactSummary (survives allowed active) say ↔
      ∀ x y, say x = say y → closure allowed (active x) = closure allowed (active y) := by
  refine (daoFromWen _ _ _ _ say).trans ?_
  exact ⟨fun h x y e => (closureIff _ _ _).mpr (h x y e),
         fun h x y e => (closureIff _ _ _).mp (h x y e)⟩

/-- In the nonconstant case the active set itself is a permitted test. -/
theorem asKey (down : Down L) (a : Finset I) : closure L a = key L a := by
  ext i
  rw [memClosure]
  unfold key
  split
  next ha =>
    exact ⟨fun h => h ⟨a, ha⟩ (Subset.refl _), fun h _ sub => sub h⟩
  next no =>
    exact ⟨fun _ => mem_univ _, fun _ d sub => (no (down sub d.property)).elim⟩

theorem keyIff (down : Down L) (a b : Finset I) :
    key L a = key L b ↔ ∀ d : Subtype L, (¬ a ⊆ d.val) ↔ (¬ b ⊆ d.val) := by
  rw [← asKey down, ← asKey down, closureIff]

theorem messageIff (down : Down L) (active : S → Finset I) (say : S → M) :
    ExactSummary (survives L active) say ↔
      ∀ x y, say x = say y → key L (active x) = key L (active y) := by
  simpa only [asKey down] using arbitrary L active say

def joint (d : Finset (Fin 3)) := d = ∅ ∨ d = {0,1}

instance : DecidablePred joint :=
  fun d => inferInstanceAs (Decidable (d = ∅ ∨ d = {0,1}))

/-- Only 0 and 1 may withdraw jointly. Neither singleton {0} nor {2}
can be withdrawn by itself, yet the joint notice separates them. -/
theorem jointOnly :
    ¬ Down joint ∧ key joint {0} = key joint {2} ∧
      ∃ d : Subtype joint, ({0} : Finset (Fin 3)) ⊆ d.val ∧
                          ¬ ({2} : Finset (Fin 3)) ⊆ d.val := by
  refine ⟨?_, by decide, ⟨{0,1}, Or.inr rfl⟩, by decide, by decide⟩
  intro closed
  exact (by decide : ¬ joint {0}) (closed (b := {0,1}) (by decide) (Or.inr rfl))

/-- Convert an exact, attained partition into a sharp alphabet bound.
The decoder is the one from ExactSummary. No code-length model is assumed. -/
theorem alphabet {Q C : Type} [Fintype Q] [Fintype M] (live : C → S → Prop)
    (code : S → Q) (onto : Function.Surjective code)
    (spec : ∀ say : S → M, ExactSummary live say ↔
      ∀ x y, say x = say y → code x = code y) :
    (∃ say : S → M, ExactSummary live say) ↔ Fintype.card Q ≤ Fintype.card M := by
  constructor
  · rintro ⟨say, works⟩
    refine Fintype.card_le_of_injective (fun x => say (Function.surjInv onto x)) ?_
    intro x y eq
    simpa only [Function.surjInv_eq] using (spec say).mp works _ _ eq
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨fun x => f (code x), (spec _).mpr (fun _ _ e => f.injective e)⟩

def within (k : ℕ) (a : Finset I) : Prop := a.card ≤ k

instance (k : ℕ) : DecidablePred (within (I := I) k) :=
  fun a => inferInstanceAs (Decidable (a.card ≤ k))

omit [Fintype I] in
theorem smaller (k : ℕ) : Down (within (I := I) k) :=
  fun _ _ sub h => (card_le_card sub).trans h

variable [DecidableEq I]

def classes (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) : Finset (Finset I) :=
  insert univ ((range (k+1)).biUnion fun i => powersetCard i univ)

theorem memClasses (k : ℕ) (a : Finset I) :
    a ∈ classes I k ↔ a = univ ∨ a.card ≤ k := by
  simp [classes, mem_powersetCard, Nat.lt_succ_iff]

theorem keyMem (k : ℕ) (a : Finset I) : key (within k) a ∈ classes I k := by
  rw [memClasses]
  unfold key
  split
  · exact Or.inr (by assumption)
  · exact Or.inl rfl

theorem fixed {k : ℕ} {a : Finset I} (h : a ∈ classes I k) : key (within k) a = a := by
  rcases (memClasses k a).mp h with rfl | small
  · simp [key]
  · exact if_pos small

def count (n k : ℕ) := if k < n then (∑ i ∈ range (k+1), n.choose i) + 1 else 2^n

theorem classesCard (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) :
    (classes I k).card = count (Fintype.card I) k := by
  unfold count
  split
  next lt =>
    let s := (univ : Finset I)
    have neq : s ∉ (range (k+1)).biUnion (fun i => powersetCard i s) := by
      simp [s, mem_powersetCard, Nat.lt_succ_iff, Nat.not_le.mpr lt]
    unfold classes
    rw [card_insert_of_notMem neq,
      card_biUnion (s.pairwise_disjoint_powersetCard.set_pairwise _)]
    simp [card_powersetCard, s]
  next ge =>
    have all : classes I k = univ := by
      ext a
      exact iff_of_true ((memClasses k a).mpr (Or.inr
        ((card_le_univ a).trans (le_of_not_gt ge)))) (mem_univ _)
    rw [all, card_univ, Fintype.card_finset]

/-- Restrict to events already known to have triggered at least one rule. -/
def fired (I : Type) := {a : Finset I // a.Nonempty}

def receipt (k : ℕ) (x : fired I) : ↥((classes I k).erase ∅) :=
  ⟨key (within k) x.val, mem_erase.mpr ⟨by
    have sub : x.val ⊆ key (within k) x.val := by
      unfold key
      split
      · exact Subset.refl _
      · exact subset_univ _
    exact nonempty_iff_ne_empty.mp (x.property.mono sub), keyMem k _⟩⟩

theorem price (k : ℕ) (M : Type) [Fintype M] :
    (∃ say : fired I → M, ExactSummary (survives (within k) Subtype.val) say) ↔
      count (Fintype.card I) k - 1 ≤ Fintype.card M := by
  have all : Function.Surjective (receipt (I := I) k) := by
    intro x
    obtain ⟨ne, mem⟩ := mem_erase.mp x.property
    exact ⟨⟨x.val, nonempty_iff_ne_empty.mpr ne⟩, Subtype.ext (fixed mem)⟩
  have empty : ∅ ∈ classes I k := (memClasses _ _).mpr (Or.inr (by simp))
  rw [← classesCard I, ← card_erase_of_mem empty, ← Fintype.card_coe]
  refine alphabet _ _ all (fun say => ?_)
  refine (messageIff (smaller k) (fun x : fired I => x.val) say).trans ?_
  exact ⟨fun h x y eq => Subtype.ext (h x y eq),
         fun h x y eq => congrArg Subtype.val (h x y eq)⟩

theorem one (n : ℕ) (h : 2 ≤ n) : count n 1 - 1 = n + 1 := by
  simp [count, show 1 < n by omega, sum_range_succ, Nat.add_comm]

theorem any (n : ℕ) : count n n - 1 = 2^n - 1 := by simp [count]

#print axioms arbitrary
#print axioms keyIff
#print axioms messageIff
#print axioms jointOnly
#print axioms price
#print axioms one
#print axioms any

end Revocable
