import Revocable
import ShockFromWen

/-!
The two local trajectories have different responses to a common cut.
All copies using one named support fail together. How much must a report
preserve if a partner may join before up to k supports go down?
-/

namespace NamedSources

open Finset Revocable Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

abbrev Population (I : Type) := Bool → Finset I

variable {I M : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def together (k : ℕ) (partner x : Population I) : Prop :=
  ∀ (c : Bool) (d : Subtype (within (I := I) k)), ∃ b : Bool,
    TwoSeeds.persists b c ∧ ¬ (x b ∪ partner b) ⊆ d.val

omit [Fintype I] in
theorem readsCut (k : ℕ) (z x : Population I) :
    together k z x ↔ ∀ (c : Bool) (d : Subtype (within (I := I) k)),
      (¬ x c ⊆ d.val) ∨ (¬ z c ⊆ d.val) := by
  constructor
  · intro h c d
    obtain ⟨b, alive, left⟩ := h c d
    have eq := (TwoSeeds.survivesIff b c).mp alive
    subst b
    simpa only [union_subset_iff, not_and_or] using left
  · intro h c d
    refine ⟨c, (TwoSeeds.survivesIff c c).mpr rfl, ?_⟩
    simpa only [union_subset_iff, not_and_or] using h c d

/-- The partner fails at exactly one maximal loss and one common cut. -/
def tester (c : Bool) (z : Finset I) : Population I :=
  fun b => if b = c then z else univ

theorem testMax (lt : k < Fintype.card I) (x : Population I)
    (c : Bool) (z : Finset I) (size : z.card = k) :
    together k (tester c z) x ↔ ¬ x c ⊆ z := by
  rw [readsCut]
  constructor
  · intro h
    exact (h c ⟨z, size.le⟩).resolve_right (by simp [tester])
  · intro no b d
    have hd : d.val.card ≤ k := d.property
    by_cases eq : b = c
    · subst b
      by_cases sub : z ⊆ d.val
      · have same := eq_of_subset_of_card_le sub (hd.trans size.ge)
        exact Or.inl (fun h => no (same.symm ▸ h))
      · exact Or.inr (by simpa [tester] using sub)
    · right
      simp only [tester, if_neg eq]
      intro sub
      have h := (card_le_card sub).trans hd
      exact lt.not_ge (by simpa using h)

/-- If a smaller loss separates, enlarge it to k names while sparing a
witness. This is the step that uses the complete menu of partners. -/
private theorem transfer (lt : k < Fintype.card I) (x y : Population I)
    (same : ∀ z, together k z x → together k z y)
    (c : Bool) (d : Subtype (within (I := I) k)) :
    (¬ x c ⊆ d.val) → ¬ y c ⊆ d.val := by
  intro first sub
  obtain ⟨p, inX, out⟩ := not_subset.mp first
  have short : k ≤ ((univ : Finset I).erase p).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  have inside : d.val ⊆ univ.erase p := by
    intro q h
    exact mem_erase.mpr ⟨fun e => out (e ▸ h), mem_univ _⟩
  obtain ⟨z, low, high, size⟩ := exists_subsuperset_card_eq inside d.property short
  have hit : ¬ x c ⊆ z := fun h => (mem_erase.mp (high (h inX))).1 rfl
  exact (testMax lt y c z size).mp (same _ ((testMax lt x c z size).mpr hit))
    (sub.trans low)

theorem context (lt : k < Fintype.card I) (x y : Population I) :
    ContextEq (together k) x y ↔ ∀ c, key (within k) (x c) = key (within k) (y c) := by
  constructor
  · intro h c
    exact (keyIff (smaller k) _ _).mpr fun d =>
      ⟨transfer lt x y (fun z => (h z).mp) c d,
       transfer lt y x (fun z => (h z).mpr) c d⟩
  · intro same z
    rw [readsCut, readsCut]
    exact forall_congr' fun c => forall_congr' fun d =>
      or_congr ((keyIff (smaller k) _ _).mp (same c) d) Iff.rfl

/-- Both profiles are attained independently, even if they share names. -/
def pack (k : ℕ) (x : Population I) : ↥(classes I k) × ↥(classes I k) :=
  (⟨_, keyMem k (x false)⟩, ⟨_, keyMem k (x true)⟩)

theorem report (lt : k < Fintype.card I) (say : Population I → M) :
    ExactSummary (together k) say ↔ ∀ x y, say x = say y → pack k x = pack k y := by
  refine (daoFromWen _ _ _ _ say).trans ?_
  constructor
  · intro h x y e
    have same := (context lt x y).mp (h x y e)
    exact Prod.ext (Subtype.ext (same false)) (Subtype.ext (same true))
  · intro h x y e
    apply (context lt x y).mpr
    have eq := h x y e
    intro c
    cases c
    · exact congrArg (fun p => p.1.val) eq
    · exact congrArg (fun p => p.2.val) eq

theorem price (lt : k < Fintype.card I) (M : Type) [Fintype M] :
    (∃ say : Population I → M, ExactSummary (together k) say) ↔
       (count (Fintype.card I) k)^2 ≤ Fintype.card M := by
  have all : Function.Surjective (pack (I := I) k) := by
    rintro ⟨a, b⟩
    exact ⟨fun c => if c then b.val else a.val,
      Prod.ext (Subtype.ext (fixed a.property)) (Subtype.ext (fixed b.property))⟩
  rw [alphabet _ _ all (report lt), Fintype.card_prod, Fintype.card_coe,
      classesCard, pow_two]

/-- Compare the existing list model on its original events. -/
def names (g : ShockFromWen.Group I) : Population I :=
  fun b => univ.filter fun i => (b, i) ∈ g

theorem originalEvent (g : ShockFromWen.Group I) (c : Bool) (i : I) :
    ShockFromWen.covers g (c,i) ↔ ¬ names g c ⊆ {i} := by
  constructor
  · rintro ⟨⟨b, j⟩, mem, alive, ne⟩ sub
    have eq : b = c := (TwoSeeds.survivesIff _ _).mp alive
    subst b
    exact ne (mem_singleton.mp (sub (mem_filter.mpr ⟨mem_univ j, mem⟩)))
  · intro h
    obtain ⟨j, mem, out⟩ := not_subset.mp h
    exact ⟨(c, j), (mem_filter.mp mem).2, (TwoSeeds.survivesIff _ _).mpr rfl,
      fun e => out (mem_singleton.mpr e)⟩

/-- Recover the old single-loss guarantee for the same partner and list,
including the extra case of no loss on the right. -/
theorem single [Nonempty I] (g z : ShockFromWen.Group I) :
    ShockFromWen.safeAfter z g ↔ together 1 (names z) (names g) := by
  rw [readsCut]
  have one (c : Bool) (i : I) :
      ShockFromWen.covers (g ++ z) (c,i) ↔
      (¬ names g c ⊆ {i}) ∨ (¬ names z c ⊆ {i}) := by
    rw [ShockFromWen.combine, originalEvent, originalEvent]
  constructor
  · intro all c d
    have lo : d.val.card ≤ 1 := d.property
    have hi : 1 ≤ (univ : Finset I).card := by simpa using Fintype.card_pos (α := I)
    obtain ⟨s, sub, _, eq⟩ := exists_subsuperset_card_eq (subset_univ _) lo hi
    obtain ⟨i, rfl⟩ := card_eq_one.mp eq
    exact ((one c i).mp (all _)).imp
      (fun no h => no (h.trans sub)) (fun no h => no (h.trans sub))
  · rintro all ⟨c,i⟩
    exact (one c i).mpr (all c ⟨{i}, (card_singleton _).le⟩)

/-- At or beyond exhaustion, no partner can save a population. -/
theorem exhaustion (hi : Fintype.card I ≤ k) (x z : Population I) : ¬ together k z x := by
  intro h
  obtain ⟨b, _, no⟩ := h false ⟨univ, by simpa [within] using hi⟩
  exact no (subset_univ _)

#print axioms testMax
#print axioms context
#print axioms report
#print axioms price
#print axioms single
#print axioms exhaustion

end NamedSources
