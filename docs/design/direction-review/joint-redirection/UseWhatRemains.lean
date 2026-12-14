import WhereSignsComeFrom

/-! All five actions are the original contacts, including the
comparison that makes one side withdraw. No other read or write
to the set of active maps. -/
set_option autoImplicit false
namespace InTime.Arrivals
open Composite Finset JointDecision.Hidden JointDecision.Arrival
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

def art (d : Two G) (p q : Past) : Item Past → G
  | .sign i => sign d i
  | .extra => partner d q
  | .temporary => scratch d p q

def propose (d : Two G) (p q i : Past) : Try Past → Call G
  | .raise | .lower => (d.b,d.mark i)
  | .yieldTo j => compare d i j
  | .meet | .act true => testTogether d p q
  | .act false => across d p q

def useStock (d : Two G) (p q : Past) : Layout Past G :=
  ⟨leftWith d powers p,art d p q,propose d p q⟩

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem scratchNew : scratch d p q ∉ both d powers p q ∧ scratch d p q ≠ d.a :=
  (whenTogether fr (show p.val ≠ q.val from fun h => ne (Subtype.ext h)) (spacedPair ne)).1.2

theorem separateItems : Function.Injective (art d p q) := by
  have s := scratchNew fr ne
  have diff : scratch d p q ≠ partner d q :=
    fun e => s.1 (e.symm ▸ mem_insert_self ..)
  intro x y e
  cases x <;> cases y <;>
    simp_all only [art,notEven fr,scratchDiff fr ne,unique fr |>.eq_iff,
      Ne.symm diff,ne_eq,not_false_eq_true] <;>
    first | exact (notEven fr _ _ e.symm).elim | exact (scratchDiff fr ne _ e.symm).elim

theorem itemsMissing (x : Item Past) : art d p q x ∉ leftWith d powers p := by
  cases x with
  | sign i => exact outsideBase fr _ _
  | extra => exact missingPartner fr powers (fun e => ne (Subtype.ext e))
  | temporary => exact fun h => (scratchNew fr ne).1 (mem_insert_of_mem h)

theorem nowhereA (x : Item Past) : d.a ≠ art d p q x := by
  cases x with
  | sign i => exact (notA fr i).symm
  | extra => simpa [art] using (notF fr q 0).symm
  | temporary => exact (scratchNew fr ne).2.symm

omit ne in
theorem available (p : Past) (k : ℕ) (m : k ∈ powers) :
    d.mark k ∈ leftWith d powers p := mem_insert_of_mem (availableMark fr m)

theorem fits : (useStock d p q).Fits := by
  have diff : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  have g := spacedPair ne
  have hit := whenTogether fr diff g
  have direct := alongGap fr g (mem_insert_self _ ((d.home powers).erase d.a))
    (available fr p)
  have hasB : d.b ∈ leftWith d powers p := by
    have b : d.b ≠ d.a := by simpa using fr.diff (show 1 ≠ 0 by decide)
    exact mem_insert_of_mem (mem_erase.mpr ⟨b,by simp [Two.home,Two.seed]⟩)
  refine ⟨separateItems fr ne,itemsMissing fr ne,?_,?_⟩
  · intro i a good
    cases a with
    | yieldTo j =>
      have ij : i ≠ j := by intro e;apply good;rw [e]
      exact (checkSign fr ij (available fr p)).1
    | act b => cases b;exact direct.2;rfl
    | _ => rfl
  intro i a good s contains
  change leftWith d powers p ⊆ s at contains
  have marks := fun k m => contains (available fr p k m)
  have toggle : enabled s d.b (d.mark i) :=
    ⟨contains hasB,marks _ i.property,(raiseSign fr _).symm⟩
  have use : enabled s (across d p q).1 (across d p q).2 :=
    ⟨contains direct.1.1,contains direct.1.2.1,direct.1.2.2⟩
  have bothHere : enabled s (testTogether d p q).1 (testTogether d p q).2 ↔
      partner d q ∈ s := by
    have old : partner d p ∈ s := contains (mem_insert_self ..)
    have nc := hit.1.1.2.2
    unfold testTogether at nc ⊢
    split at nc <;> rename_i h <;> simp [h,enabled,old,nc]
  cases a with
  | raise => exact iff_of_true toggle (by simp [source])
  | lower => exact iff_of_true toggle (by simp [source])
  | yieldTo j =>
    have ij : i ≠ j := by intro e;apply good;rw [e]
    simpa only [useStock,propose,source,Option.some.injEq,forall_eq',art] using
      (checkSign fr ij marks).2
  | meet => simpa [useStock,propose,source,art] using bothHere
  | act b =>
    cases b
    · exact iff_of_true use (by simp [source])
    simpa [useStock,propose,source,art] using bothHere

end InTime.Arrivals
