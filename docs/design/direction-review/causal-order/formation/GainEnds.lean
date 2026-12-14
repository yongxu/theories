import FirstGain
import Openings

/-!
# GainEnds: New-Endpoint Decomposition of Finitely Generated Hulls and `FirstGain`

Without assuming the baseline `A` or individual prerequisite cones are finite, or fixing
any linear time order, this module decomposes finitely generated hulls over `A` into `A`
and the prerequisite cones of their new `Last` endpoints `fun n => Last D C n ∧ ¬ A n`:

- Pure hull level (independent of `Q`): every new endpoint of `Hull D A L` must appear in
  any finite generating list `L` (`hull_last_mem`), distinct `Last` endpoints are pairwise
  incomparable along `Relation.TransGen D.Earlier` (by `Last.not_transGen`), and on a
  well-founded diagram these new endpoints are finitely covered and recover `Hull D A L`
  together with `A` (`hull_reaches_last`, `hull_ends`).
- `FirstGain` level: an arbitrary `FirstGain D A Q C` may have infinitely many endpoints;
  finiteness here comes from `HasFiniteBasis D A B Q` (or a given finite generation over
  `A`). Neither monotonicity nor future persistence of `Q`, nor global uniqueness of `C`
  or a chosen endpoint `n`, is assumed or implied.
- Deleting any new endpoint `n` of `FirstGain D A Q C` preserves prerequisite closure and
  all direct inputs of `n` while losing `Q` (`FirstGain.without_last`); under
  `HasFiniteBasis`, `firstGain_ends` and `exists_first_rise` yield finite new-endpoint
  decomposition and existence of a minimal gain with a new endpoint when `¬ Q A` and `Q B`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M : Type u} {P : S → Type u} {D : Diagram P M} {A B C : M → Prop}
  {Q : (M → Prop) → Prop}

/-- Every new `Last` endpoint of `Hull D A L` outside the closed baseline `A` must belong
to any finite generating list `L` of that hull. -/
theorem hull_last_mem {L : List M} {n : M} (hA : D.Closed A)
    (hn : Last D (Hull D A L) n) (hna : ¬ A n) : n ∈ L := by
  cases hn.1 with
  | inl hAn => exact False.elim (hna hAn)
  | inr ht =>
    rcases ht with ⟨t, htL, htn⟩
    by_cases hnt : n = t
    · rw [hnt]
      exact htL
    · exact False.elim (hn.not_mem_cone_of_ne (hull_closed hA L) (hull_mem D A htL) hnt htn)

/-- On a well-founded diagram, every node of `Hull D A L` outside the closed baseline `A`
lies in the prerequisite cone of some `Last` node of `Hull D A L` outside `A`. -/
theorem hull_reaches_last (hw : WellFounded D.Earlier) (hA : D.Closed A)
    {L : List M} {m : M} (hm : Hull D A L m) (hna : ¬ A m) :
    ∃ n, Last D (Hull D A L) n ∧ ¬ A n ∧ Cone D n m := by
  let Sub : M → Prop := fun t => t ∈ L ∧ Cone D t m
  have hfin : FinitePred Sub := ⟨L, fun _ ht => ht.1⟩
  have hne : ∃ t, Sub t := by
    cases hm with
    | inl hAm => exact False.elim (hna hAm)
    | inr ht => exact ht
  rcases hfin.exists_maximal (Relation.TransGen D.Earlier) hne
      (earlier_irrefl hw) (fun h1 h2 => Relation.TransGen.trans h1 h2) with
    ⟨n, ⟨hnL, hnm⟩, hmax⟩
  have hnA : ¬ A n := fun hAn => hna (cone_subset_of_closed hA hAn m hnm)
  refine ⟨n, ⟨hull_mem D A hnL, fun r hr hnr => ?_⟩, hnA, hnm⟩
  cases hr with
  | inl hAr =>
    rcases hnr with ⟨i, hni⟩
    have hAn : A n := by
      rw [← hni]
      exact hA r hAr i
    exact hnA hAn
  | inr ht =>
    rcases ht with ⟨t, htL, htr⟩
    have hnt : Relation.TransGen D.Earlier n t := by
      cases htr with
      | inl hrt =>
        rw [← hrt]
        exact Relation.TransGen.single hnr
      | inr hrt =>
        exact Relation.TransGen.trans (Relation.TransGen.single hnr) hrt
    have htm : Cone D t m := by
      right
      cases hnm with
      | inl hmn =>
        rw [hmn]
        exact hnt
      | inr hmn =>
        exact Relation.TransGen.trans hmn hnt
    exact hmax t ⟨htL, htm⟩ hnt

/-- Endpoint decomposition of a finitely generated hull `Hull D A L` on a well-founded
diagram (independent of `Q`): its new endpoints `Last D (Hull D A L) n ∧ ¬ A n` are
finitely covered and recover `Hull D A L` together with `A`. -/
theorem hull_ends (hw : WellFounded D.Earlier) (hA : D.Closed A) (L : List M) :
    Covered (fun n => Last D (Hull D A L) n ∧ ¬ A n) ∧
    (∀ m, Hull D A L m ↔ A m ∨ ∃ n, Last D (Hull D A L) n ∧ ¬ A n ∧ Cone D n m) := by
  refine ⟨⟨L, fun n hn => hull_last_mem hA hn.1 hn.2⟩, fun m => ?_⟩
  constructor
  · intro hm
    by_cases hAm : A m
    · exact Or.inl hAm
    · exact Or.inr (hull_reaches_last hw hA hm hAm)
  · rintro (hAm | ⟨n, hn, _, hnm⟩)
    · exact Or.inl hAm
    · exact cone_subset_of_closed (hull_closed hA L) hn.1 m hnm

/-- Any new `Last` endpoint `n ∉ A` of a minimal gain `FirstGain D A Q C` can act as the
last step: removing `n` preserves prerequisite closure and keeps all direct inputs of `n`
(and all of `A`), while `Q` no longer holds on `C \ {n}`. -/
theorem FirstGain.without_last (h : FirstGain D A Q C)
    {n : M} (hn : Last D C n) (hna : ¬ A n) :
    D.Closed (fun m => C m ∧ m ≠ n) ∧
    (∀ i, C (D.src n i) ∧ D.src n i ≠ n) ∧ ¬ Q (fun m => C m ∧ m ≠ n) := by
  have hclosed : D.Closed (fun m => C m ∧ m ≠ n) := closed_without_last h.closed hn
  refine ⟨hclosed, fun i => ⟨h.closed n hn.1 i, fun hEq => hn.2 n hn.1 ⟨i, hEq⟩⟩, fun hq => ?_⟩
  have hmem := h.minimal (fun m => C m ∧ m ≠ n) hclosed
    (fun m hAm => ⟨h.above m hAm, fun hmn => hna (by rw [← hmn]; exact hAm)⟩)
    (fun _ hm => hm.1) hq n hn.1
  exact hmem.2 rfl

/-- Under `HasFiniteBasis D A B Q`, any inclusion-minimal `FirstGain D A Q C` inside `B`
is finitely generated over `A`, so its new endpoints `fun n => Last D C n ∧ ¬ A n` are
finitely covered, pairwise incomparable along `Relation.TransGen D.Earlier` (by
`Last.not_transGen`), and recover `C` as `A` union their prerequisite cones. Neither
monotonicity of `Q` nor global uniqueness of `C` is assumed. -/
theorem firstGain_ends (hw : WellFounded D.Earlier) (hA : D.Closed A)
    (hf : HasFiniteBasis D A B Q) (h : FirstGain D A Q C) (hs : ∀ m, C m → B m) :
    Covered (fun n => Last D C n ∧ ¬ A n) ∧
    (∀ m, C m ↔ A m ∨ ∃ n, Last D C n ∧ ¬ A n ∧ Cone D n m) := by
  rcases hf C h.closed h.above hs h.holds with ⟨L, hLC, hqL⟩
  have hsub : ∀ m, Hull D A L m → C m := hull_subset h.closed h.above hLC
  have hsup : ∀ m, C m → Hull D A L m :=
    h.minimal (Hull D A L) (hull_closed hA L) (fun _ hAm => Or.inl hAm) hsub hqL
  have hEq : C = Hull D A L := funext fun m => propext ⟨hsup m, hsub m⟩
  rw [hEq]
  exact hull_ends hw hA L

/-- Whenever `Q` fails on a closed baseline `A` and holds on a closed superset `B` with a
finite basis relative to `A`, there exist an inclusion-minimal closed set `C ⊆ B` with
`FirstGain D A Q C` and a new endpoint `n ∈ C \ A` that is `Last` in `C` (existence only;
neither global uniqueness of `C` or `n` nor monotonicity/persistence of `Q` is claimed). -/
theorem exists_first_rise (hw : WellFounded D.Earlier) (hA : D.Closed A)
    (hB : D.Closed B) (hAB : ∀ m, A m → B m)
    (hf : HasFiniteBasis D A B Q) (hno : ¬ Q A) (hyes : Q B) :
    ∃ (C : M → Prop) (n : M), (∀ m, C m → B m) ∧ FirstGain D A Q C ∧ Last D C n ∧ ¬ A n := by
  rcases exists_firstGain hw hA hB hAB hf hyes with ⟨C, hCB, hfg, L, hEq⟩
  have hne : ∃ m, C m ∧ ¬ A m := Classical.byContradiction fun hsub => by
    have hCA : C = A := funext fun m => propext
      ⟨fun hCm => Classical.byContradiction fun hna => hsub ⟨m, hCm, hna⟩, hfg.above m⟩
    have hQA : Q A := by
      rw [← hCA]
      exact hfg.holds
    exact hno hQA
  rcases hne with ⟨m, hCm, hna⟩
  rw [hEq] at hCm
  rcases hull_reaches_last hw hA hCm hna with ⟨n, hn, hnA, _⟩
  rw [← hEq] at hn
  exact ⟨C, n, hCB, hfg, hn, hnA⟩

end Intrinsic.Formation
