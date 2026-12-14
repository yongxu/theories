import LastInputs

/-!
# FiniteHull: Well-Foundedness of Strict Inclusion on Finitely Generated Closed Hulls

Strict inclusion on arbitrary (possibly infinite) prerequisite-closed sets in a
well-founded dependency diagram is not well-founded in general. This module proves that
strict inclusion (`Shrinks D A`) is well-founded on prerequisite-closed hulls
`Hull D A L` generated over an arbitrary fixed prerequisite-closed base `A` by finitely
many endpoints `L` together with their full prerequisite cones (`wf_shrinks`):

- Neither `A` nor any individual endpoint's prerequisite cone `Cone D t` is required to
  be finite, and no linear time order or countability is assumed.
- The list `L` only witnesses finite endpoint coverage; order and multiplicity in `L` do
  not affect `Hull D A L` or `Shrinks D A`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M : Type u} {P : S → Type u}

/-- The prerequisite-closed hull generated over `A` by the endpoints in `L` together
with all of their transitive prerequisites in `D`. -/
def Hull (D : Diagram P M) (A : M → Prop) (L : List M) (m : M) : Prop :=
  A m ∨ ∃ t, t ∈ L ∧ Cone D t m

/-- Strict inclusion between hulls generated over `A` by finite endpoint lists. -/
def Shrinks (D : Diagram P M) (A : M → Prop) (K L : List M) : Prop :=
  (∀ m, Hull D A K m → Hull D A L m) ∧ ¬ (∀ m, Hull D A L m → Hull D A K m)

/-- If `A` is prerequisite-closed, then `Hull D A L` is prerequisite-closed. -/
theorem hull_closed {D : Diagram P M} {A : M → Prop} (hA : D.Closed A) (L : List M) :
    D.Closed (Hull D A L) := by
  intro m hm i
  cases hm with
  | inl hAm =>
    exact Or.inl (hA m hAm i)
  | inr hL =>
    rcases hL with ⟨t, htL, htm⟩
    exact Or.inr ⟨t, htL, closed_cone D t m htm i⟩

/-- Every generating endpoint in `L` belongs to `Hull D A L`. -/
theorem hull_mem (D : Diagram P M) (A : M → Prop) {L : List M} {n : M} (h : n ∈ L) :
    Hull D A L n :=
  Or.inr ⟨n, h, mem_cone_self D n⟩

/-- Any prerequisite-closed set `C` containing both `A` and every endpoint in `L`
contains `Hull D A L`. -/
theorem hull_subset {D : Diagram P M} {A C : M → Prop} {L : List M}
    (hc : D.Closed C) (hac : ∀ m, A m → C m) (hl : ∀ n, n ∈ L → C n) :
    ∀ m, Hull D A L m → C m := by
  intro m hm
  cases hm with
  | inl hAm =>
    exact hac m hAm
  | inr hL =>
    rcases hL with ⟨t, htL, htm⟩
    exact cone_subset_of_closed hc (hl t htL) m htm

/-- The hull of a concatenated endpoint list is the pointwise union of the two hulls. -/
theorem hull_append_iff (D : Diagram P M) (A : M → Prop) (L K : List M) (m : M) :
    Hull D A (L ++ K) m ↔ Hull D A L m ∨ Hull D A K m := by
  constructor
  · intro h
    cases h with
    | inl hAm =>
      exact Or.inl (Or.inl hAm)
    | inr hLK =>
      rcases hLK with ⟨t, ht, htm⟩
      cases List.mem_append.mp ht with
      | inl htL => exact Or.inl (Or.inr ⟨t, htL, htm⟩)
      | inr htK => exact Or.inr (Or.inr ⟨t, htK, htm⟩)
  · intro h
    cases h with
    | inl hL =>
      cases hL with
      | inl hAm => exact Or.inl hAm
      | inr hLt =>
        rcases hLt with ⟨t, htL, htm⟩
        exact Or.inr ⟨t, List.mem_append.mpr (Or.inl htL), htm⟩
    | inr hK =>
      cases hK with
      | inl hAm => exact Or.inl hAm
      | inr hKt =>
        rcases hKt with ⟨t, htK, htm⟩
        exact Or.inr ⟨t, List.mem_append.mpr (Or.inr htK), htm⟩

private theorem acc_of_hull_le {D : Diagram P M} {A : M → Prop} {K L : List M}
    (hL : Acc (Shrinks D A) L) (hKL : ∀ m, Hull D A K m → Hull D A L m) :
    Acc (Shrinks D A) K := by
  refine Acc.intro K fun J hJK => ?_
  exact Acc.inv hL ⟨fun m hm => hKL m (hJK.1 m hm), fun hLJ => hJK.2 fun m hm => hLJ m (hKL m hm)⟩

private theorem acc_nil (D : Diagram P M) (A : M → Prop) :
    Acc (Shrinks D A) [] := by
  refine Acc.intro [] fun J hJ => False.elim (hJ.2 fun m hm => ?_)
  cases hm with
  | inl hAm => exact Or.inl hAm
  | inr h =>
    rcases h with ⟨_, hmem, _⟩
    cases hmem

private theorem split_list {α : Type u} {p q : α → Prop} (J : List α)
    (hJ : ∀ m, m ∈ J → p m ∨ q m) :
    ∃ U V : List α,
      (∀ m, m ∈ U → m ∈ J ∧ p m) ∧
      (∀ m, m ∈ V → m ∈ J ∧ q m) ∧
      (∀ m, m ∈ J → m ∈ U ∨ m ∈ V) := by
  classical
  refine ⟨J.filter (fun m => decide (p m)), J.filter (fun m => decide (q m)), ?_, ?_, ?_⟩
  · exact fun _ h => ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  · exact fun _ h => ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  · intro m hm
    rcases hJ m hm with hp | hq
    · exact Or.inl (List.mem_filter.mpr ⟨hm, decide_eq_true hp⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨hm, decide_eq_true hq⟩)

private theorem split_hull {D : Diagram P M} {A : M → Prop} (hA : D.Closed A)
    {L K J : List M} (hJ : ∀ m, Hull D A J m → Hull D A (L ++ K) m) :
    ∃ U V : List M,
      (∀ m, Hull D A U m → Hull D A L m) ∧
      (∀ m, Hull D A V m → Hull D A K m) ∧
      (∀ m, Hull D A J m → Hull D A (U ++ V) m) ∧
      (∀ m, Hull D A U m → Hull D A J m) ∧
      (∀ m, Hull D A V m → Hull D A J m) := by
  have hmem : ∀ m, m ∈ J → Hull D A L m ∨ Hull D A K m := fun m hm =>
    (hull_append_iff D A L K m).mp (hJ m (hull_mem D A hm))
  rcases split_list J hmem with ⟨U, V, hU, hV, hUV⟩
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_⟩
  · exact hull_subset (hull_closed hA L) (fun _ => Or.inl) (fun n hn => (hU n hn).2)
  · exact hull_subset (hull_closed hA K) (fun _ => Or.inl) (fun n hn => (hV n hn).2)
  · refine hull_subset (hull_closed hA (U ++ V)) (fun _ => Or.inl) fun n hn => ?_
    apply (hull_append_iff D A U V n).mpr
    cases hUV n hn with
    | inl hnU => exact Or.inl (hull_mem D A hnU)
    | inr hnV => exact Or.inr (hull_mem D A hnV)
  · exact hull_subset (hull_closed hA J) (fun _ => Or.inl) (fun n hn => hull_mem D A (hU n hn).1)
  · exact hull_subset (hull_closed hA J) (fun _ => Or.inl) (fun n hn => hull_mem D A (hV n hn).1)

private theorem acc_append {D : Diagram P M} {A : M → Prop} (hA : D.Closed A)
    {L : List M} (hL : Acc (Shrinks D A) L) :
    ∀ K : List M, Acc (Shrinks D A) K → Acc (Shrinks D A) (L ++ K) := by
  induction hL with
  | intro L _ ihL =>
    intro K hK
    induction hK with
    | intro K hKpred ihK =>
      refine Acc.intro (L ++ K) fun J hJ => ?_
      rcases split_hull hA hJ.1 with ⟨U, V, hUL, hVK, hJUV, hUJ, hVJ⟩
      by_cases hLU : ∀ m, Hull D A L m → Hull D A U m
      · have hnotKV : ¬ (∀ m, Hull D A K m → Hull D A V m) := by
          intro hKV
          refine hJ.2 fun m hm => ?_
          cases (hull_append_iff D A L K m).mp hm with
          | inl hmL => exact hUJ m (hLU m hmL)
          | inr hmK => exact hVJ m (hKV m hmK)
        have hLV : Acc (Shrinks D A) (L ++ V) := ihK V ⟨hVK, hnotKV⟩
        refine acc_of_hull_le hLV fun m hmJ => ?_
        cases (hull_append_iff D A U V m).mp (hJUV m hmJ) with
        | inl hmU => exact (hull_append_iff D A L V m).mpr (Or.inl (hUL m hmU))
        | inr hmV => exact (hull_append_iff D A L V m).mpr (Or.inr hmV)
      · have hAccV : Acc (Shrinks D A) V := acc_of_hull_le (Acc.intro K hKpred) hVK
        have hUV : Acc (Shrinks D A) (U ++ V) := ihL U ⟨hUL, hLU⟩ V hAccV
        exact acc_of_hull_le hUV hJUV

private theorem acc_of_forall_singleton {D : Diagram P M} {A : M → Prop} (hA : D.Closed A)
    (L : List M) (h : ∀ t, t ∈ L → Acc (Shrinks D A) [t]) :
    Acc (Shrinks D A) L := by
  induction L with
  | nil =>
    exact acc_nil D A
  | cons t xs ih =>
    have ht : Acc (Shrinks D A) [t] := h t (List.mem_cons.mpr (Or.inl rfl))
    have hxs : Acc (Shrinks D A) xs := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    exact acc_append hA ht xs hxs

private theorem acc_singleton {D : Diagram P M} {A : M → Prop}
    (hw : WellFounded D.Earlier) (hA : D.Closed A) (t : M) :
    Acc (Shrinks D A) [t] := by
  refine hw.transGen.induction (C := fun x => Acc (Shrinks D A) [x]) t ?_
  intro x ih
  refine Acc.intro [x] fun J hJ => ?_
  refine acc_of_forall_singleton hA J fun j hj => ?_
  have hjx : Hull D A [x] j := hJ.1 j (hull_mem D A hj)
  cases hjx with
  | inl hAj =>
    refine acc_of_hull_le (acc_nil D A) ?_
    refine hull_subset (hull_closed hA []) (fun _ => Or.inl) fun n hn => ?_
    cases List.mem_cons.mp hn with
    | inl hnj =>
      cases hnj
      exact Or.inl hAj
    | inr hnil =>
      cases hnil
  | inr hcone =>
    rcases hcone with ⟨y, hyx, hjy⟩
    have hyEq : y = x := by
      cases List.mem_cons.mp hyx with
      | inl h => exact h
      | inr hnil => cases hnil
    cases hyEq
    cases hjy with
    | inl hjEq =>
      cases hjEq
      refine False.elim (hJ.2 ?_)
      refine hull_subset (hull_closed hA J) (fun _ => Or.inl) fun n hn => ?_
      cases List.mem_cons.mp hn with
      | inl hnx =>
        cases hnx
        exact hull_mem D A hj
      | inr hnil =>
        cases hnil
    | inr hlt =>
      exact ih j hlt

/-- Strict inclusion on finitely generated prerequisite-closed hulls over a closed base `A`
is well-founded whenever `D.Earlier` is well-founded (without requiring `A` or individual
prerequisite cones to be finite). -/
theorem wf_shrinks {D : Diagram P M} {A : M → Prop} (hw : WellFounded D.Earlier)
    (hA : D.Closed A) : WellFounded (Shrinks D A) :=
  WellFounded.intro fun L =>
    acc_of_forall_singleton hA L fun t _ => acc_singleton hw hA t

end Intrinsic.Formation
