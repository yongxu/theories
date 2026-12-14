import Extension
import Frontier

/-!
# CutOrder: Deriving One-Step Transitions from Realizable Downward-Closed Cuts

Rather than presupposing linear time, a primitive successor relation, or an external
reader, this module forms the rooted inclusion order `cutOrder D R` of realizable
downward-closed cuts (`LiveCut D R`) on a formation diagram `D : Diagram P N` under
a relational formation law `R : Law P V`, and derives when "one step" exists directly
via `Intrinsic.Extension`:

- `LiveCut D R` packages a downward-closed node subset `holds : N → Prop` together
  with `closed : D.Closed holds` and realizability `∃ x, D.atCut closed R x`.
  Two live cuts coincide iff they agree pointwise on `holds` (`LiveCut.ext`).
- `cutOrder D R : Intrinsic.Extension (LiveCut D R)` orders live cuts by pointwise
  inclusion, rooted at the empty cut (witnessed by `D.empty_atCut` even when `V` is
  empty). `realized_of_subset` restricts any witness of `B` to any closed subset `C`.
- Under `WellFounded D.Earlier` (without assuming finite ports or a finite diagram),
  `cut_ready` extracts a node in `B \ A` whose prerequisites all lie in `A`, and
  `cut_atom_iff` characterizes covering extensions `(cutOrder D R).Atom A B` as
  adjoining a single ready node. By `Intrinsic.Extension.atom_iff_forall_generates`,
  these single-ready-node additions are precisely the edges forced in every generating
  relation of `cutOrder D R` (`cut_forall_generates_iff`).
- `cut_reach_iff` proves that finite atom chains `(cutOrder D R).steps.Reach A B`
  capture exactly the inclusions `A ⊆ B` with finitely covered difference `B \ A`,
  without requiring the diagram or port types to be finite.
- `cut_discrete_iff` and `cut_minimal_iff` (via `Extension.exists_minimalGenerator_iff_discrete`)
  show that `cutOrder D R` is discrete — equivalently, admits an inclusion-minimal
  generating relation — if and only if every realizable cut `B : LiveCut D R` is
  finitely covered (`Covered B.holds`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- A downward-closed subset of nodes of `D` admitting a realized `R`-assignment on
its cut (`∃ x, D.atCut closed R x`). -/
structure LiveCut (D : Diagram P N) (R : Law P V) : Type u where
  holds : N → Prop
  closed : D.Closed holds
  realized : ∃ x, D.atCut closed R x

/-- Two live cuts with equal `holds` predicates are equal. -/
theorem LiveCut.ext_holds {D : Diagram P N} {R : Law P V} {A B : LiveCut D R}
    (h : A.holds = B.holds) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Two live cuts agreeing pointwise on `holds` are equal. -/
theorem LiveCut.ext {D : Diagram P N} {R : Law P V} {A B : LiveCut D R}
    (h : ∀ n, A.holds n ↔ B.holds n) : A = B :=
  LiveCut.ext_holds (funext fun n => propext (h n))

/-- The rooted inclusion order of realizable downward-closed cuts on `D` under `R`,
rooted at the empty cut via `D.empty_atCut`. -/
def cutOrder (D : Diagram P N) (R : Law P V) : Intrinsic.Extension (LiveCut D R) where
  root := {
    holds := fun _ => False
    closed := fun _ h _ => False.elim h
    realized := ⟨fun j => False.elim j.property.1, D.empty_atCut R _⟩
  }
  le := fun A B => ∀ n, A.holds n → B.holds n
  refl := fun _ _ h => h
  trans := fun hab hbc n hn => hbc n (hab n hn)
  antisymm := fun hab hba => LiveCut.ext fun n => ⟨hab n, hba n⟩
  least := fun _ _ h => False.elim h

/-- Restricting a realized run on a live cut `B` to any downward-closed subset `C ⊆ B`
witnesses realizability of `C`. -/
theorem realized_of_subset {D : Diagram P N} {R : Law P V} (B : LiveCut D R)
    {C : N → Prop} (hc : D.Closed C) (hcb : ∀ n, C n → B.holds n) :
    ∃ x, D.atCut hc R x := by
  rcases B.realized with ⟨_, f, hf, _⟩
  exact ⟨fun j => f ⟨j.val, hcb j.val j.property.1⟩,
    fun n => f ⟨n.val, hcb n.val n.property⟩,
    fun n => hf ⟨n.val, hcb n.val n.property⟩,
    fun _ => rfl⟩

/-- Whenever `A ⊊ B` in `cutOrder D R` on a well-founded diagram, some node in `B \ A`
has all of its prerequisites already in `A` (with no finiteness assumption). -/
theorem cut_ready {D : Diagram P N} {R : Law P V} (hw : WellFounded D.Earlier)
    {A B : LiveCut D R} (hab : (cutOrder D R).le A B) (hne : A ≠ B) :
    ∃ n, B.holds n ∧ ¬ A.holds n ∧ ∀ i, A.holds (D.src n i) := by
  have hex : ∃ n, B.holds n ∧ ¬ A.holds n :=
    Classical.byContradiction fun hno =>
      hne (LiveCut.ext fun n =>
        ⟨hab n, fun hBn => Classical.byContradiction fun hAn => hno ⟨n, hBn, hAn⟩⟩)
  rcases hex with ⟨n₀, hBn₀, hAn₀⟩
  refine hw.induction
    (C := fun n => B.holds n → ¬ A.holds n →
      ∃ m, B.holds m ∧ ¬ A.holds m ∧ ∀ i, A.holds (D.src m i))
    n₀ (fun n ih hBn hAn => ?_) hBn₀ hAn₀
  by_cases hready : ∀ i, A.holds (D.src n i)
  · exact ⟨n, hBn, hAn, hready⟩
  · have hmiss : ∃ i, ¬ A.holds (D.src n i) :=
      Classical.byContradiction fun hno =>
        hready fun i => Classical.byContradiction fun hni => hno ⟨i, hni⟩
    rcases hmiss with ⟨i, hni⟩
    exact ih (D.src n i) ⟨i, rfl⟩ (B.closed n hBn i) hni

private theorem closed_insert {D : Diagram P N} {A : N → Prop} (ha : D.Closed A)
    {n : N} (hsrc : ∀ i, A (D.src n i)) :
    D.Closed (fun m => A m ∨ m = n) := by
  rintro m (hAm | rfl) i
  · exact Or.inl (ha m hAm i)
  · exact Or.inl (hsrc i)

private theorem atom_of_insert {D : Diagram P N} {R : Law P V} {A B : LiveCut D R}
    {n : N} (hAn : ¬ A.holds n) (hB : ∀ m, B.holds m ↔ A.holds m ∨ m = n) :
    (cutOrder D R).Atom A B := by
  refine ⟨fun m hAm => (hB m).mpr (Or.inl hAm), ?_, ?_⟩
  · intro hEq
    have hBn : B.holds n := (hB n).mpr (Or.inr rfl)
    rw [← hEq] at hBn
    exact hAn hBn
  · intro Z hAZ hZB
    by_cases hZn : Z.holds n
    · refine Or.inr (LiveCut.ext fun m => ⟨hZB m, fun hBm => ?_⟩)
      rcases (hB m).mp hBm with hAm | rfl
      · exact hAZ m hAm
      · exact hZn
    · refine Or.inl (LiveCut.ext fun m => ⟨fun hZm => ?_, hAZ m⟩)
      rcases (hB m).mp (hZB m hZm) with hAm | rfl
      · exact hAm
      · exact False.elim (hZn hZm)

/-- Adjoining a single ready node `n ∈ B \ A` to `A` yields an intermediate live cut `C`
with `Atom A C` and `C ≤ B`. -/
theorem cut_insert_below {D : Diagram P N} {R : Law P V} {A B : LiveCut D R}
    (hab : (cutOrder D R).le A B) {n : N} (hBn : B.holds n) (hAn : ¬ A.holds n)
    (hsrc : ∀ i, A.holds (D.src n i)) :
    ∃ C : LiveCut D R, (cutOrder D R).Atom A C ∧ (cutOrder D R).le C B ∧
      ∀ m, C.holds m ↔ A.holds m ∨ m = n := by
  have hcl : D.Closed (fun m => A.holds m ∨ m = n) := closed_insert A.closed hsrc
  have hsub : ∀ m, (A.holds m ∨ m = n) → B.holds m := by
    rintro m (hAm | rfl)
    · exact hab m hAm
    · exact hBn
  let C : LiveCut D R := {
    holds := fun m => A.holds m ∨ m = n
    closed := hcl
    realized := realized_of_subset B hcl hsub
  }
  have hC : ∀ m, C.holds m ↔ A.holds m ∨ m = n := fun _ => Iff.rfl
  exact ⟨C, atom_of_insert hAn hC, hsub, hC⟩

private theorem exists_first_step {D : Diagram P N} {R : Law P V} (hw : WellFounded D.Earlier)
    {A B : LiveCut D R} (hab : (cutOrder D R).le A B) (hne : A ≠ B) :
    ∃ (n : N) (C : LiveCut D R),
      B.holds n ∧ ¬ A.holds n ∧ (∀ i, A.holds (D.src n i)) ∧
      (∀ m, C.holds m ↔ A.holds m ∨ m = n) ∧
      (cutOrder D R).Atom A C ∧ (cutOrder D R).le C B := by
  rcases cut_ready hw hab hne with ⟨n, hBn, hAn, hsrc⟩
  rcases cut_insert_below hab hBn hAn hsrc with ⟨C, hAC, hCB, hC⟩
  exact ⟨n, C, hBn, hAn, hsrc, hC, hAC, hCB⟩

/-- Covering extensions in `cutOrder D R` on a well-founded diagram are precisely
single-node extensions by a ready node outside `A`. -/
theorem cut_atom_iff {D : Diagram P N} {R : Law P V} (hw : WellFounded D.Earlier)
    (A B : LiveCut D R) :
    (cutOrder D R).Atom A B ↔
      ∃ n, ¬ A.holds n ∧ (∀ i, A.holds (D.src n i)) ∧ ∀ m, B.holds m ↔ A.holds m ∨ m = n := by
  constructor
  · intro hatom
    rcases exists_first_step hw hatom.1 hatom.2.1 with ⟨n, C, _, hAn, hsrc, hC, hAC, hCB⟩
    rcases hatom.2.2 C hAC.1 hCB with hEq | hEq
    · have hCn : C.holds n := (hC n).mpr (Or.inr rfl)
      rw [hEq] at hCn
      exact False.elim (hAn hCn)
    · refine ⟨n, hAn, hsrc, fun m => ?_⟩
      rw [← hEq]
      exact hC m
  · rintro ⟨n, hAn, _, hB⟩
    exact atom_of_insert hAn hB

/-- If a covering step `A → B` introduces `n ∉ A`, then `n` has all prerequisites in `A`
and `B` is precisely `A ∪ {n}`. -/
theorem cut_atom_at {D : Diagram P N} {R : Law P V} (hw : WellFounded D.Earlier)
    {A B : LiveCut D R} (h : (cutOrder D R).Atom A B) {n : N} (hn : B.holds n) (hna : ¬A.holds n) :
    (∀ i, A.holds (D.src n i)) ∧ ∀ m, B.holds m ↔ A.holds m ∨ m = n := by
  rcases (cut_atom_iff hw A B).mp h with ⟨k, _, hsrc, hB⟩
  have hnk : n = k := ((hB n).mp hn).resolve_left hna
  cases hnk
  exact ⟨hsrc, hB⟩

/-- By `Intrinsic.Extension.atom_iff_forall_generates`, an edge `(A, B)` is forced in
every generating relation of `cutOrder D R` iff `B` adjoins a single ready node to `A`. -/
theorem cut_forall_generates_iff {D : Diagram P N} {R : Law P V} (hw : WellFounded D.Earlier)
    (A B : LiveCut D R) :
    (∀ r, (cutOrder D R).Generates r → r A B) ↔
      ∃ n, ¬ A.holds n ∧ (∀ i, A.holds (D.src n i)) ∧ ∀ m, B.holds m ↔ A.holds m ∨ m = n :=
  ((cutOrder D R).atom_iff_forall_generates A B).symm.trans (cut_atom_iff hw A B)

private theorem exists_shorter_without {α : Type u} (n : α) :
    ∀ l : List α, n ∈ l →
      ∃ l' : List α, l'.length < l.length ∧ ∀ m, m ∈ l → m ≠ n → m ∈ l'
  | [], h => nomatch h
  | x :: tl, h => by
    by_cases hxn : x = n
    · cases hxn
      refine ⟨tl, Nat.lt_succ_self tl.length, fun m hm hmn => ?_⟩
      cases hm with
      | head => exact absurd rfl hmn
      | tail _ hmtl => exact hmtl
    · cases h with
      | head => exact absurd rfl hxn
      | tail _ htl =>
        rcases exists_shorter_without n tl htl with ⟨l', hlt, hmem⟩
        refine ⟨x :: l', Nat.succ_lt_succ hlt, fun m hm hmn => ?_⟩
        cases hm with
        | head => exact List.Mem.head l'
        | tail _ hmtl => exact List.Mem.tail x (hmem m hmtl hmn)

/-- Finite chains of covering steps in `cutOrder D R` coincide with inclusions
`A ⊆ B` whose difference `B \ A` is finitely covered (without global finiteness). -/
theorem cut_reach_iff {D : Diagram P N} {R : Law P V} (hw : WellFounded D.Earlier)
    (A B : LiveCut D R) :
    (cutOrder D R).steps.Reach A B ↔
      (cutOrder D R).le A B ∧ Covered (fun n => B.holds n ∧ ¬ A.holds n) := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨(cutOrder D R).refl _, [], fun _ hn => False.elim (hn.2 hn.1)⟩
    | tail _ hstep ih =>
      rcases ih with ⟨hAX, l, hl⟩
      rcases (cut_atom_iff hw _ _).mp hstep with ⟨n, _, _, hY⟩
      refine ⟨(cutOrder D R).trans hAX hstep.1, n :: l, fun m ⟨hYm, hnotAm⟩ => ?_⟩
      cases (hY m).mp hYm with
      | inl hXm => exact List.Mem.tail n (hl m ⟨hXm, hnotAm⟩)
      | inr hEq =>
        cases hEq
        exact List.Mem.head l
  · rintro ⟨hab, l, hl⟩
    have hgo : ∀ k (l : List N) (X : LiveCut D R), l.length ≤ k →
        (cutOrder D R).le X B → (∀ n, B.holds n ∧ ¬ X.holds n → n ∈ l) →
        (cutOrder D R).steps.Reach X B := by
      intro k
      induction k with
      | zero =>
        intro l X hlen hXB hlX
        have hEq : X = B := LiveCut.ext fun n =>
          ⟨hXB n, fun hBn => Classical.byContradiction fun hXn => by
            have hmem : n ∈ l := hlX n ⟨hBn, hXn⟩
            cases l with
            | nil => cases hmem
            | cons _ _ => cases hlen⟩
        cases hEq
        exact System.Reach.refl _
      | succ k ih =>
        intro l X hlen hXB hlX
        by_cases hEq : X = B
        · cases hEq
          exact System.Reach.refl _
        · rcases exists_first_step hw hXB hEq with ⟨n, C, hBn, hXn, _, hC, hXC, hCB⟩
          rcases exists_shorter_without n l (hlX n ⟨hBn, hXn⟩) with ⟨l', hlt, hmem'⟩
          have hlen' : l'.length ≤ k := Nat.le_of_succ_le_succ (Nat.le_trans hlt hlen)
          have hl' : ∀ m, B.holds m ∧ ¬ C.holds m → m ∈ l' := by
            rintro m ⟨hBm, hnotCm⟩
            have hnotXm : ¬ X.holds m := fun hXm => hnotCm ((hC m).mpr (Or.inl hXm))
            have hne : m ≠ n := fun hmn => hnotCm ((hC m).mpr (Or.inr hmn))
            exact hmem' m (hlX m ⟨hBm, hnotXm⟩) hne
          have hstepXC : (cutOrder D R).steps.Reach X C := System.Reach.ofStep hXC
          exact hstepXC.trans (ih l' C hlen' hCB hl')
    exact hgo l.length l A (Nat.le_refl l.length) hab hl

/-- `cutOrder D R` is discrete iff every realizable downward-closed cut is finitely
covered (without inferring non-discreteness directly from infinite ports). -/
theorem cut_discrete_iff (D : Diagram P N) (R : Law P V) (hw : WellFounded D.Earlier) :
    (cutOrder D R).Discrete ↔ ∀ B : LiveCut D R, Covered B.holds := by
  rw [(cutOrder D R).discrete_iff_le_reach]
  constructor
  · intro h B
    have hcov := ((cut_reach_iff hw (cutOrder D R).root B).mp
      (h (cutOrder D R).root B ((cutOrder D R).least B))).2
    exact FinitePred.subset hcov fun _ hBn => ⟨hBn, fun hf => hf⟩
  · intro hall A B hab
    exact (cut_reach_iff hw A B).mpr ⟨hab, FinitePred.subset (hall B) fun _ h => h.1⟩

/-- `cutOrder D R` admits an inclusion-minimal generating relation iff every realizable
downward-closed cut is finitely covered, directly via `Extension.exists_minimalGenerator_iff_discrete`. -/
theorem cut_minimal_iff (D : Diagram P N) (R : Law P V) (hw : WellFounded D.Earlier) :
    (∃ r, (cutOrder D R).MinimalGenerator r) ↔ ∀ B : LiveCut D R, Covered B.holds :=
  (cutOrder D R).exists_minimalGenerator_iff_discrete.trans (cut_discrete_iff D R hw)

end Intrinsic.Formation
