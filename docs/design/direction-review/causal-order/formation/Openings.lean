import NextEvent
import LastInputs

/-!
# Openings: Recovering the Immediate Prerequisite Relation from One-Step Openings

Without presupposing any external clock, external reader, finite port types, finite
diagram, universal node liveness, or full-diagram feasibility, this module recovers the
covering (immediate prerequisite) relation of `D.Earlier` directly from realizable
downward-closed cuts (`LiveCut D R`) and single-step availability (`CanStart`):

- `Occurs D R k` holds when `k` belongs to at least one realizable cut (`∃ A, A.holds k`).
  Whenever `Occurs D R k` holds, its prerequisite cone `Cone D k` is itself a realizable
  cut (`Occurs.cone`, `Occurs.of_cone`), and the nodes present in every realizable cut
  containing `k` are precisely those in `Cone D k` (`required_iff_cone`).
- `Opens D R n k` holds when some covering step `(cutOrder D R).Atom A B` adding `n`
  makes `k` newly startable (`CanStart B k ∧ ¬ CanStart A k`). By `newly_possible_iff`,
  any such opening witnesses a direct prerequisite edge `D.Earlier n k` (`opens_earlier`).
- `Immediate D n k` is the covering relation of the strict prerequisite order
  `Relation.TransGen D.Earlier`: `n` transitively precedes `k` with no intermediate node `m`
  strictly between them. Every immediate pair is in particular a direct edge
  (`Immediate.earlier`), whereas transitively redundant direct edges are excluded. Even
  under `WellFounded D.Earlier`, covering edges need not generate the full strict order by
  finite paths; see `OpeningPaths` for the generating condition.
- Under `WellFounded D.Earlier`, `opens_iff` proves both necessity and sufficiency:
  `Opens D R n k ↔ Occurs D R k ∧ Immediate D n k`.
  Only targets `k` that actually occur (`Occurs D R k`) are recovered; the recovered
  relation is strictly the prerequisite covering relation, so transitively redundant
  direct edges are not recovered, and no extra event-value semantics or causal
  intervention interpretation is added.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u}

/-- A node `k` occurs under `R` if it belongs to at least one realizable downward-closed
cut of `D`. -/
def Occurs (D : Diagram P N) (R : Law P V) (k : N) : Prop :=
  ∃ A : LiveCut D R, A.holds k

/-- Adding `n` opens `k` if some single covering step `A ⋖ B` in `cutOrder D R` adjoins
`n` and makes `k` startable at `B` when it was not yet startable at `A`. -/
def Opens (D : Diagram P N) (R : Law P V) (n k : N) : Prop :=
  ∃ A B : LiveCut D R, (cutOrder D R).Atom A B ∧
    B.holds n ∧ ¬ A.holds n ∧ CanStart B k ∧ ¬ CanStart A k

/-- `n` is an immediate prerequisite of `k` in `D`: `n` transitively precedes `k` along
`D.Earlier` with no intermediate node strictly between `n` and `k` (excluding transitively
redundant direct edges). -/
def Immediate (D : Diagram P N) (n k : N) : Prop :=
  Relation.TransGen D.Earlier n k ∧
    ¬ ∃ m, Relation.TransGen D.Earlier n m ∧ Relation.TransGen D.Earlier m k

variable {D : Diagram P N} {R : Law P V}

/-- Under well-foundedness of `D.Earlier`, no node transitively precedes itself. -/
theorem earlier_irrefl (hw : WellFounded D.Earlier) (x : N) :
    ¬ Relation.TransGen D.Earlier x x := by
  refine hw.transGen.induction (C := fun y => ¬ Relation.TransGen D.Earlier y y) x ?_
  intro y ih hyy
  exact ih y hyy hyy

/-- Every immediate prerequisite pair is a direct edge `D.Earlier n k` (while transitively
redundant direct edges fail `Immediate`). -/
theorem Immediate.earlier {n k : N} (h : Immediate D n k) : D.Earlier n k := by
  cases h.1 with
  | single hnk => exact hnk
  | tail hnm hmk => exact False.elim (h.2 ⟨_, hnm, Relation.TransGen.single hmk⟩)

/-- If `k` occurs in some realizable cut, its prerequisite cone `Cone D k` is itself
realizable. -/
theorem Occurs.cone {k : N} (hk : Occurs D R k) :
    ∃ x, D.atCut (closed_cone D k) R x := by
  rcases hk with ⟨A, hAk⟩
  exact realized_of_subset A (closed_cone D k) (cone_subset_of_closed A.closed hAk)

/-- Every prerequisite in `Cone D k` occurs whenever `k` occurs. -/
theorem Occurs.of_cone {k n : N} (hk : Occurs D R k) (hn : Cone D k n) :
    Occurs D R n := by
  rcases hk with ⟨A, hAk⟩
  exact ⟨A, cone_subset_of_closed A.closed hAk n hn⟩

/-- For an occurring node `k`, a node `n` appears in every realizable cut containing `k`
if and only if `n` lies in the prerequisite cone `Cone D k`. -/
theorem required_iff_cone {k : N} (hk : Occurs D R k) (n : N) :
    (∀ A : LiveCut D R, A.holds k → A.holds n) ↔ Cone D k n := by
  constructor
  · intro hall
    let C : LiveCut D R := {
      holds := Cone D k
      closed := closed_cone D k
      realized := hk.cone
    }
    exact hall C (mem_cone_self D k)
  · intro hkn A hAk
    exact cone_subset_of_closed A.closed hAk n hkn

/-- Deleting a `Last` node from a live cut leaves a smaller live cut. -/
def LiveCut.withoutLast (Y : LiveCut D R) {k : N} (hk : Last D Y.holds k) : LiveCut D R where
  holds := fun m => Y.holds m ∧ m ≠ k
  closed := closed_without_last Y.closed hk
  realized := realized_of_subset Y (closed_without_last Y.closed hk) (fun _ hm => hm.1)

/-- Removing a `Last` node `k` from a live cut `Y` produces a covering step into `Y`
that adjoins `k`. -/
theorem atom_withoutLast (hw : WellFounded D.Earlier) (Y : LiveCut D R) {k : N}
    (hk : Last D Y.holds k) :
    (cutOrder D R).Atom (Y.withoutLast hk) Y ∧
      Y.holds k ∧ ¬ (Y.withoutLast hk).holds k := by
  refine ⟨(cut_atom_iff hw (Y.withoutLast hk) Y).mpr ?_, hk.1, fun h => h.2 rfl⟩
  refine ⟨k, fun h => h.2 rfl, fun i => ?_, fun m => ?_⟩
  · refine ⟨Y.closed k hk.1 i, fun hEq => ?_⟩
    exact hk.2 k hk.1 ⟨i, hEq⟩
  · constructor
    · intro hYm
      by_cases hmk : m = k
      · exact Or.inr hmk
      · exact Or.inl ⟨hYm, hmk⟩
    · rintro (⟨hYm, _⟩ | rfl)
      · exact hYm
      · exact hk.1

/-- Whenever adding `n` opens `k`, `n` is a direct prerequisite of `k`. -/
theorem opens_earlier (hw : WellFounded D.Earlier) {n k : N} (h : Opens D R n k) :
    D.Earlier n k := by
  rcases h with ⟨A, B, hAB, hBn, hAn, hBk, hnotAk⟩
  exact ((newly_possible_iff hw hAB hBn hAn k).mp ⟨hBk, hnotAk⟩).2

/-- Exact recovery of immediate prerequisites from one-step openings on a well-founded
diagram: `n` opens `k` if and only if `k` actually occurs in some realizable cut and
`n` is an immediate (non-redundant) prerequisite of `k`. -/
theorem opens_iff (hw : WellFounded D.Earlier) (n k : N) :
    Opens D R n k ↔ Occurs D R k ∧ Immediate D n k := by
  constructor
  · rintro ⟨A, B, hAB, hBn, hAn, hBk, hnotAk⟩
    have hnk : D.Earlier n k :=
      ((newly_possible_iff hw hAB hBn hAn k).mp ⟨hBk, hnotAk⟩).2
    rcases hBk with ⟨hnotBk, C, hBC, hCk⟩
    refine ⟨⟨C, hCk⟩, Relation.TransGen.single hnk, ?_⟩
    rintro ⟨m, hnm, hmk⟩
    have hCm : C.holds m := cone_subset_of_closed C.closed hCk m (Or.inr hmk)
    rcases ((atom_added hw hBC hCk hnotBk).2 m).mp hCm with hBm | rfl
    · rcases ((atom_added hw hAB hBn hAn).2 m).mp hBm with hAm | rfl
      · exact hAn (cone_subset_of_closed A.closed hAm n (Or.inr hnm))
      · exact earlier_irrefl hw _ hnm
    · exact earlier_irrefl hw _ hmk
  · rintro ⟨hk, hnk, hnoMid⟩
    have hnk_ne : n ≠ k := by
      intro hEq
      rw [hEq] at hnk
      exact earlier_irrefl hw k hnk
    let C : LiveCut D R := {
      holds := Cone D k
      closed := closed_cone D k
      realized := hk.cone
    }
    have hkLast : Last D C.holds k := by
      refine ⟨mem_cone_self D k, fun m hCm hkm => ?_⟩
      cases hCm with
      | inl hmk =>
        cases hmk
        exact earlier_irrefl hw _ (Relation.TransGen.single hkm)
      | inr hmk =>
        exact earlier_irrefl hw k (Relation.TransGen.trans (Relation.TransGen.single hkm) hmk)
    let B : LiveCut D R := C.withoutLast hkLast
    rcases atom_withoutLast hw C hkLast with ⟨hBC, hCk, hnotBk⟩
    have hBk : CanStart B k := ⟨hnotBk, C, hBC, hCk⟩
    have hnLast : Last D B.holds n := by
      refine ⟨⟨Or.inr hnk, hnk_ne⟩, fun m hBm hnm => ?_⟩
      cases hBm.1 with
      | inl hmk => exact hBm.2 hmk
      | inr hmk => exact hnoMid ⟨m, Relation.TransGen.single hnm, hmk⟩
    let A : LiveCut D R := B.withoutLast hnLast
    rcases atom_withoutLast hw B hnLast with ⟨hAB, hBn, hAn⟩
    have hnotAk : ¬ CanStart A k := by
      rintro ⟨hnotA_k, A', hAA', hA'k⟩
      have hA'n : A'.holds n := cone_subset_of_closed A'.closed hA'k n (Or.inr hnk)
      rcases ((atom_added hw hAA' hA'k hnotA_k).2 n).mp hA'n with hAn' | hEq
      · exact hAn hAn'
      · exact hnk_ne hEq
    exact ⟨A, B, hAB, hBn, hAn, hBk, hnotAk⟩

end Intrinsic.Formation
