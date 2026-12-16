import CutOrder
import CutDemand

/-!
# NextEvent: What Can Start, What Newly Opens, and What Survives a Step

Working inside a fixed well-founded formation diagram `D : Diagram P N` under a relational
formation law `R : Law P V` — without assuming determinacy, finite ports, finiteness, or
any preset transition relation — this module derives from the cut order `cutOrder D R` and
joint frontier records `jointLower R (D.atCut · R)`:

- `CanStart A n`: node `n ∉ A` is introduced by some covering extension `(cutOrder D R).Atom A B`.
- `canStart_iff_added` and `canStart_iff`: `CanStart A n` holds iff `n` is ready at `A` and
  `A ∪ {n}` is realizable, equivalently iff some tuple in `jointLower R (D.atCut A.closed R)`
  admits `n`.
- `newly_possible_iff`: after a covering step `A → B` adding `n`, a node `k` becomes newly
  startable (`CanStart B k ∧ ¬ CanStart A k`) iff `CanStart B k` and `n` directly feeds `k`
  (`D.Earlier n k`).
- `still_possible_iff`: a cut-level existential realizability characterization—when `n ≠ k`
  and `CanStart A k`, `k` satisfies `CanStart B k` at the covering cut `B = A ∪ {n}` iff a
  single joint frontier record in `jointLower R (D.atCut A.closed R)` simultaneously admits
  both `n` and `k`. Because each cut (`A`, `B`, and `B ∪ {k}`) only requires some realizing
  past assignment and may re-select it independently, this does not guarantee that a single
  already-chosen run on `A` or `B` can be continued.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u} {D : Diagram P N} {R : Law P V}

/-- Node `n` can start immediately after live cut `A` when `n` is not yet in `A` and some
covering one-step extension `B` of `A` in `cutOrder D R` contains `n`. -/
def CanStart (A : LiveCut D R) (n : N) : Prop :=
  ¬ A.holds n ∧ ∃ B : LiveCut D R, (cutOrder D R).Atom A B ∧ B.holds n

private theorem cutRealized_congr (D : Diagram P N) (R : Law P V) {C₁ C₂ : N → Prop}
    (heq : ∀ m, C₁ m ↔ C₂ m) :
    (∃ hc : D.Closed C₁, ∃ y, D.atCut hc R y) ↔
      (∃ hc : D.Closed C₂, ∃ y, D.atCut hc R y) := by
  have h : C₁ = C₂ := funext fun m => propext (heq m)
  cases h
  exact Iff.rfl

private theorem exists_atCut_congr (D : Diagram P N) (R : Law P V) {C₁ C₂ : N → Prop}
    (heq : ∀ m, C₁ m ↔ C₂ m) (hc₂ : D.Closed C₂) :
    (∃ hc₁ : D.Closed C₁, ∃ y, D.atCut hc₁ R y) ↔ ∃ y, D.atCut hc₂ R y := by
  have h : C₁ = C₂ := funext fun m => propext (heq m)
  cases h
  constructor
  · rintro ⟨_, hy⟩
    exact hy
  · intro hy
    exact ⟨hc₂, hy⟩

/-- Any covering step `A → B` introducing `n ∉ A` witnesses that `n` is ready at `A` and
that `B` is precisely `A ∪ {n}`. -/
theorem atom_added (hw : WellFounded D.Earlier) {A B : LiveCut D R}
    (h : (cutOrder D R).Atom A B) {n : N} (hn : B.holds n) (hna : ¬ A.holds n) :
    D.Ready A.holds n ∧ ∀ m, B.holds m ↔ A.holds m ∨ m = n := by
  rcases cut_atom_at hw h hn hna with ⟨hsrc, hB⟩
  exact ⟨⟨hna, hsrc⟩, hB⟩

/-- `n` can start after `A` iff `n` is ready at `A` and `A ∪ {n}` is closed and realizable
under `R`. -/
theorem canStart_iff_added (hw : WellFounded D.Earlier) (A : LiveCut D R) (n : N) :
    CanStart A n ↔
      D.Ready A.holds n ∧ ∃ hc : D.Closed (fun m => A.holds m ∨ m = n), ∃ y, D.atCut hc R y := by
  constructor
  · rintro ⟨hna, B, hatom, hBn⟩
    rcases atom_added hw hatom hBn hna with ⟨hready, hB⟩
    exact ⟨hready, (cutRealized_congr D R hB).mp ⟨B.closed, B.realized⟩⟩
  · rintro ⟨hready, hc, hy⟩
    let B : LiveCut D R := {
      holds := fun m => A.holds m ∨ m = n
      closed := hc
      realized := hy
    }
    exact ⟨hready.1, B, (cut_atom_iff hw A B).mpr ⟨n, hready.1, hready.2, fun _ => Iff.rfl⟩,
      Or.inr rfl⟩

/-- `n` can start after `A` iff some joint frontier record `x` in
`jointLower R (D.atCut A.closed R)` admits `n`. -/
theorem canStart_iff (hw : WellFounded D.Earlier) (A : LiveCut D R) (n : N) :
    CanStart A n ↔ ∃ x, jointLower R (D.atCut A.closed R) x ∧ D.Admits R x n :=
  (canStart_iff_added hw A n).trans (D.add_one_iff A.closed R n)

/-- Order-theoretic characterization of `CanStart`: `n` can start after `A` iff `n` is ready
at `A` and some live cut `Y ≥ A` contains `n`. -/
theorem canStart_iff_compatible (hw : WellFounded D.Earlier) (A : LiveCut D R) (n : N) :
    CanStart A n ↔
      D.Ready A.holds n ∧ ∃ Y : LiveCut D R, (cutOrder D R).le A Y ∧ Y.holds n := by
  constructor
  · rintro ⟨hna, B, hatom, hBn⟩
    exact ⟨(atom_added hw hatom hBn hna).1, B, hatom.1, hBn⟩
  · rintro ⟨hready, Y, hAY, hYn⟩
    rcases cut_insert_below hAY hYn hready.1 hready.2 with ⟨B, hAB, _, hB⟩
    exact ⟨hready.1, B, hAB, (hB n).mpr (Or.inr rfl)⟩

/-- Convexity of `CanStart · n` in `cutOrder D R`: for this fixed diagram and local law where
each node occurs at most once, prerequisites ready at `A` persist up to `B`, while `C` ensures
`n` has not yet occurred and still admits a common extension `Y ≥ C ≥ B`. Thus an option once
lost cannot become startable again at a larger cut, and a newly startable node was not startable
at any sub-cut. -/
theorem canStart_between (hw : WellFounded D.Earlier) {A B C : LiveCut D R} {n : N}
    (hab : (cutOrder D R).le A B) (hbc : (cutOrder D R).le B C)
    (ha : CanStart A n) (hc : CanStart C n) : CanStart B n := by
  rcases (canStart_iff_compatible hw A n).mp ha with ⟨hreadyA, _⟩
  rcases (canStart_iff_compatible hw C n).mp hc with ⟨hreadyC, Y, hCY, hYn⟩
  exact (canStart_iff_compatible hw B n).mpr
    ⟨⟨fun hBn => hreadyC.1 (hbc n hBn), fun i => hab (D.src n i) (hreadyA.2 i)⟩,
      Y, (cutOrder D R).trans hbc hCY, hYn⟩

/-- After a covering step `A → B` adding `n`, node `k` becomes newly able to start
(`CanStart B k ∧ ¬ CanStart A k`) iff `k` can start at `B` and `n` directly supplies `k`
(`D.Earlier n k`). -/
theorem newly_possible_iff (hw : WellFounded D.Earlier) {A B : LiveCut D R}
    (h : (cutOrder D R).Atom A B) {n : N} (hn : B.holds n) (hna : ¬ A.holds n) (k : N) :
    (CanStart B k ∧ ¬ CanStart A k) ↔ (CanStart B k ∧ D.Earlier n k) := by
  rcases atom_added hw h hn hna with ⟨_, hB⟩
  constructor
  · rintro ⟨hBk, hnotAk⟩
    refine ⟨hBk, Classical.byContradiction fun hnotEar => hnotAk ?_⟩
    rcases hBk with ⟨hnotBk, C, hBC, hCk⟩
    rcases atom_added hw hBC hCk hnotBk with ⟨hreadyB, _⟩
    have hnotAholds : ¬ A.holds k := fun hAk => hnotBk ((hB k).mpr (Or.inl hAk))
    have hsrcA : ∀ i, A.holds (D.src k i) := by
      intro i
      rcases (hB (D.src k i)).mp (hreadyB.2 i) with hA | hEq
      · exact hA
      · exact False.elim (hnotEar ⟨i, hEq⟩)
    rcases cut_insert_below (A := A) (B := C) ((cutOrder D R).trans h.1 hBC.1)
        hCk hnotAholds hsrcA with ⟨A', hAA', _, hA'⟩
    exact ⟨hnotAholds, A', hAA', (hA' k).mpr (Or.inr rfl)⟩
  · rintro ⟨hBk, hEar⟩
    refine ⟨hBk, fun hAk => ?_⟩
    rcases hEar with ⟨i, hi⟩
    have hsrc : A.holds (D.src k i) := ((canStart_iff_added hw A k).mp hAk).1.2 i
    rw [hi] at hsrc
    exact hna hsrc

/-- Cut-level existential realizability at the covering cut `B = A ∪ {n}`: when `n ≠ k` and
`CanStart A k`, `CanStart B k` holds iff a single joint frontier record `x` in
`jointLower R (D.atCut A.closed R)` simultaneously admits both `n` and `k`. Each cut (`A`,
`B`, and `B ∪ {k}`) may re-select its own realizing past assignment; this characterizes
cut-level realizability rather than guaranteeing that a single fixed run can continue. -/
theorem still_possible_iff (hw : WellFounded D.Earlier) {A B : LiveCut D R}
    (h : (cutOrder D R).Atom A B) {n : N} (hn : B.holds n) (hna : ¬ A.holds n)
    {k : N} (hk : CanStart A k) (hne : n ≠ k) :
    CanStart B k ↔
      ∃ x, jointLower R (D.atCut A.closed R) x ∧ D.Admits R x n ∧ D.Admits R x k := by
  rcases atom_added hw h hn hna with ⟨hreadyAn, hB⟩
  have hreadyAk : D.Ready A.holds k := ((canStart_iff_added hw A k).mp hk).1
  have hreadyBk : D.Ready B.holds k := by
    refine ⟨fun hBk => ?_, fun i => h.1 (D.src k i) (hreadyAk.2 i)⟩
    rcases (hB k).mp hBk with hAk | hkn
    · exact hreadyAk.1 hAk
    · exact hne hkn.symm
  let U : N → Prop := fun m => m = n ∨ m = k
  have hU : ∀ m, U m → D.Ready A.holds m := by
    intro m hm
    rcases hm with rfl | rfl
    · exact hreadyAn
    · exact hreadyAk
  have hEq : ∀ m, (B.holds m ∨ m = k) ↔ (A.holds m ∨ U m) := by
    intro m
    constructor
    · rintro (hBm | rfl)
      · rcases (hB m).mp hBm with hAm | rfl
        · exact Or.inl hAm
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (hAm | hUm)
      · exact Or.inl ((hB m).mpr (Or.inl hAm))
      · rcases hUm with rfl | rfl
        · exact Or.inl hn
        · exact Or.inr rfl
  have hdrop :
      (D.Ready B.holds k ∧ ∃ hc : D.Closed (fun m => B.holds m ∨ m = k), ∃ y, D.atCut hc R y) ↔
        ∃ hc : D.Closed (fun m => B.holds m ∨ m = k), ∃ y, D.atCut hc R y :=
    ⟨fun hBk => hBk.2, fun hBk => ⟨hreadyBk, hBk⟩⟩
  refine (canStart_iff_added hw B k).trans
    (hdrop.trans
      ((exists_atCut_congr D R hEq (D.ready_closed A.closed hU)).trans
        ((D.add_set_iff A.closed R hU).trans ?_)))
  constructor
  · rintro ⟨x, hx, hadm⟩
    exact ⟨x, hx, hadm n (Or.inl rfl), hadm k (Or.inr rfl)⟩
  · rintro ⟨x, hx, hadmn, hadmk⟩
    refine ⟨x, hx, fun m hm => ?_⟩
    rcases hm with rfl | rfl
    · exact hadmn
    · exact hadmk

end Intrinsic.Formation
