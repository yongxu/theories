import NextEvent
import CutSelection
import SquareEvents

/-!
# JointSquare: Commuting Cut Squares and Unforgettable Shared History

Working inside a fixed well-founded formation diagram `D : Diagram P N` under a relational
formation law `R : Law P V` — without assuming `((cutOrder D R).steps).Laws`, determinism,
finiteness, or any pre-fixed past assignment — this module connects commuting one-step
squares in `cutOrder D R` directly to shared-history correlations on the realized cut supply
`D.atCut A.closed R`:

- `square_iff_common`: given two covering steps `A → B` (adding `n ∉ A`) and `A → C`
  (adding `k ∉ A`) with `n ≠ k`, there exists a common covering successor `F` closing the
  square (`B → F` and `C → F`) if and only if some single joint frontier record in
  `jointLower R (D.atCut A.closed R)` simultaneously admits both `n` and `k`.
- `sameStep_of_common`: whenever such a joint frontier record exists, the constructed
  common successor `F` exhibits `System.SameStep.opposite` identifying `A → B` with `C → F`
  in `(cutOrder D R).steps`, without requiring `D.Laws` on the whole system.
- `failed_square_detects_correlation`: when `n` and `k` have disjoint immediate input nodes
  (`∀ i j, D.src n i ≠ D.src k j`), they may still share deeper history inside `A`. If no
  common covering successor `F` exists, then `D.Frontier A.holds` is nonempty and, as
  witnessed via `forget_fails_iff`, there exists an externally attached well-founded
  downstream test diagram `E` with named positions that is fed by
  `recombine (D.atCut A.closed R)` but not by `D.atCut A.closed R` (this theorem does not
  assert that `E` is already a subdiagram contained in `D`): the failed square witnesses an
  unforgettable cross-frontier correlation.
- `square_of_safeCuts`: consequently, whenever `SafeCuts R` holds, any two covering steps
  from `A` whose added nodes have disjoint immediate inputs always close to a common
  covering successor `F`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V N : Type u} {P : S → Type u} {D : Diagram P N} {R : Law P V}

/-- Two distinct covering steps `A → B` (adding `n`) and `A → C` (adding `k`) close to a
common covering successor `F` iff a single joint frontier record in
`jointLower R (D.atCut A.closed R)` simultaneously admits both `n` and `k`. -/
theorem square_iff_common (hw : WellFounded D.Earlier) {A B C : LiveCut D R}
    (hab : (cutOrder D R).Atom A B) (hac : (cutOrder D R).Atom A C)
    {n k : N} (hn : B.holds n) (hna : ¬ A.holds n) (hk : C.holds k) (hka : ¬ A.holds k)
    (hne : n ≠ k) :
    (∃ F : LiveCut D R, (cutOrder D R).Atom B F ∧ (cutOrder D R).Atom C F) ↔
      ∃ x, jointLower R (D.atCut A.closed R) x ∧ D.Admits R x n ∧ D.Admits R x k := by
  rcases atom_added hw hab hn hna with ⟨hreadyAn, hB⟩
  rcases atom_added hw hac hk hka with ⟨_, hC⟩
  have hknB : ¬ B.holds k := fun hBk =>
    Or.elim ((hB k).mp hBk) hka (fun hEq => hne hEq.symm)
  have hnC : ¬ C.holds n := fun hCn =>
    Or.elim ((hC n).mp hCn) hna hne
  refine Iff.trans ?_ (still_possible_iff hw hab hn hna ⟨hka, C, hac, hk⟩ hne)
  constructor
  · rintro ⟨F, hBF, hCF⟩
    exact ⟨hknB, F, hBF, hCF.1 k hk⟩
  · rintro ⟨_, F, hBF, hFk⟩
    rcases atom_added hw hBF hFk hknB with ⟨_, hF⟩
    refine ⟨F, hBF, (cut_atom_iff hw C F).mpr
      ⟨n, hnC, fun i => hac.1 (D.src n i) (hreadyAn.2 i), ?_⟩⟩
    intro m
    constructor
    · intro hFm
      rcases (hF m).mp hFm with hBm | rfl
      · rcases (hB m).mp hBm with hAm | rfl
        · exact Or.inl ((hC m).mpr (Or.inl hAm))
        · exact Or.inr rfl
      · exact Or.inl hk
    · rintro (hCm | rfl)
      · rcases (hC m).mp hCm with hAm | rfl
        · exact (hF m).mpr (Or.inl ((hB m).mpr (Or.inl hAm)))
        · exact hFk
      · exact (hF _).mpr (Or.inl hn)

/-- From a common joint frontier witness admitting both `n` and `k`, construct a common
covering successor `F` and witness `System.SameStep.opposite` identifying `A → B` with
`C → F` in `(cutOrder D R).steps` (without assuming `Laws` on the whole system). -/
theorem sameStep_of_common (hw : WellFounded D.Earlier) {A B C : LiveCut D R}
    (hab : (cutOrder D R).Atom A B) (hac : (cutOrder D R).Atom A C)
    {n k : N} (hn : B.holds n) (hna : ¬ A.holds n) (hk : C.holds k) (hka : ¬ A.holds k)
    (hne : n ≠ k)
    (hcom : ∃ x, jointLower R (D.atCut A.closed R) x ∧ D.Admits R x n ∧ D.Admits R x k) :
    ∃ F : LiveCut D R,
      (cutOrder D R).Atom B F ∧ (cutOrder D R).Atom C F ∧
        (cutOrder D R).steps.SameStep A B C F := by
  rcases (square_iff_common hw hab hac hn hna hk hka hne).mpr hcom with ⟨F, hBF, hCF⟩
  rcases atom_added hw hac hk hka with ⟨_, hC⟩
  have hBC : B ≠ C := by
    intro hEq
    cases hEq
    rcases (hC n).mp hn with hAn | hnk
    · exact hna hAn
    · exact hne hnk
  exact ⟨F, hBF, hCF, System.SameStep.opposite hab hac hBC hBF hCF⟩

/-- If two covering steps `A → B` (adding `n`) and `A → C` (adding `k`) have disjoint
immediate input nodes (`∀ i j, D.src n i ≠ D.src k j`) yet fail to close to a common
covering successor `F`, then the frontier `D.Frontier A.holds` is nonempty and forgetting
cross-frontier correlation at `A` loses downstream precision: some well-founded downstream
diagram `E` is fed by `recombine (D.atCut A.closed R)` but not by `D.atCut A.closed R`. -/
theorem failed_square_detects_correlation (hw : WellFounded D.Earlier) {A B C : LiveCut D R}
    (hab : (cutOrder D R).Atom A B) (hac : (cutOrder D R).Atom A C)
    {n k : N} (hn : B.holds n) (hna : ¬ A.holds n) (hk : C.holds k) (hka : ¬ A.holds k)
    (hne : n ≠ k)
    (hdis : ∀ (i : P (D.op n)) (j : P (D.op k)), D.src n i ≠ D.src k j)
    (hno : ¬ ∃ F : LiveCut D R, (cutOrder D R).Atom B F ∧ (cutOrder D R).Atom C F) :
    Nonempty (D.Frontier A.holds) ∧
      ∃ (M : Type u) (E : Diagram (NamedPorts P (D.Frontier A.holds)) M),
        WellFounded E.Earlier ∧
          MayFeed R (recombine (D.atCut A.closed R)) E ∧ ¬ MayFeed R (D.atCut A.closed R) E := by
  classical
  rcases (canStart_iff hw A n).mp ⟨hna, B, hab, hn⟩ with ⟨x', hx', hxn'⟩
  rcases (jointLower_iff R (D.atCut A.closed R) x').mp hx' with ⟨x, hx, Qx, hQx, hx'x⟩
  have hxn : D.Admits R x n := D.admits_of_simulates hQx hx'x hxn'
  rcases (canStart_iff hw A k).mp ⟨hka, C, hac, hk⟩ with ⟨y', hy', hyk'⟩
  rcases (jointLower_iff R (D.atCut A.closed R) y').mp hy' with ⟨y, hy, Qy, hQy, hy'y⟩
  have hyk : D.Admits R y k := D.admits_of_simulates hQy hy'y hyk'
  let z : D.Frontier A.holds → V := fun j =>
    if ∃ i : P (D.op n), D.src n i = j.val then x j else y j
  have hz : recombine (D.atCut A.closed R) z := by
    intro j
    by_cases hj : ∃ i : P (D.op n), D.src n i = j.val
    · refine ⟨x, hx, ?_⟩
      dsimp only [z]
      exact (if_pos hj).symm
    · refine ⟨y, hy, ?_⟩
      dsimp only [z]
      exact (if_neg hj).symm
  have hzn : D.Admits R z n := by
    rcases hxn with ⟨hrn, vn, hvn⟩
    have hfun : (fun i => z (D.sources hrn i)) = fun i => x (D.sources hrn i) := by
      funext i
      dsimp only [z]
      have hi : ∃ i' : P (D.op n), D.src n i' = (D.sources hrn i).val := ⟨i, rfl⟩
      exact if_pos hi
    refine ⟨hrn, vn, ?_⟩
    rw [hfun]
    exact hvn
  have hzk : D.Admits R z k := by
    rcases hyk with ⟨hrk, vk, hvk⟩
    have hfun : (fun j => z (D.sources hrk j)) = fun j => y (D.sources hrk j) := by
      funext j
      dsimp only [z]
      have hj : ¬ ∃ i : P (D.op n), D.src n i = (D.sources hrk j).val := by
        rintro ⟨i, hi⟩
        exact hdis i j hi
      exact if_neg hj
    refine ⟨hrk, vk, ?_⟩
    rw [hfun]
    exact hvk
  have hznot : ¬ jointLower R (D.atCut A.closed R) z := fun hzl =>
    hno ((square_iff_common hw hab hac hn hna hk hka hne).mpr ⟨z, hzl, hzn, hzk⟩)
  have hneFr : Nonempty (D.Frontier A.holds) :=
    Classical.byContradiction fun hemp => by
      have hzx : z = x := funext fun j => False.elim (hemp ⟨j⟩)
      apply hznot
      rw [hzx]
      exact ⟨x, hx, fun _ _ _ hf => hf⟩
  have hnosim : ¬ ∃ w, D.atCut A.closed R w ∧ ∃ Q, Simulates R R Q ∧ ∀ j, Q (z j) (w j) :=
    fun h => hznot ((jointLower_iff R (D.atCut A.closed R) z).mpr h)
  exact ⟨hneFr, (forget_fails_iff R (D.atCut A.closed R) (Or.inl hneFr)).mpr ⟨z, hz, hnosim⟩⟩

/-- Under `SafeCuts R`, any two covering steps `A → B` (adding `n`) and `A → C` (adding `k`)
whose added nodes have disjoint immediate input nodes always close to a common covering
successor `F`. -/
theorem square_of_safeCuts (hsafe : SafeCuts R) (hw : WellFounded D.Earlier)
    {A B C : LiveCut D R} (hab : (cutOrder D R).Atom A B) (hac : (cutOrder D R).Atom A C)
    {n k : N} (hn : B.holds n) (hna : ¬ A.holds n) (hk : C.holds k) (hka : ¬ A.holds k)
    (hne : n ≠ k)
    (hdis : ∀ (i : P (D.op n)) (j : P (D.op k)), D.src n i ≠ D.src k j) :
    ∃ F : LiveCut D R, (cutOrder D R).Atom B F ∧ (cutOrder D R).Atom C F := by
  refine Classical.byContradiction fun hno => ?_
  rcases failed_square_detects_correlation hw hab hac hn hna hk hka hne hdis hno with
    ⟨hneFr, M, E, hwE, hrecE, hnotE⟩
  exact hnotE ((hsafe N D hw A.holds A.closed hneFr M E hwE).mp hrecE)

end Intrinsic.Formation
