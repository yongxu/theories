import LongGuarantee

/-! On the same clock, compare keeping the meter and declining to read.
There is no advance warning of when the attempts will stop. -/
set_option autoImplicit false
namespace InTime
open Composite JointDecision.Attempts LateRead Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]

/-- Above the protected optimum it is already too late to fix just
the long script. Some single outcome admits all three histories. -/
theorem cannotRescue (fr : d.Free) (M : Fixed Y) {f g : Y → Plan G}
    (high : 23/30 < mixed d M M 1 f g) :
    ∃ o, possible M 1 o = univ ∧ ∀ plan : Plan G,
      ∃ i, 0 < chances M 1 o i ∧ ¬ reacts d powers 2 (history i) plan := by
  have large : ∃ o, 2 < (possible M 1 o).card := by
    by_contra! small
    have h := shortBound fr M 1 ((slack fr M 1 1 2).mpr small) f
    have u := knownUpper fr M zero_le_one le_rfl false g
    norm_num [slots] at u
    unfold mixed at high
    linarith
  obtain ⟨o, tooMany⟩ := large
  have full := eq_univ_of_card (s := possible M 1 o) (by
    have b := card_le_univ (possible M 1 o)
    simp only [Fintype.card_fin] at b ⊢
    omega)
  refine ⟨o, full, fun plan => ?_⟩
  by_contra! all
  have sub : possible M 1 o ⊆ wins d 2 plan := fun i hi =>
    (winIff ..).mpr (all i ((possibleIff ..).mp hi))
  exact (not_le_of_gt tooMany) ((card_le_card sub).trans (capacity fr 2 plan))

private theorem prefixPath (L : Script G) (s : State G) (k : Nat) :
    path s k (fixed L) = L.take k := by
  induction k generalizing L s with
  | zero => simp [path]
  | succ k ih =>
    rcases L with _ | ⟨⟨a,b⟩,L⟩
    · simp [fixed, path]
    · simp only [fixed, path, ite_self, ih, List.take_succ_cons]

/-- One blind plan, cut off at either deadline. At five slots it
covers histories 2 and 4, at six it also covers history 6. -/
theorem sameBlindPlan (fr : d.Free) :
    ∃ p, wins d (5-3) p = {0, 1} ∧ wins d (6-3) p = univ := by
  let L := [history 0, history 1, history 2]
  refine ⟨fixed (trials d L), ?_, ?_⟩
  · ext i
    rw [winIff, reacts, prefixPath]
    change solvesAt d powers (history i) (trials d [history 0, history 1]) ↔ _
    rw [selected fr (by decide)]
    simp [history.injective.eq_iff]
  · ext i
    rw [winIff, reacts, prefixPath]
    change solvesAt d powers (history i) (trials d [history 0, history 1, history 2]) ↔ _
    rw [selected fr (by decide)]
    fin_cases i <;> simp

end
end InTime
