import InTime

/-! There are two distinct objectives even for the same terminal task.
Must the history already served by the old rule stay covered? -/
set_option autoImplicit false
namespace InTime
open Composite JointDecision.Attempts LateRead Finset
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]

def keeps (d : Two G) (M : Fixed Y) (k : ℝ) (act : Y → Plan G) :=
  ∀ o, 0 < chances M k o 0 → reacts d powers 2 (history 0) (act o)

def protectedMean (k : ℝ) := 2/3 + 4*k/15

private theorem respectful (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (lt : k < 1)
    (act : Y → Plan G) (safe : keeps d M k act) (o : Y) :
    (∑ i ∈ wins d 2 (act o), chances M k o i) ≤
      chances M k o 0 + max (chances M k o 1) (chances M k o 2) := by
  let p := chances M k o
  let S := wins d 2 (act o)
  have pos (i : Fin 3) : 0 ≤ p i := LateRead.nonneg _ (M.psd o) _ lo lt.le
  by_cases seen : (possible M k o).Nonempty
  · have zero : 0 ∈ S := (winIff ..).mpr (safe o ((possibleIff ..).mp (by
      rw [allThree M lo lt o seen]; exact mem_univ _)))
    have only : 1 ∉ S ∨ 2 ∉ S := by
      by_contra! both
      have full : S = univ := eq_univ_of_forall fun i => by
        rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
        · exact zero
        · exact both.1
        · exact both.2
      have small : S.card ≤ 2 := capacity fr _ _
      simp [full] at small
    change (∑ i ∈ S, p i) ≤ p 0 + max (p 1) (p 2)
    rcases only with h | h
    · have sub : S ⊆ {0, 2} := fun i hi => by
        have ne : i ≠ 1 := fun e => h (e ▸ hi)
        fin_cases i <;> simp_all
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pos i) ?_
      rw [sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      exact add_le_add_right (le_max_right _ _) _
    · have sub : S ⊆ {0, 1} := fun i hi => by
        have ne : i ≠ 2 := fun e => h (e ▸ hi)
        fin_cases i <;> simp_all
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pos i) ?_
      rw [sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      exact add_le_add_right (le_max_left _ _) _
  · have z (i : Fin 3) : chances M k o i = 0 :=
      le_antisymm (le_of_not_gt (fun h => seen ⟨i, (possibleIff ..).mpr h⟩)) (pos i)
    simp [z]

private theorem verticalBound (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (o : Y) :
    max (chances M k o 1) (chances M k o 2) ≤
      (chances M k o 1 + chances M k o 2) / 2 + 4*k/5 * a (M.E o) := by
  have e : chances M k o 1 - chances M k o 2 = 8*k/5 * dot (M.E o) vertical := by
    rw [chances, chances, probForm, probForm]
    norm_num [phase, Matrix.cons_val_two, port, dot, vertical, ContactRepair.mark, AfterLoss.alone]
    ring
  obtain ⟨l, r⟩ := abs_le.mp (LateRead.support _ (M.psd o) vertical)
  exact max_le (by linarith only [e, mul_le_mul_of_nonneg_left r lo])
    (by linarith only [e, mul_le_mul_of_nonneg_left l lo])

theorem keepUpper (fr : d.Free) (M : Fixed Y) {k : ℝ} (lo : 0 ≤ k) (lt : k < 1)
    (act : Y → Plan G) (safe : keeps d M k act) :
    score d M k 2 act ≤ protectedMean k := by
  have h := sum_le_sum (s := univ) (fun o _ =>
    (respectful fr M lo lt act safe o).trans
      (add_le_add le_rfl (verticalBound M lo o)))
  have norm (i : Fin 3) : ∑ o, chances M k o i = 1 := totalProb M k _
  have unit : ∑ o, a (M.E o) = 1 := totalMass M ContactEcho.bath
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_add_distrib, ← mul_sum,
    norm, norm, norm, unit] at h
  unfold protectedMean score
  linarith only [h]

/-- Always attempt the old pair and use the vertical readout to choose the other. -/
theorem keepExact (fr : d.Free) (k : ℝ) :
    ∃ act, keeps d (project vertical) k act ∧
      score d (project vertical) k 2 act = protectedMean k := by
  obtain ⟨act, ok, eq⟩ := execute fr (project vertical) k false (fun b => if b then 2 else 1)
  refine ⟨act, ?_, eq.trans ?_⟩
  · intro o _
    rw [← winIff, show wins d 2 (act o) = _ from ok o]
    cases o <;> simp [targets]
  · norm_num [column, chances, Fintype.sum_bool, Fin.sum_univ_three, axisProb, phase, Matrix.cons_val_two, port,
      ContactRepair.mark, AfterLoss.alone, vertical, ContactEcho.opp, protectedMean]
    ring

theorem mustLose (fr : d.Free) (M : Fixed Y) {k : ℝ} (pos : 0 < k) (lt : k < 1)
    (act : Y → Plan G) (best : score d M k 2 act = (2+k)/3) :
    ∃ o, 0 < chances M k o 0 ∧ ¬ reacts d powers 2 (history 0) (act o) := by
  by_contra! no
  have h := keepUpper fr M pos.le lt act no
  unfold protectedMean at h
  linarith

end
end InTime
