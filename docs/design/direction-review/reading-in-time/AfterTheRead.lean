import CallAudit
import InTime

/-!
With three histories, even a failed run identifies its origin at an
optimal two-attempt policy, given the initial answer and its feedback.
This says nothing yet about the state damage on a failed branch.
-/
set_option autoImplicit false
namespace InTime
open Composite JointDecision.Hidden JointDecision.Attempts LateRead Finset
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {Y : Type} [Fintype Y]
  {M : Fixed Y} {k : ℝ} {act : Y → Plan G}

/-- If a possible branch fails and there is room for one more success,
replace the plan for just this answer, keeping all previous successes. -/
theorem noSpare (fr : d.Free) (best : ∀ alt, score d M k 2 alt ≤ score d M k 2 act)
    {y : Y} {i : Fin 3} (seen : 0 < chances M k y i) (miss : i ∉ wins d 2 (act y)) :
    2 ≤ (wins d 2 (act y)).card := by
  classical
  by_contra! small
  have room : (insert i (wins d 2 (act y))).card ≤ 2 := by
    rw [card_insert_of_notMem miss]
    omega
  obtain ⟨plan, more⟩ := implement fr _ _ room
  let alt := fun z => if z = y then plan else act z
  apply (not_lt.mpr (best alt))
  apply div_lt_div_of_pos_right _ (by norm_num)
  have gain : (∑ j ∈ wins d 2 (act y), chances M k y j) <
      ∑ j ∈ wins d 2 (alt y), chances M k y j := by
    rw [show alt y = plan from if_pos rfl, more, sum_insert miss]
    exact lt_add_of_pos_left _ seen
  apply sum_lt_sum
  · intro z _
    by_cases eq : z = y
    · exact eq.symm ▸ gain.le
    · simp [alt, eq]
  · exact ⟨y, mem_univ _, gain⟩

/-- The second history need not even have positive weight. On a possible
branch the actual answer and trace together single out the history. -/
theorem identifies (fr : d.Free) (best : ∀ alt, score d M k 2 alt ≤ score d M k 2 act)
    {y : Y} {i j : Fin 3} (seen : 0 < chances M k y i)
    (eq : heard (scene d powers (history i)) 2 (act y) =
      heard (scene d powers (history j)) 2 (act y)) : i = j := by
  have missing := mt (blocks fr) spaced
  by_cases first : i ∈ wins d 2 (act y)
  · exact history.injective (noFalseTwin fr missing ((winIff ..).mp first) eq)
  by_cases second : j ∈ wins d 2 (act y)
  · exact history.injective (noFalseTwin fr missing ((winIff ..).mp second) eq.symm).symm
  by_contra ne
  have large := noSpare fr best seen first
  have sub : wins d 2 (act y) ⊆ (univ.erase i).erase j := by
    intro x mem
    exact mem_erase.mpr ⟨fun e => second (e ▸ mem),
      mem_erase.mpr ⟨fun e => first (e ▸ mem), mem_univ _⟩⟩
  have b := card_le_card sub
  rw [card_erase_of_mem (show j ∈ univ.erase i from mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩),
    card_erase_of_mem (mem_univ i)] at b
  simp at b
  omega

theorem optimumIdentifies (fr : d.Free) (lo : 0 ≤ k) (hi : k ≤ 1)
    (best : score d M k 2 act = (2 + k) / 3) {y : Y} {i j : Fin 3}
    (seen : 0 < chances M k y i)
    (eq : heard (scene d powers (history i)) 2 (act y) =
      heard (scene d powers (history j)) 2 (act y)) : i = j := by
  refine identifies fr (M := M) (k := k) (act := act) ?_ seen eq
  intro alt
  rw [best]
  simpa [slots] using knownUpper fr M lo hi false alt

end
end InTime
