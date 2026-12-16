import TenPossibleMarks

/-! One old purpose can be supported by a growth path with at
most two additions. Count how many possible marks it could exclude,
also counting an intermediate which is not itself requested. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

structure Growth (g : Uses) where
  script : Script M
  add : adding stock script
  time : script.length ≤ 2
  covers : g.val ⊆ run stock script

theorem hasGrowth (g : Uses) : Nonempty (Growth g) := by
  obtain ⟨L,b,goal⟩ := g.property
  obtain ⟨A,add,len,e⟩ := harvest (Subset.refl stock) L
  exact ⟨⟨A,add,len.trans b,by rw [e];exact (goal.trans (endSub ..)).trans subset_union_right⟩⟩

variable {g : Uses}
def gained (h : Growth g) := run stock h.script \ stock

theorem atMostTwo (h : Growth g) : (gained h).card ≤ 2 := by
  rw [gained,card_sdiff_of_subset (JointDecision.Attempts.Futures.sizeOf h.add).2,(JointDecision.Attempts.Futures.sizeOf h.add).1]
  simpa using h.time

/- A pair of marks on any one growth path must both be
first-round products. Only this small product test uses the group. -/
set_option maxHeartbeats 3000000 in
theorem earlyTogether : ∀ a ∈ marks, ∀ b ∈ marks,
    canMake stock a → canMake (insert a stock) b → a ∈ expanded ∧ b ∈ expanded := by
  decide

theorem atMostOneMark (h : Growth g) (late : ¬gained h ⊆ expanded) :
    (marks ∩ gained h).card ≤ 1 := by
  by_contra! bad
  obtain ⟨x,m,y,n,ne⟩ := one_lt_card.mp bad
  obtain ⟨mx,vx⟩ := mem_inter.mp m
  obtain ⟨my,vy⟩ := mem_inter.mp n
  obtain ⟨hasX,absX⟩ := mem_sdiff.mp vx
  obtain ⟨hasY,absY⟩ := mem_sdiff.mp vy
  have two : gained h = {x,y} := by
    refine (eq_of_subset_of_card_le (insert_subset vx (singleton_subset_iff.mpr vy)) ?_).symm
    simpa [ne] using atMostTwo h
  apply late
  rw [two,insert_subset_iff,singleton_subset_iff]
  rcases lastTwo ne absX absY h.time h.add hasX hasY with ⟨a,b⟩|⟨a,b⟩
  · exact earlyTogether x mx y my a b
  exact (earlyTogether y my x mx a b).symm

def charge (t : State M) (z : M) : ℕ :=
  if z ∈ t then if t ⊆ expanded then 1 else 2 else 0

def need (z : M) : ℕ := if z ∈ otherMarks then 1 else 2

theorem chargeSum (h : Growth g) : ∑ z ∈ marks, charge (gained h) z ≤ 2 := by
  unfold charge
  rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
  split
  · rw [mul_one];exact (card_le_card inter_subset_right).trans (atMostTwo h)
  next no => have k := atMostOneMark h no;omega

theorem fifteen : ∑ z ∈ marks, need z = 15 := by decide

/-- This is a count of exclusions, not a measure of value.
In a list of seven the same purpose can be repeated any number
of times up to the length of the list. -/
theorem under {I : Type} [Fintype I] (small : Fintype.card I ≤ 7)
    {v : I → Uses} (f : ∀ i, Growth (v i)) :
    ∃ z ∈ marks, (∑ i, charge (gained (f i)) z) < need z := by
  by_contra! excess
  have bound := sum_le_sum excess
  rw [fifteen,sum_comm] at bound
  have upper := sum_le_sum (s := (univ : Finset I)) (fun i _ => chargeSum (f i))
  rw [sum_const,card_univ,smul_eq_mul] at upper
  omega

end InTime.Arrivals.Remainder
