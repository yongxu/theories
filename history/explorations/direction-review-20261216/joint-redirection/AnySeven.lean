import CountingWhatCanFail

/-! Any seven previously attainable positive requests at deadline
two can be granted along with the two later choices and subsequent
loss of order information. No earlier deadline is required here. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
variable {g : Uses} {z w : M}

theorem notUsed (out : z ∉ insert w stock) (f : Growth g)
    (absent : z ∉ gained f) : serves (insert z (insert w stock)) (insert w stock) g.val 2 := by
  rw [servesComm]
  exact canBypass (subset_insert ..) out f.add f.time f.covers
    (fun h => absent (mem_sdiff.mpr ⟨h,fun m => out (mem_insert_of_mem m)⟩))

theorem coverOne (m : z ∈ freeMarks) (f : Growth g) (here : z ∈ gained f)
    (early : gained f ⊆ expanded) :
    ∃ w ∈ expanded, canLeave (insert w stock) z ∧
      serves (insert z (insert w stock)) (insert w stock) g.val 2 := by
  have other : ∃ w ∈ expanded, w ≠ z ∧ gained f ⊆ ({z,w} : State M) := by
    by_cases sub : gained f ⊆ {z}
    · have no := (mem_sdiff.mp here).2
      exact ⟨sr 4,by decide,fun eq => no (eq ▸ (by decide : sr 4 ∈ stock)),
        sub.trans (singleton_subset_iff.mpr (mem_insert_self ..))⟩
    obtain ⟨w,hw,ne⟩ := not_subset.mp sub
    rw [mem_singleton] at ne
    have eq : ({z,w} : State M) = gained f := by
      apply eq_of_subset_of_card_le (insert_subset here (singleton_subset_iff.mpr hw))
      simpa [Ne.symm ne] using atMostTwo f
    exact ⟨w,early hw,ne,eq.symm.subset⟩
  obtain ⟨w,hw,ne,sub⟩ := other
  have ready := freely m ne
  have inc : g.val ⊆ insert z (insert w stock) := by
    intro a ha
    by_cases old : a ∈ stock
    · exact mem_insert_of_mem (mem_insert_of_mem old)
    have inside := sub (mem_sdiff.mpr ⟨f.covers ha,old⟩)
    simp only [mem_insert,mem_singleton] at inside
    rcases inside with rfl|rfl <;> simp
  refine ⟨w,hw,ready,servesComm.mpr (atMostOneMore ready.1 ?_)⟩
  obtain ⟨a,ma,b,mb,on,e⟩ := ready.2.1.1
  obtain ⟨L,k,h⟩ := inOne (s := insert w stock) ⟨a,erase_subset _ _ ma,b,erase_subset _ _ mb,on,e⟩
  exact ⟨L,k,inc.trans h⟩

def jointly {I : Type} (v : I → Uses) :=
  ∃ s t, builds s t ∧ short s t ∧ ∀ i, serves s t (v i).val 2

/-- A mark counted too few times was either entirely avoided
or used in exactly one demand together with an item we can give
both sides in advance. -/
theorem freeToChoose {I : Type} [Fintype I] {v : I → Uses} (f : ∀ i, Growth (v i))
    (m : z ∈ marks) (few : (∑ i, charge (gained (f i)) z) < need z) : jointly v := by
  classical
  by_cases used : ∃ i, z ∈ gained (f i)
  · obtain ⟨i,h⟩ := used
    have cost := single_le_sum (f := fun j => charge (gained (f j)) z)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have low := cost.trans_lt few
    have early : gained (f i) ⊆ expanded := by
      by_contra no
      simp [charge,h,no,need] at low
      split at low <;> omega
    have neq : z ∉ otherMarks := by
      intro bad
      simp [need,bad,charge,h,early] at low
    have free : z ∈ freeMarks :=
      (mem_union.mp (show z ∈ earlyMarks from
        (mem_union.mp m).resolve_right fun d =>
          disjoint_left.mp (by decide :
            Disjoint ({direction true,direction false} : State M) expanded) d (early h))).resolve_right neq
    obtain ⟨w,hw,can,yes⟩ := coverOne free (f i) h early
    obtain ⟨built,fast⟩ := can.handoff hw
    refine ⟨_,_,built,fast,fun j => ?_⟩
    by_cases same : i = j
    · exact same ▸ yes
    apply notUsed can.1 (f j)
    intro also
    have bound := sum_le_sum_of_subset (f := fun k => charge (gained (f k)) z)
      (subset_univ ({i,j} : Finset I))
    rw [sum_pair same] at bound
    have bad := bound.trans_lt few
    simp only [charge,h,also,early,if_true,need,if_neg neq] at bad
    split at bad <;> omega
  obtain ⟨w,hw,can⟩ := available m
  obtain ⟨built,fast⟩ := can.handoff hw
  exact ⟨_,_,built,fast,fun i => notUsed can.1 (f i) (fun here => used ⟨i,here⟩)⟩

theorem seven {I : Type} [Fintype I] (small : Fintype.card I ≤ 7) (v : I → Uses) :
    jointly v := by
  let f (i : I) := Classical.choice (hasGrowth (v i))
  obtain ⟨z,m,k⟩ := under small f
  exact freeToChoose f m k

end InTime.Arrivals.Remainder
