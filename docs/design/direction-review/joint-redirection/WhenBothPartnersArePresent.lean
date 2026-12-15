import WhatTheSmallerDeliveryCanDo

/-! Special to the six original elements. When both partners are
present in both deliveries, the two-call requirement makes the other
four inescapable. No request for those four is necessary. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
variable {s t : State M} {z w : M}

def came (s : State M) :=
  ∃ a ∈ stock, a ∈ s ∧ ∃ L : Script M, L.length ≤ 3 ∧ run (stock.erase a) L = s

theorem wasSeen (h : came s) :
    ∃ a ∈ stock, a ∈ s ∧ ∃ L : Script M, let H := seen (stock.erase a) L
      run (stock.erase a) L = s ∧ s ⊆ H ∧ stock ⊆ H ∧ 2 * H.card ≤ 8 + s.card := by
  obtain ⟨a,m,n,L,k,e⟩ := h
  have sub := endSub (stock.erase a) L
  have cost := changes (stock.erase a) L
  have count : stock.card = 6 := by decide
  rw [e] at sub
  rw [e,card_erase_of_mem m] at cost
  refine ⟨a,m,n,L,e,sub,?_,by omega⟩
  exact (insert_erase m).symm.subset.trans (insert_subset (sub n) (startSub ..))

theorem noExtra (h : came s) (direct : canMake s (sr 6))
    (ma : sr 6 ∈ s) (mb : sr 4 ∈ s) (sub : s ⊆ stock) : stock ⊆ s := by
  obtain ⟨a,_,present,L,e,_, allS,cost⟩ := wasSeen h
  have count : stock.card = 6 := by decide
  by_contra no
  have smaller := card_lt_card (show s ⊂ stock from ⟨sub,no⟩)
  have eq := eq_of_subset_of_card_le allS (by omega)
  obtain ⟨b,yes,miss⟩ := not_subset.mp no
  have made := mustHaveMade (a := b) (s := stock.erase a)
    (mem_erase.mpr ⟨fun eq => miss (eq.symm ▸ present),yes⟩)
    (L := L) (by rw [e];exact miss)
  rw [← eq] at made
  have test : ∀ x ∈ stock, x ≠ sr 6 → x ≠ sr 4 → canMake stock x →
      ¬canMake (stock.erase x) (sr 6) := by decide
  exact test b yes (fun h => miss (h.symm ▸ ma)) (fun h => miss (h.symm ▸ mb)) made
    (direct.under (fun i hi => mem_erase.mpr ⟨fun e => miss (e ▸ hi),sub hi⟩))

theorem oneNew (h : came s) (here : w ∈ s) (fresh : w ∉ stock)
    (old : z ∈ stock) (missing : z ∉ s) :
    w ∈ expanded ∧ s ⊆ (insert w stock).erase z := by
  obtain ⟨a,_,_,L,_,sub,allS,cost⟩ := wasSeen h
  have lost := card_lt_card (show s ⊂ seen (stock.erase a) L from
    ⟨sub,fun h => missing (h (allS old))⟩)
  have count : stock.card = 6 := by decide
  have eq := eq_of_subset_of_card_le (insert_subset (sub here) allS)
    (by rw [card_insert_of_notMem fresh];omega)
  refine ⟨?_,fun i hi => mem_erase.mpr ⟨fun e => missing (e ▸ hi),eq.symm.subset (sub hi)⟩⟩
  obtain ⟨B,grow,_,got⟩ := harvest (erase_subset a stock) L
  rw [union_eq_right.mpr allS,← eq] at got
  have bill := (JointDecision.Attempts.Futures.sizeOf grow).1
  rw [got,card_insert_of_notMem fresh] at bill
  apply (inRound stock w).mpr
  by_contra no
  exact noFirst fresh (not_or.mp no).2 (L := B) (by omega) (by rw [got];simp)

theorem twoNew (h : came (insert z s)) (out : z ∉ s) (newZ : z ∉ stock)
    (here : w ∈ s) (fresh : w ∉ stock) : stock ⊆ s := by
  obtain ⟨_,_,_,_,_,sub,allS,cost⟩ := wasSeen h
  have cover := insert_subset (sub (mem_insert_self ..))
    (insert_subset (sub (mem_insert_of_mem here)) allS)
  have k := card_le_card cover
  have n : z ∉ insert w stock := by
    exact fun g => (mem_insert.mp g).elim (fun e => out (e.symm ▸ here)) newZ
  rw [card_insert_of_notMem n,card_insert_of_notMem fresh] at k
  have count : stock.card = 6 := by decide
  have eq := eq_of_subset_of_card_le sub (by omega)
  intro i m
  exact (mem_insert.mp (eq.symm.subset (allS m))).resolve_left (fun e => newZ (e ▸ m))

set_option maxHeartbeats 3000000 in
theorem oldMark : ∀ w ∈ expanded, ∀ z ∈ stock, z ≠ sr 4 → z ≠ sr 6 →
    let C := (insert w stock).erase z
    canMake C (sr 6) → canMake C (sr 4) → usable C (sr 6) z → ¬usable C (sr 4) z := by decide

theorem allPresent (ma : sr 6 ∈ s) (mb : sr 4 ∈ s) (out : z ∉ s)
    (small : came s) (large : came (insert z s))
    (act : eitherChoice s s (insert z s) (sr 6) (sr 4) 2) : stock ⊆ s := by
  obtain ⟨ca,cb,ua,ub⟩ := bothDirect ma mb (by decide) out act
  by_cases inside : s ⊆ stock
  · exact noExtra small ca ma mb inside
  obtain ⟨w,here,fresh⟩ := not_subset.mp inside
  by_cases old : z ∈ stock
  · obtain ⟨m,sub⟩ := oneNew small here fresh old out
    exact (oldMark w m z old (fun e => out (e.symm ▸ mb)) (fun e => out (e.symm ▸ ma))
      (ca.under sub) (cb.under sub) (ua.under sub) (ub.under sub)).elim
  exact twoNew large out old here fresh

end InTime.Arrivals.Remainder
