import InTime

/-! Compare the old plan, the new measurement and two cheaper alternatives
on the same three histories. No-op attempts still spend one slot. -/
set_option autoImplicit false
namespace InTime
open JointDecision.Attempts Composite LateRead Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G}

/-- Full support of the prior and finiteness matter. In this experiment
an attainable mean of exactly one is equivalent to a timely guarantee. -/
theorem certain {Y : Type} [Fintype Y] (fr : d.Free) (M : Fixed Y) {k : ℝ}
    (lo : 0 ≤ k) (hi : k ≤ 1) (lag m : Nat) :
    inTime d M k (3 + lag + m) (fun _ => lag) ↔ ∃ act, score d M k m act = 1 := by
  rw [slack fr]
  refine ⟨fullScore fr M lo hi, ?_⟩
  rintro ⟨act, eq⟩ o
  refine le_trans (card_le_card ?_) (capacity fr m (act o))
  intro i mem
  by_contra miss
  have gap : (∑ y, ∑ j ∈ wins d m (act y), chances M k y j) < ∑ y, ∑ j, chances M k y j := by
    apply sum_lt_sum
    · exact fun y _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun j _ _ => LateRead.nonneg _ (M.psd y) _ lo hi
    · exact ⟨o, mem_univ _, sum_lt_sum_of_subset (subset_univ _) (mem_univ i) miss
        ((possibleIff ..).mp mem) (fun j _ _ => LateRead.nonneg _ (M.psd o) _ lo hi)⟩
  rw [total] at gap
  unfold score at eq
  linarith

/-- This bit can be recorded at the original encounter, before encoding.
It is not an extra measurement on the qubit. -/
def bit (d : Two G) (p : Call G) := decide (record d p = 0)

theorem oneBit (fr : d.Free) (due lag : Nat) :
    booked d powers due (old d) (bit d) (fun _ => lag) ↔ 3 + lag + 2 ≤ due := by
  let f := note d powers (bit d)
  have law (i : Fin 3) : f (history i) = decide (i = 0) :=
    congrArg (fun j : Fin 3 => decide (j = 0)) (recorded fr i)
  have size (b : Bool) : count f b = if b then 1 else 2 := by
    change width (fun i => b = f i) = _
    rw [reindex]
    simp only [law]
    change _ = slots b
    rw [← fits b 0]
    unfold width
    congr 1
    ext i
    cases b <;> simp [targets]
  rw [singleClock fr spaced _ _ _ _ (fails fr)]
  change (∀ i, 3 + lag + count f (f i) ≤ due) ↔ _
  simp only [size]
  constructor
  · intro h
    simpa [law] using h (history 1)
  · intro h i
    split <;> omega

theorem blind (fr : d.Free) (due : Nat) :
    booked d powers due (old d) (fun _ => ()) (fun _ => 0) ↔ 6 ≤ due := by
  have ne : history 0 ≠ history 1 := history.injective.ne (by decide)
  simpa [old, powers] using
    (alternatives fr spaced (history 0) (history 1) ne due 0).1

/-- At .99 the optimal two-attempt rule both fixes a previously missed
case and spoils a previously successful one, on possible outcomes. -/
theorem reversal (fr : d.Free) :
    ∃ act, score d (meter false) (99/100) 2 act = 299/300 ∧
      chances (meter false) (99/100) 0 0 = 3/800 ∧
      reacts d powers 2 (history 0) (old d) ∧ ¬ reacts d powers 2 (history 0) (act 0) ∧
      0 < chances (meter false) (99/100) 0 1 ∧
      ¬ reacts d powers 2 (history 1) (old d) ∧ reacts d powers 2 (history 1) (act 0) := by
  obtain ⟨act, winsAt, mean⟩ := knownExact fr (99/100) false
  have hit (i : Fin 3) : reacts d powers 2 (history i) (act 0) ↔ i ≠ 0 := by
    rw [← winIff, show wins d 2 (act 0) = targets false 0 from winsAt 0]
    simp [targets]
  refine ⟨act, ?_, ?_, ?_, (hit 0).not.mpr (by simp), ?_, ?_, (hit 1).mpr (by decide)⟩
  · norm_num [slots] at mean
    exact mean
  · norm_num [chances, diagonal, weight]
  · exact (oldResult fr _ _ _).mpr ⟨by decide, rfl⟩
  · rw [chances, readMeter]
    norm_num [phase, port, weight, ContactRepair.mark, AfterLoss.alone]
  · rw [old, oldResult fr]
    simp [history.injective.eq_iff]

/- A non-vacuous instance on the integer reflections. -/
open Classical in
theorem sixSlots :
    let d := Two.infinitePair
    inTime d (meter false) 1 6 (fun _ => 1) ∧
    ¬ inTime d (meter false) (99/100) 6 (fun _ => 1) ∧
    booked d powers 6 (old d) (bit d) (fun _ => 1) ∧
    booked d powers 6 (old d) (fun _ => ()) (fun _ => 0) := by
  intro d
  have fr : d.Free := Two.witness
  rw [clean fr, noisy fr _ (by norm_num) (by norm_num), oneBit fr, blind fr]
  decide

end
end InTime
