import RetainAPrefix

/-! A cardinality bound suffices even when the two endpoints may
differ and unprotected old items may disappear. The best deadline
can always be met by returning to the same stock on both histories,
with every original item restored. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

def sharedArrival (P s : State G) (z : G) (n k : ℕ) :=
  ∃ t, s ⊆ t ∧ z ∉ t ∧ t.card ≤ s.card+k ∧ canLeave P s z n t

theorem shareToLimit {k : ℕ} (ok : sharedArrival P s z n k) :
    limitedArrival P s z n k := by
  obtain ⟨t,_,out,size,p,l,r⟩ := ok
  have good (v : State G) (done : endsAt P v (insert z t) n p) :
      fulfills P v z n p ∧ (finish v n p).card ≤ s.card+1+k := by
    rw [fulfills,done.2,card_insert_of_notMem out]
    exact ⟨⟨mem_insert_self ..,done.1⟩,by omega⟩
  refine ⟨p,?_⟩
  rintro _ (rfl|rfl)
  · exact good _ l
  exact good _ r

theorem limitsTime {k : ℕ} (sub : P ⊆ s) (out : z ∉ s) (ok : limitedArrival P s z n k) :
    possibleWhile P s z (min n ((n+k)/2+1)) := by
  by_cases short : n ≤ (n+k)/2+1
  · rw [min_eq_left short]
    obtain ⟨p,serve⟩ := ok
    exact ⟨p,(serve _ (.inl rfl)).1,(serve _ (.inr rfl)).1⟩
  rw [min_eq_right (le_of_not_ge short)]
  exact fewerCalls sub out ok

theorem withinLimits {k : ℕ} (sub : P ⊆ s) (out : z ∉ s)
    (ok : possibleWhile P s z (min n ((n+k)/2+1))) : sharedArrival P s z n k := by
  obtain ⟨L,grow,time,no,can,ask⟩ := prepareToClear sub out ok
  obtain ⟨add,absent,reached⟩ := anyPrefix (n := n) sub grow no can ask
    (by omega) k (by omega)
  refine ⟨_,(sizeOf add).2,absent,?_,reached⟩
  rw [(sizeOf add).1,List.length_take]
  omega

theorem allowanceIff {k : ℕ} (sub : P ⊆ s) (out : z ∉ s) :
    limitedArrival P s z n k ↔ possibleWhile P s z (min n ((n+k)/2+1)) :=
  ⟨limitsTime sub out,fun h => shareToLimit (withinLimits sub out h)⟩

theorem noPenaltyForReunion {k : ℕ} (sub : P ⊆ s) (out : z ∉ s) :
    limitedArrival P s z n k ↔ sharedArrival P s z n k :=
  ⟨fun h => withinLimits sub out (limitsTime sub out h),shareToLimit⟩

theorem timeOrSpace (sub : P ⊆ s) (out : z ∉ s)
    (atD : ∀ m, possibleWhile P s z m ↔ n ≤ m) (budget quota : ℕ) :
    limitedArrival P s z budget quota ↔ n ≤ budget ∧ 2*n ≤ budget+quota+2 := by
  rw [allowanceIff sub out,atD]
  omega

/-- One preparation chosen at the shortest positive deadline, for
all tradeoffs. A prefix of any allowed size can be retained. -/
theorem allQuotas (sub : P ⊆ s) (out : z ∉ s)
    (atD : ∀ m, possibleWhile P s z m ↔ n ≤ m) :
    ∃ L, adding s L ∧ z ∉ run s L ∧ L.length+2 = n ∧
      ∀ budget quota : ℕ, limitedArrival P s z budget quota →
        canLeave P s z budget (run s (L.take quota)) := by
  obtain ⟨L,grow,len,no,can,ask⟩ := prepareToClear sub out ((atD n).mpr le_rfl)
  have early := (atD (L.length+2)).mp
    (afterGrowth sub grow le_rfl no can ask).weak
  refine ⟨L,grow,no,by omega,fun budget quota h => ?_⟩
  have bounds := (timeOrSpace sub out atD budget quota).mp h
  exact (anyPrefix sub grow no can ask (by omega : L.length + 2 ≤ budget)
    quota (by omega)).2.2

end JointDecision.Attempts.Futures
