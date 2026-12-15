import TheUnansweredAttempt

/-! On the history which missed the first distinguishing call there
is one less productive step. Every distinct extra that occurs and does
not remain must disappear again. This pays for a shorter preparation and a shorter
path to the target, not necessarily by the same calls. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

theorem sawPrefix (s : State G) (L K : Script G) :
    seen s L ⊆ seen s (L ++ K) := by
  induction L generalizing s with
  | nil => exact startSub ..
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    rw [List.cons_append,seen,seen]
    exact union_subset_union (Subset.refl _) (ih _)

theorem fewer (n k : ℕ) (short : (L ++ K).length < n)
    (absent : z ∉ seen s L) (done : z ∈ run s (L ++ K))
    (quota : (run s (L ++ K)).card ≤ s.card + 1 + k) :
    (seen s L).card + 1 ≤ s.card + (n+k)/2 ∧
      (seen s (L ++ K)).card ≤ s.card + (n+k)/2 := by
  have result := changes s (L ++ K)
  have strict : seen s L ⊂ seen s (L ++ K) := by
    refine ⟨sawPrefix ..,fun sub => absent <| sub ?_⟩
    exact endSub _ _ done
  have gt := card_lt_card strict
  omega

theorem harvestSize (s : State G) (L : Script G) :
    ∃ A : Script G, adding s A ∧ run s A = seen s L ∧
      (seen s L).card = s.card + A.length := by
  obtain ⟨A,grow,_,e⟩ := harvest (Subset.refl s) L
  rw [union_eq_right.mpr (startSub ..)] at e
  exact ⟨A,grow,e,e ▸ (sizeOf grow).1⟩

theorem fewerCalls {k : ℕ} (sub : P ⊆ s) (out : z ∉ s) (h : limitedArrival P s z n k) :
    possibleWhile P s z ((n+k)/2+1) := by
  obtain ⟨p,ok⟩ := h
  obtain ⟨⟨one,l⟩,left⟩ := ok _ (.inl rfl)
  obtain ⟨⟨two,r⟩,right⟩ := ok _ (.inr rfl)
  obtain ⟨A,B,time,absent,openNow,⟨end',limit⟩,_⟩ :=
    skipMiss (P := P) (n := n) (p := p) (allowed := fun v => z ∈ v ∧ v.card ≤ s.card+1+k)
      out (fun _ h => h.1) ⟨l,one,left⟩ ⟨r,two,right⟩
  obtain ⟨few,total⟩ := fewer n k time absent end' limit
  apply (bothNeeded sub out).mpr
  constructor
  · obtain ⟨C,_,eq,exactSize⟩ := harvestSize s (A ++ B)
    refine ⟨C,by omega,singleton_subset_iff.mpr ?_⟩
    rw [eq]
    exact endSub _ _ end'
  obtain ⟨C,grown,eq,size⟩ := harvestSize s A
  refine ⟨C,by omega,?_,?_⟩
  · rw [addingSeen grown,eq];exact absent
  rw [addingSeen grown,eq]
  exact fun h => openNow (fun x hx => h x (endSub _ _ hx))

theorem cleanLower (sub : P ⊆ s) (out : z ∉ s) (h : cleanArrival P s z n) :
    possibleWhile P s z (n/2+1) := by
  obtain ⟨p,l,r⟩ := h
  apply fewerCalls (n := n) (k := 0) sub out
  have yes (t) (eq : endsAt P t (insert z s) n p) :
      fulfills P t z n p ∧ (finish t n p).card ≤ s.card+1+0 := by
    rw [fulfills,eq.2,card_insert_of_notMem out]
    exact ⟨⟨mem_insert_self ..,eq.1⟩,le_rfl⟩
  refine ⟨p,?_⟩
  rintro _ (rfl|rfl)
  · exact yes _ l
  exact yes _ r

end JointDecision.Attempts.Futures
