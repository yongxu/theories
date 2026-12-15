import ReversingThePreparation

/-! For any group, any finite stock and any chosen protected part,
the exact common return has deadline n iff the positive question
with the same continuous protection has deadline n/2 + 1. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

theorem prepareToClear (sub : P ⊆ s) (out : z ∉ s) (h : possibleWhile P s z n) :
    ∃ K, adding s K ∧ K.length + 2 ≤ n ∧ z ∉ run s K ∧
      canMake (run s K) z ∧ ¬blockedBy P (run s K) z := by
  by_cases full : possibleWhile s s z n
  · obtain ⟨A,grows,time,absent,can,fresh⟩ := freshQuestion out full
    refine ⟨A,grows,time,absent,can,fun blocked => fresh ?_⟩
    have here := sub.trans (sizeOf grows).2
    exact fun a ha diff => ⟨here (blocked a ha diff).1,here (blocked a ha diff).2⟩
  have k := beforeLast out h
  obtain ⟨p,l,r⟩ := h
  have win : common s z {z} n := ⟨p,singleton_subset_iff.mpr l.1,singleton_subset_iff.mpr r.1⟩
  obtain ⟨closed,late,_⟩ := (lossExactly (Subset.refl _) out win).mp full
  have direct := immediateOnly (Subset.refl _) out win full
  have free : ¬blockedBy P s z := fun block =>
    (lossExactly sub out win).mpr ⟨closed,late,((exactlyThese sub).mp block).2⟩ ⟨p,l,r⟩
  exact ⟨[],trivial,byWhatTime out k,out,direct,free⟩

theorem clearIff (sub : P ⊆ s) (out : z ∉ s) :
    cleanArrival P s z n ↔ possibleWhile P s z (n/2+1) := by
  refine ⟨cleanLower sub out,fun h => ?_⟩
  obtain ⟨K,grow,t,no,make,ask⟩ := prepareToClear sub out h
  exact clearAfter sub grow no ask make (by omega)

theorem priceOfRemoval (sub : P ⊆ s) (out : z ∉ s)
    (atD : ∀ m, possibleWhile P s z m ↔ n ≤ m) (budget : ℕ) :
    cleanArrival P s z budget ↔ 2*n ≤ budget+2 := by
  rw [clearIff sub out,atD]
  omega

theorem sixOrNever (sub : P ⊆ s) (out : z ∉ s) (make : canMake s z)
    (ok : possibleWhile P s z n) : cleanArrival P s z 6 :=
  (clearIff sub out).mpr (atMostFour sub out make ok).weak

theorem lastAtEven (sub : P ⊆ s) (out : z ∉ s) :
    cleanArrival P s z (2*n+1) ↔ cleanArrival P s z (2*n) := by
  rw [clearIff sub out,clearIff sub out,show (2*n+1)/2 = (2*n)/2 by omega]

theorem immediateConflict (sub : P ⊆ s) (out : z ∉ s) (block : blockedBy P s z) :
    ¬cleanArrival P s z 3 := by
  intro ok
  obtain ⟨L,len,_,openNow⟩ := needsExposure sub out ((clearIff sub out).mp ok)
  have nil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst L
  exact openNow block

end JointDecision.Attempts.Futures
