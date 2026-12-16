import BeforeHandingOver

/-! Keeping two-call forgetting as before, move one more attempt
to the preparation. Then move the benchmark from the original
stock to the newly common stock. They give different judgments. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

variable {C : State M} {z : M} {L : Script M}

def buildsBy (n : ℕ) (s t : State M) := prepared stock s t (sr 6) (sr 4) n

/-- After a first hit the stock is full. After a miss one additional
attempt makes it full. Fill the common part, then add z on the first
branch, using the time saved by the first hit. -/
theorem prepareMore (made : run stock L = C) (out : z ∉ C) (last : canMake C z) :
    buildsBy (L.length+2) (insert z C) C := by
  obtain ⟨x,hx,y,hy,diff,rfl⟩ := last
  have on : enabled (stock.erase (sr 6)) (sr 4) (r 2) := by decide
  have off : ¬enabled (stock.erase (sr 4)) (sr 4) (r 2) := by decide
  have first : step (stock.erase (sr 6)) (sr 4) (r 2) = stock := by decide
  have second : step (stock.erase (sr 4)) (r 2) (sr 6) = stock := by decide
  refine ⟨.ask (sr 4) (r 2) (fixed (L ++ [(x,y)])) (fixed ((r 2,sr 6)::L)),?_,?_⟩
  · rw [finish,path,if_pos on,fixedPath _ _ _ (by simp),run,first,
      Composite.append,made,run,run,inserted ⟨hx,hy,diff⟩ out]
  rw [finish,path,if_neg off,fixedPath _ _ _ (by simp),run,step,if_neg off,run,second,made]

def farther : State M := insert (sr (-2)) (insert (sr 12) stock)
def eighth : M := r 8
def extended : State M := insert eighth farther
def beforeFour : Script M := [(sr 6,r 6),(r 6,sr 4)]

theorem fourBuild : buildsBy 4 extended farther :=
  prepareMore (L := beforeFour) (by decide) (by decide) (by decide)

theorem fourSelect : short extended farther := by
  apply comesOff (s := farther) (by decide) (by decide) (by decide)
  exact ⟨byMark (by decide) (by decide) (by decide)
      ⟨sr (-2),eighth,by decide,.inr rfl,by decide⟩ (by decide) (by decide),
    byMark (by decide) (by decide) (by decide)
      ⟨eighth,sr 12,by decide,.inl rfl,by decide⟩ (by decide) (by decide)⟩

set_option maxHeartbeats 1200000 in
theorem reachesEight : ∀ x ∈ stock, ∀ y ∈ stock, x*y ≠ y*x →
    canMake (insert (x*y) stock) eighth → x*y ∈ farther := by decide

theorem gainOne : retainsUpTo stock extended farther 2 := by
  apply retainsUpTo.symm
  refine firstTwo (by decide) (by decide) (by decide) ?_
  rintro _ ⟨x,m,y,n,on,rfl⟩
  exact reachesEight x m y n on

/-- A new pair of reflections yields R⁸ without either shared
addition, at the next deadline. -/
theorem noThird : ¬retainsUpTo stock extended farther 3 := by
  intro all
  apply (relative (by decide : stock ⊆ farther) (by decide : eighth ∉ farther)).mp all.symm
  exact ⟨[(r 2,sr 4),(sr 4,r 6),(sr 2,sr 10)],
    by simp only [adding];decide,le_rfl,by decide,by decide⟩

/-- Build every one-call product of T before handing over. Only
the varying one is unreported. The upper bound need not be minimal. -/
def expanded := roundOf stock
def withTurn := insert (direction true) expanded

theorem stepNow : direction true ∉ expanded ∧ canMake expanded (direction true) := by
  constructor
  · rw [expanded,inRound];decide
  exact ⟨sr 4,by decide,sr 5,by decide,by decide,by decide⟩

theorem manyBuild : buildsBy 19 withTurn expanded := by
  obtain ⟨L,e,k⟩ := buildRound stock
  have n : (roundOf stock).card = 23 := by decide
  have small : stock.card = 6 := by decide
  have len : L.length+2 = 19 := by omega
  rw [← len]
  exact prepareMore e stepNow.1 stepNow.2

theorem manySelect : short withTurn expanded := by
  have sa : sr 6 ∈ expanded := by decide
  have sb : sr 4 ∈ expanded := by decide
  apply comesOff (s := expanded) sa sb (by decide)
  refine ⟨byMark sa sb stepNow.1 ⟨sr 5,direction true,?_,.inr rfl,by decide⟩ ?_ ?_,
    byMark sb sa stepNow.1 ⟨direction true,sr 5,?_,.inl rfl,by decide⟩ ?_ ?_⟩
  · decide
  · exact ⟨sr 4,by decide,sr 5,by decide,by decide,by decide⟩
  · exact ⟨r 2,by decide,sr 6,by decide,by decide,by decide⟩
  · decide
  · exact ⟨sr 5,by decide,sr 6,by decide,by decide,by decide⟩
  exact ⟨sr 4,by decide,r 2,by decide,by decide,by decide⟩

theorem everyOldUse (n : ℕ) : retainsUpTo stock withTurn expanded n := by
  exact (firstCommon subset_union_left stepNow.1
    (fun w h => (inRound _ w).mpr (.inr h)) n).symm

theorem newUseLost : within expanded {direction true} 1 ∧
    ¬ serves withTurn expanded {direction true} 1 := by
  obtain ⟨L,b,h⟩ := inOne stepNow.2
  refine ⟨⟨L,b,singleton_subset_iff.mpr (h (mem_insert_self ..))⟩,?_⟩
  intro works
  rcases forcedChoice stepNow.1 (goal := {direction true}) (n := 1) (servesComm.mp works) with
      ⟨_,_,yes,no⟩|⟨A,short,yes⟩
  · exact no (endSub _ _ (yes (mem_singleton_self _)))
  have empty := List.eq_nil_of_length_eq_zero (by omega : A.length = 0)
  subst A
  exact stepNow.1 (yes (mem_singleton_self _))

end InTime.Arrivals.Remainder
