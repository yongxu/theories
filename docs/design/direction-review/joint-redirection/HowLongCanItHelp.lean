import TwoPreparations
import WhoCanYield

/-! Once the desired item is an immediate product, it is possible
to preserve every original item either by time 2, 3, 4, or never.
These numbers count the probe and the response as well. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G}
    {x y z : G} {n k : ℕ}

instance (P s : State G) (z : G) : Decidable (blockedBy P s z) := by
  unfold blockedBy;infer_instance

theorem newLater (t : k ≤ n) (h : newContact s z k) : newContact s z n := by
  obtain ⟨L,len,a,b⟩ := h
  exact ⟨L,len.trans t,a,b⟩

theorem atTwo : ¬newContact s z 2 := by
  rintro ⟨L,len,_,use⟩
  have nil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst L;exact use (filter_subset ..)

theorem atThree (out : z ∉ s) : ¬newContact s z 3 ↔ noOutside s z s := by
  refine ⟨fun stop => noProduct (L := []) stop trivial out (by simp),?_⟩
  rintro one ⟨L,len,_,use⟩
  apply use
  intro x h
  obtain ⟨seenX,diff⟩ := mem_filter.mp h
  match L with
  | [] => exact seenX
  | [(a,b)] =>
    rw [seen,seen,mem_union] at seenX
    rcases seenX with here|after
    · exact here
    by_cases on : enabled s a b
    · by_cases eq : x = a*b
      · subst x;exact one a on.1 b on.2.1 on.2.2 diff
      exact (notChanged _ eq).mp after
    rwa [step,if_neg on] at after
  | _::_::_ => simp at len

theorem enoughForOne (out : z ∉ s) (can : canMake s z) (time : 2 ≤ n) :
    common s z {z} n := by
  obtain ⟨L,k,yes⟩ := inOne can
  exact (commonIff out).mpr (.inr ⟨L,by omega,(singleton_subset_iff.mpr
    (mem_insert_self ..)).trans yes⟩)

theorem atAny (out : z ∉ s) (can : canMake s z) (time : 2 ≤ n) :
    ¬possibleWhile s s z n ↔ blockedBy s s z ∧ ¬newContact s z n := by
  rw [lossExactly (Subset.refl _) out (enoughForOne out can time)]
  rw [and_iff_left (show actsWith s z ⊆ s from filter_subset ..)]

theorem fourOrNever (out : z ∉ s) (can : canMake s z) (t : 4 ≤ n) :
    ¬possibleWhile s s z n ↔ blockedBy s s z ∧ noOutside s z s ∧ noSecond s z := by
  rw [atAny out can (by omega),← twoAreEnough out]
  exact and_congr_right fun _ => ⟨fun no h => no (newLater t h),
    fun no h => no (onlyTwoPreparations out h)⟩

theorem atMostFour (sub : P ⊆ s) (out : z ∉ s) (can : canMake s z)
    (ok : possibleWhile P s z n) : restores P s z 4 := by
  apply (mayRestore sub out).mpr
  by_contra conflict
  have loss := (lossExactly sub out (enoughForOne out can (n := 4) (by decide))).mp conflict
  exact ((lossExactly sub out (enoughForOne out can (byWhatTime out (beforeLast out ok)))).mpr
    ⟨loss.1,fun h => loss.2.1 (onlyTwoPreparations out h),loss.2.2⟩) ok

end JointDecision.Attempts.Futures
