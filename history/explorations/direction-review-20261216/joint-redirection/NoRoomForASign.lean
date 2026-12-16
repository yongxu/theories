import CarryTheNewAnswer

/-! An endpoint need not have been specified. If all possible costs
of the distinguishing test must be paid back, two attempts leave no
room to write an extra sign between the minimal and maximal deliveries. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s t a b P R H : State G}
    {x y z w r : G} {p q : Plan G} {T : State G → Prop}

theorem justAdded (old : z ∉ s) (now : z ∈ finish s 1 p) :
    finish s 1 p = insert z s := by
  cases p with
  | stop => exact (old now).elim
  | ask x y yes no =>
    change z ∈ step s x y at now
    change step s x y = _
    have on : enabled s x y := Classical.byContradiction fun off =>
      old ((show step s x y = s from if_neg off) ▸ now)
    have prod : x*y = z := Classical.byContradiction fun ne =>
      old ((notChanged s (Ne.symm ne)).mp now)
    rw [inserted on (fun m => old (prod ▸ m)),prod]

theorem forcedEnds (m : Alternatives s H) (hz : z ∈ H)
    (t0 : between s H t) (there : z ∈ t)
    (l : z ∈ finish s 2 p) (r : z ∈ finish t 2 p)
    (repay : ∀ w ∈ H, actsWith s w ⊆ finish t 2 p) :
    finish s 2 p = insert z s ∧ finish t 2 p = t := by
  have out : z ∉ s := fun h => disjoint_left.mp m.apart h hz
  cases p with
  | stop => exact (out l).elim
  | ask x y p q =>
    have base : between s H s := ⟨Subset.refl _,subset_union_left⟩
    have diff : ¬(enabled s x y ↔ enabled t x y) := fun eq =>
      out ((firstAnswer (independent m hz base t0) l r eq).mpr there)
    have miss : ¬enabled s x y := fun on =>
      diff (iff_of_true on (enabledMore t0.1 on))
    have hit : enabled t x y := Classical.byContradiction fun off =>
      diff (iff_of_false miss off)
    obtain ⟨w,hw,hr,_⟩ := exposes m t0 base hit miss
    have old := t0.1 (mem_filter.mp hr).1
    have back := repay _ hw hr
    have next : step t x y = t.erase (x*y) := by
      rw [step,if_pos hit,Composite.flip,if_pos old]
    rw [finish,path,run,if_neg miss,show step s x y = s from if_neg miss] at l
    rw [finish,path,run,if_pos hit,next] at back
    have lo := justAdded (p := q) out l
    have hi := justAdded (p := p) (notMem_erase _ _) back
    rw [insert_erase old] at hi
    rw [finish,finish,path,path,run,run,if_neg miss,if_pos hit,
      show step s x y = s from if_neg miss,next]
    exact ⟨lo,hi⟩

theorem noSecondTest (sub : P ⊆ s) (out : z ∉ s) (blocked : blockedBy P s z) :
    ¬possibleWhile P s z 2 := by
  intro ok
  obtain ⟨L,n,_,use⟩ := needsExposure sub out ok
  have empty : L.length = 0 := by omega
  have e : L = [] := List.length_eq_zero_iff.mp empty
  subst L
  exact use blocked

end JointDecision.Attempts.Futures.Handoff.Several
