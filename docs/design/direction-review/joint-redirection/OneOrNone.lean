import HearingItAtHome
import AllFourWays

/-! Scope tests. When the name was visible there may be a different rule. When the observer is told that one event definitely occurred, silence itself may carry information. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

/-- If (p,x) is a past cut whose product has since returned, a direct
partner can use that old record as a test of x's continuing presence. -/
theorem attached {H : Type*} [Group H] [DecidableEq H] {s : Ties.Scene H}
    {x : H} {e f : Call H} (a : Sound s) (b : (e.1,x) ∈ s.cuts)
    (u : child (e.1,x) ∈ s.here) (h : enabled s.here f.1 f.2) (ok : Ready (Ties.act s f) e) :
    (e.1,x) ∈ (Ties.view (Ties.act s f) (pair e)).cuts ↔ x ∈ (Ties.act s f).here := by
  constructor
  · exact fun z => ((live_act a f).2.1 _ (mem_filter.mp z).1).2
  intro v
  refine mem_filter.mpr ⟨?_,Or.inl (mem_insert_self _ _)⟩
  have t := ok.2.1
  rw [Ties.act,if_pos h] at t v ⊢
  split
  next present =>
    rw [if_pos present] at t v
    exact mem_filter.mpr ⟨mem_insert_of_mem b,not_or.mpr
      ⟨(mem_erase.mp t).1,(mem_erase.mp v).1⟩⟩
  next miss =>
    have ne : (e.1,x) ≠ f := fun eq => miss (eq ▸ u)
    exact mem_erase.mpr ⟨ne,b⟩

theorem earlierView :
    X ∈ layer together (T,D) 1 ∧ Ready together (T,D) ∧
    ¬testBefore (fun _ => true) together (T,D) 0 X ∧
    ∃ rule : Reports G 0 → Bool, withdrawnBy (fun _ => true) rule together (T,D) X := by
  refine ⟨by decide,by decide,?_,fun r => decide ((T,X) ∉ (r 0).cuts),by decide,?_⟩
  · intro k
    have p := (k (U,K) (by rw [allPairs.2.2];decide) rfl).1
    exact (by decide : ¬incidentTo (layer together (T,D) 0) (U,K)) p
  intro f _ h ok
  rw [decide_eq_true_eq]
  exact not_congr (attached (e := (T,D)) (x := X) (by simp only [Sound,Has];decide : Sound together)
    (by decide : (T,X) ∈ together.cuts) (by decide) h ok)

/-- A small, separately specified input. No claim of a path to it from root. -/
def smallScene : Site := ⟨{U,K,X},∅,{(U,K)},{(U,K)},∅⟩

theorem minimalCase :
    Sound smallScene ∧ Ready smallScene (U,K) ∧
    X ∈ smallScene.here ∧ X ∉ layer smallScene (U,K) 1 ∧
    causes smallScene X = {(U,K)} ∧ (U,K) ∈ smallScene.cuts ∧
    (∀ f ∈ possibleContacts smallScene, Ready (Ties.act smallScene f) (U,K) →
      ((Ties.view (Ties.act smallScene f) (pair (U,K))).parents = ∅ ↔ X ∉ (Ties.act smallScene f).here)) := by
  simp only [Sound,Has];decide

theorem countMatters :
    (¬∃ rule : Reports G 0 → Bool, withdrawnBy (fun _ => true) rule smallScene (U,K) X) ∧
    (∃ rule : Reports G 0 → Bool, ∀ f, enabled smallScene.here f.1 f.2 →
      Ready (Ties.act smallScene f) (U,K) →
      (rule (readings (Ties.act smallScene f) (U,K) 0) = true ↔ X ∉ (Ties.act smallScene f).here)) ∧
    (∃ rule : Reports G 0 → Bool,
      withdrawnBy (fun f => decide (f ≠ (U,K))) rule smallScene (U,K) X) ∧
    (∃ rule : Option G → Reports G 0 → Bool, answersWithNotice
      (fun _ => true) (participating (U,K)) rule smallScene (U,K) X) := by
  obtain ⟨a,h,p,m,c,k,b⟩ := minimalCase
  refine ⟨?_,⟨fun r => decide ((r 0).parents = ∅),?_⟩,?_,?_⟩
  · intro g
    have test := (anyRule a h p m).mp g
    exact (test _ (c.symm ▸ mem_singleton_self (U,K)) rfl).2 k
  · intro f j r
    rw [decide_eq_true_eq]
    exact b _ (possibleExactly.mpr j) r
  · apply (anyRule a h p m).mpr
    intro f z y
    rw [c,mem_singleton] at z
    exact (of_decide_eq_true y z).elim
  apply (firsthand a h p m).mpr
  intro f z _
  rw [c,mem_singleton] at z
  subst f;decide

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
