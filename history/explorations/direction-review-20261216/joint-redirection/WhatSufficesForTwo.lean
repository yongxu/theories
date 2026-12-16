import OnlyWhatWasRisked
import AtTheFirstPair

/-! An exact criterion for arbitrary families of histories. The
construction can avoid a specified old factor even when that factor
would normally help make the target. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s t a b P R H : State G}
    {x y z w r : G} {p q : Plan G} {T : State G → Prop}

theorem makeAfterLoss (m : Alternatives s H) (hz : z ∈ H) (here : r ∈ s) :
    canMake (s.erase r) z :=
  canStillMake (w := r) (by rw [insert_erase here];exact m.closes _ hz)
    (by rw [insert_erase here];exact m.creates _ hz)

theorem enoughRelation (m : Alternatives s H) (hz : z ∈ H)
    (sub : P ⊆ s) (last : R ⊆ s) (fits : ∀ t, T t → between s H t)
    (works : criterion s H P R T z) : ∃ p, ∀ t, T t → outcome P R s t z p := by
  obtain ⟨produce,add⟩ := maker (m.creates _ hz)
  rcases works with all|none|⟨w,hw,r,risk,keep,link⟩
  · refine ⟨.stop,fun t ht => constructive sub last (fits _ ht).1
      (sub.trans (fits _ ht).1) (.inl ?_)⟩
    rw [insert_eq_of_mem (all _ ht)];rfl
  · refine ⟨produce,fun t ht => constructive sub last (fits _ ht).1 ?_
      (.inl (add t (fits _ ht).1 (none _ ht) 2 (by decide)))⟩
    rw [add t (fits _ ht).1 (none _ ht) 1 le_rfl]
    exact (sub.trans (fits _ ht).1).trans (subset_insert ..)
  obtain ⟨x,query⟩ := chooseTest m hw risk
  have guarded (t : State G) (ht : T t) (p q : Plan G) :
      P ⊆ finish t 1 (.ask x w p q) := by
    obtain ⟨_,hit,miss⟩ := query t (fits _ ht).1
    change P ⊆ step t x w
    by_cases yes : w ∈ t
    · rw [hit yes]
      exact fun _ h => mem_erase.mpr ⟨fun e => keep (e ▸ h),(fits _ ht).1 (sub h)⟩
    rw [miss yes];exact sub.trans (fits _ ht).1
  rcases link with same|⟨opposite,give⟩
  · refine ⟨.ask x w (.ask x w .stop .stop) produce,fun t ht =>
      constructive sub last (fits _ ht).1 (guarded _ ht _ _) (.inl ?_)⟩
    obtain ⟨test,_,miss⟩ := query t (fits _ ht).1
    by_cases yes : w ∈ t
    · rw [insert_eq_of_mem ((same t ht).mpr yes),finish,path,if_pos (test.mpr yes),run]
      exact Composite.undo _ _ _
    rw [finish,path,if_neg (fun e => yes (test.mp e)),run,miss yes]
    exact add t (fits _ ht).1 (fun h => yes ((same _ ht).mp h)) 1 le_rfl
  have old := (mem_filter.mp risk).1
  obtain ⟨another,after⟩ := maker (makeAfterLoss m hz old)
  refine ⟨.ask x w another .stop,fun t ht =>
    constructive sub last (fits _ ht).1 (guarded _ ht _ _) ?_⟩
  obtain ⟨test,hit,miss⟩ := query t (fits _ ht).1
  by_cases yes : w ∈ t
  · refine .inr ⟨r,old,keep,give,?_⟩
    rw [finish,path,if_pos (test.mpr yes),run,hit yes]
    exact after _ (erase_subset_erase _ (fits _ ht).1)
      (fun h => (opposite _ ht).mp (mem_of_mem_erase h) yes) 1 le_rfl
  left
  rw [finish,path,if_neg (fun e => yes (test.mp e)),run,miss yes,
    insert_eq_of_mem ((opposite t ht).mpr yes)]
  rfl

theorem twoAttempts (m : Alternatives s H) (hz : z ∈ H)
    (sub : P ⊆ s) (last : R ⊆ s) (fits : ∀ t, T t → between s H t) :
    possible T P R z ↔ criterion s H P R T z := by
  refine ⟨needsRelation m hz fits,fun h => ?_⟩
  obtain ⟨p,ok⟩ := enoughRelation m hz sub last fits h
  exact ⟨p,fun t v => (ok t v).1⟩

theorem exactWhen (m : Alternatives s H) (hz : z ∈ H)
    (sub : P ⊆ s) (fits : ∀ t, T t → between s H t) :
    (∃ p, ∀ t, T t → fulfills P t z 2 p ∧ finish t 2 p = insert z t) ↔
      possible T P s z := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,fun t v => ⟨(h t v).1,?_⟩⟩
    rw [(h t v).2]; exact (fits _ v).1.trans (subset_insert ..)
  intro ok
  obtain ⟨p,h⟩ := enoughRelation m hz sub (Subset.refl _) fits (needsRelation m hz fits ok)
  refine ⟨p,fun t v => ⟨(h t v).1.1,?_⟩⟩
  rcases (h t v).2 with eq|⟨_,here,_,out,_⟩
  · exact eq
  exact (out here).elim

end JointDecision.Attempts.Futures.Handoff.Several
