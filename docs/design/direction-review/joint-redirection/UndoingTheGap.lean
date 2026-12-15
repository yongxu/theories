import LeavingAnOpening

/-! The next recipient can fill the licensed gap without receiving
any message at all. The first call either repairs it or misses on
an already intact old stock. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s t a b P R H : State G}
    {x y z w r : G} {p q : Plan G} {T : State G → Prop}

theorem refill (m : Alternatives s H) (hw : w ∈ H) (risk : r ∈ actsWith s w) :
    ∃ p : Plan G, ∀ t, s ⊆ t →
      finish (slipped t w r) 1 p = t ∧ finish (slipped t w r) 2 p = insert w t := by
  obtain ⟨x,works⟩ := chooseTest m hw risk
  obtain ⟨produce,add⟩ := maker (m.creates _ hw)
  refine ⟨.ask x w .stop produce,fun t sub => ?_⟩
  obtain ⟨test,hit,miss⟩ := works t sub
  by_cases yes : w ∈ t
  · rw [slipped,if_pos yes,← hit yes,insert_eq_of_mem yes]
    refine ⟨Composite.undo _ _ _,?_⟩
    rw [finish,path,if_pos (Composite.stay (test.mpr yes)),run,Composite.undo]
    rfl
  rw [slipped,if_neg yes]
  refine ⟨miss yes,?_⟩
  rw [finish,path,if_neg (fun e => yes (test.mp e)),run,miss yes]
  exact add _ sub yes 1 le_rfl

/-- Here the second reader has no access to the first reader's
report, goal status or newly observed answer. The identity of the
next question is known. -/
def repairs (s : State G) (g : Bool → G) (i : Bool) (D : Bool → Plan G) (q : Plan G)
    (R : State G) :=
  ∀ h, let t := delivered s g h
       let p := D (parity h)
       let mid := finish t 2 p
       fulfills (own s g i) t (g i) 2 p ∧ keptDuring R t (path t 2 p) ∧
         finish mid 1 q = insert (g i) t ∧
         finish mid 2 q = insert (g (!i)) (insert (g i) t)

theorem allowing {g : Bool → G} (d : Two s g) (i : Bool) (here : R ⊆ s)
    (risk : r ∈ own s g (!i)) (free : r ∉ own s g i) (room : r ∉ R) :
    ∃ D q, repairs s g i D q R := by
  obtain ⟨D,one⟩ := gapFirst d i risk free
  obtain ⟨q,two⟩ := refill d.origins (member _ (!i)) risk
  refine ⟨D,q,fun h => ?_⟩
  obtain ⟨done,kept,eq⟩ := one h
  have sub : R ⊆ s.erase r := fun _ m => mem_erase.mpr ⟨fun e => room (e ▸ m),here m⟩
  refine ⟨done,throughDeadline (fun _ k => sub.trans (keptAt kept k)),?_⟩
  rw [eq]
  exact two _ ((inRange s g h).1.trans (subset_insert ..))

end JointDecision.Attempts.Futures.Handoff.Several
