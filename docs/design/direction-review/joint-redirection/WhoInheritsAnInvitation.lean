import AnOfferThatCanNeverMatter

/-! A test for joint agreement of stock and notes. In the remaining ambiguous case only the right-hand participant was missing. The old tags agree, and a new note may or may not ever be useful. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice
variable {μ : Field G} {a b : G}

theorem afterTwoMisses (on : enabled s x y) (off : ¬enabled s a b)
    (other : b ≠ y) (later : ¬enabled (step s x y) a b) (μ : Field G) :
    let p := firstInvite s μ x y a b
    let q := awakened s μ x y a b
    p.marks = q.marks ∧
    p.records = (if b ∈ step s x y then {(a,b)} else ∅) ∧
    q.records = (if b ∈ s ∧ b ∈ step s x y then {(a,b)} else ∅) := by
  have absent : ¬(b ∈ s ∧ enabled (step s x y) a b) := fun h => later h.2
  have miss : update (step s x y) ∅ a b =
      if b ∈ step s x y then {(a,b)} else ∅ := by simp [update,later]
  have old (p : Call G) :
      p ∈ update s {(x,y)} a b ↔ (p = (a,b) ∧ b ∈ s) ∨ p = (x,y) := by
    by_cases h : b ∈ s
    · by_cases e : p = (x,y)
      · subst p
        simp [update,off,h,Ne.symm other]
      simp [update,off,h,e]
    simp [update,off,h]
  have equality : (b ∈ s ∧ b ∈ step s x y) ↔ b ∈ s ∧ b ≠ x*y := by
    refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,(notChanged _ h.2).mpr h.1⟩⟩
    intro eq
    have last := h.2
    rw [step,if_pos on,eq,target] at last
    exact last (eq ▸ h.1)
  dsimp only
  simp only [firstInvite,one,use,awakened,planFirst,lastTwo,
    show step s a b = s from if_neg off,show tick s μ a b = μ from if_neg off,
    show tick (step s x y) (tick s μ x y) a b = tick s μ x y from if_neg later,
    if_neg other,if_neg absent,miss,true_and]
  ext p
  rw [update,if_pos on,mem_filter,mem_erase,old]
  have ne : (a,b) ≠ (x,y) := fun e => other (Prod.mk.inj e).2
  by_cases eq : p = (a,b)
  · subst p
    by_cases h : b ∈ s ∧ b ∈ step s x y
    · rw [if_pos h]
      exact ⟨fun _ => mem_singleton_self _,fun _ => ⟨⟨ne,.inl ⟨rfl,h.1⟩⟩,(equality.mp h).2⟩⟩
    rw [if_neg h]
    simp [ne]
    exact fun present => Classical.byContradiction fun out => h (equality.mpr ⟨present,out⟩)
  split <;> simp [eq]

theorem waitAndRemember (on : enabled s x y) (off : ¬enabled s a b) (μ : Field G) :
    let p := firstInvite s μ x y a b
    let q := awakened s μ x y a b
    materialAndOffers p = materialAndOffers q ↔
      orderFree s x y a b ∧ (b ∈ step s x y → b ∈ s) := by
  simp only [materialAndOffers,Prod.mk.injEq,onAMiss on off,orderFree,if_neg off]
  constructor
  · rintro ⟨⟨other,cond⟩,same⟩
    refine ⟨⟨other,cond⟩,fun here => ?_⟩
    by_cases later : enabled (step s x y) a b
    · exact cond later
    obtain ⟨_,p,q⟩ := afterTwoMisses on off other later μ
    by_contra out
    simp [p,q,here,out] at same
  rintro ⟨⟨other,cond⟩,rec⟩
  refine ⟨⟨other,cond⟩,?_⟩
  by_cases later : enabled (step s x y) a b
  · rw [(togetherLater on off other (cond later) later μ).1]
  obtain ⟨_,p,q⟩ := afterTwoMisses on off other later μ
  by_cases here : b ∈ step s x y
  · rw [p,q,if_pos here,if_pos ⟨rec here,here⟩]
  simp [p,q,here]

theorem includesOffers {t : Place G} (on : enabled s x y)
    (reduce : ∀ P, ensures t P ↔ ensures (lastTwo s μ x y a b) P) :
    finalAt (process t) materialAndOffers t ↔
      orderFree s x y a b ∧ (b ∈ step s x y → b ∈ s) := by
  by_cases ready : enabled s a b
  · rw [pairOfEnds (fun P => (reduce P).trans (bothOrders on ready P)),
        materialAndOffers,materialAndOffers,Prod.mk.injEq,sameMaterial on ready,orderFree,
        if_pos ready]
    refine ⟨fun h => ⟨h.1,fun _ => ready.2.1⟩,fun h => ⟨h.1,?_⟩⟩
    obtain ⟨p,q⟩ := nothingLeft on ready h.1 μ
    rw [p,q]
  exact (pairOfEnds (fun P => (reduce P).trans (missOrders on ready P)) _).trans
    (waitAndRemember on ready μ)

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
