import RequiredQuestion
import ExistingResults

/-!
# Find the necessary distinction among actual outcomes

A bare split of two abstract states need not involve options that can
deliver either state. Show where positive evidence passes a constraint
to the collective coverage rule, and when equal-answer paths can be
realized on the winning side. Only in that last step do we assume
closure of attainable outcomes and a lift of physical continuations.
-/
set_option autoImplicit false
namespace OutcomeEvidence

open EvidenceClosure DisclosedEnds RequiredQuestion Dao.Core.Unfolding Dao.Core.JointKernel
open Intrinsic (Inquiry)

universe u v w i w' i' z
variable {S : Type u} {A : Type v} {C : Type w} {I : Type i}
  {C' : Type w'} {I' : Type i'} {X : Type z}
  (P : Process S A) (W : X → S → Prop) (F : Inquiry S C I) (G : Inquiry S C' I')
  {E N : X → X → Prop} {x y : X} {p : S → Prop}

/-- If old comparisons force x above y but a compatible goal separates
them, some actual positive instance must be covered by negative ones.
Every attainable outcome of that option can be followed through the
old readings to a real outcome of an option where p is impossible. -/
theorem clash (forced : Forced (Atom P F.state W) E x y)
    (respects : ∀ a b, E a b → Hits W b p → Hits W a p)
    (yes : Hits W y p) (no : ¬ Hits W x p) :
    ∃ a, Forced (Atom P F.state W) E x a ∧ Hits W a p ∧
      ∀ s, W a s → ∃ b t, Forced (Atom P F.state W) E x b ∧ ¬ Hits W b p ∧
        W b t ∧ Reach (withJumps P F.state) s t := by
  let R := Forced (Atom P F.state W) E x
  let V := fun a => R a ∧ ¬ Hits W a p
  have c := closed (Atom P F.state W) E x
  apply Classical.byContradiction
  intro absent
  have inv : Closed (Atom P F.state W) E V := by
    constructor
    · exact fun a b e h => ⟨c.follow a b e h.1,fun hit => h.2 (respects _ _ e hit)⟩
    · intro a cov
      have ra := c.cover a fun s at' =>
        let ⟨b,vb,bs⟩ := cov s at'
        ⟨b,vb.1,bs⟩
      refine ⟨ra,fun good => absent ⟨a,ra,good,?_⟩⟩
      intro s as'
      obtain ⟨b,⟨rb,miss⟩,t,bt,path⟩ := cov s ⟨s,as',.refl _ _⟩
      exact ⟨b,t,rb,miss,bt,path⟩
  exact (forced V inv ⟨refl _ _ _,no⟩).2 yes

/-- Collapse an interleaving of physical moves and readout jumps
to one physical continuation followed by one equality of readings. -/
theorem realize (lift : ReachLift P F.state) {s t : S}
    (mixed : Reach (withJumps P F.state) s t) :
    ∃ u, Reach P s u ∧ F.Same u t := by
  let R := fun t => ∃ u, Reach P s u ∧ F.state u = F.state t
  have inv : Invariant (withJumps P F.state) R := by
    rintro a m b step ⟨u,su,eq⟩
    cases m with
    | none => exact ⟨u,su,eq.trans step⟩
    | some act =>
      obtain ⟨v,uv,same⟩ := lift u a eq b (.ofStep (a := act) step)
      exact ⟨v,su.trans uv,same⟩
  obtain ⟨u,su,eq⟩ := inv.reach mixed ⟨s,.refl _ _,rfl⟩
  exact ⟨u,su,F.state_eq.mp eq⟩

def ClosedOutcomes := ∀ a, Invariant P (W a)

theorem actualPair (lift : ReachLift P F.state) (continued : ClosedOutcomes P W)
    (forced : Forced (Atom P F.state W) E x y) (stable : Invariant P p)
    (respects : ∀ a b, E a b → Hits W b p → Hits W a p)
    (yes : Hits W y p) (no : ¬ Hits W x p) :
    ∃ a b s t, W a s ∧ W b t ∧ F.Same s t ∧ p s ∧ ¬ Hits W b p := by
  obtain ⟨a,_,⟨u,au,pu⟩,covered⟩ := clash P W F forced respects yes no
  obtain ⟨b,t,_,miss,bt,mixed⟩ := covered u au
  obtain ⟨s,us,same⟩ := realize P F lift mixed
  exact ⟨a,b,s,t,(continued a).reach us au,bt,same,stable.reach us pu,miss⟩

/-- One rejection for every account. A separating finite question may
depend on the account and the pair of outcomes; it need not itself
express the possibly infinitary, persistent goal. -/
theorem experiment (lift : ReachLift P F.state) (continued : ClosedOutcomes P W)
    (support : G.Supported) (no : ¬ Fits (End P F) (Hits W) E N)
    (fit : Fits (End P G) (Hits W) E N) :
    ∃ x y, N x y ∧ ∀ f, Explains (End P G) (Hits W) E N f →
      ∃ p a b s t q, f p ∧ Hits W y p ∧ ¬ Hits W x p ∧
        W a s ∧ W b t ∧ F.Same s t ∧ p s ∧ ¬ Hits W b p ∧
        G.Finitary q ∧ q s ∧ ¬ q t := by
  have bad : ∃ x y, N x y ∧ Forced (Atom P F.state W) E x y := by
    exact Classical.byContradiction fun absent =>
      no ((fitsIff (RequiredQuestion.basis P W F)).mpr fun x y n h => absent ⟨x,y,n,h⟩)
  obtain ⟨x,y,n,forced⟩ := bad
  refine ⟨x,y,n,?_⟩
  intro f ok
  apply Classical.byContradiction
  intro none
  apply ok.2.2 _ _ n
  intro p chosen yes
  apply Classical.byContradiction
  intro miss
  have ep := (eligibleIff fit p).mpr ⟨f,ok,chosen⟩
  obtain ⟨a,b,s,t,as',bt,same,ps,absent⟩ :=
    actualPair P W F lift continued forced ep.1.1 ep.2 yes miss
  have diff : ¬ G.FinSame s t := fun eq =>
    absent ⟨t,bt,((G.finSame_eq_same_of_supported support s t).mp eq p ep.1.2).mp ps⟩
  obtain ⟨q,finite,qs,qt⟩ := G.not_finSame_iff.mp diff
  exact none ⟨p,a,b,s,t,q,chosen,yes,miss,as',bt,same,ps,absent,finite,qs,qt⟩

#print axioms clash
#print axioms realize
#print axioms actualPair
#print axioms experiment

end OutcomeEvidence
