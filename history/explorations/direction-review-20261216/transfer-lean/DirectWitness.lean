import OutcomeEvidence

/-!
# Locating a necessary *direct* question

Keep all action labels and the continuation operations. Change only the
direct questions. If two outcomes were indistinguishable but no longer
are, some pair of continuations under the same finite action word still
has identical old answers and differs on a new direct question. The
word is existential. Nothing forces the two chosen continuations.
-/
set_option autoImplicit false
namespace DirectWitness

open EvidenceClosure DisclosedEnds RequiredQuestion OutcomeEvidence
open Dao.Core.Unfolding Dao.Core.JointKernel
open Intrinsic (Inquiry)

universe u v w z w'
variable {S : Type u} {A : Type v} {C : Type w} {B : Type w'} {X : Type z}
  (P : Process S A) (old : C → S → Prop) (new : B → S → Prop) {s t : S}

abbrev tests (ask : C → S → Prop) : Inquiry S C A :=
  Inquiry.may ask (fun a x y => P.step x a y)

theorem lift : ReachLift P (tests P old).state := by
  let F := tests P old
  have r : (fun x y => F.state x = F.state y) = F.Same := by
    funext x y
    exact propext F.state_eq
  have stab : F.Stable (fun x y => F.state x = F.state y) := r.symm ▸ F.stable_same
  exact reachLiftOfFiberLift ((Inquiry.stable_may_fiber_iff P old F.state).mp stab).2

theorem direct (same : (tests P old).Same s t) (diff : ¬ (tests P new).Same s t) :
    ∃ (l : List A), ∃ u v b, Trace P s l u ∧ Trace P t l v ∧
      (tests P old).Same u v ∧ ¬ (new b u ↔ new b v) := by
  let F := tests P old
  let G := tests P new
  let R := fun u v => (∃ l, Trace P s l u ∧ Trace P t l v) ∧ F.Same u v
  have matchStep : ∀ a, Intrinsic.Matches (fun x y => P.step x a y) F.Same :=
    ((Inquiry.stable_may_iff F.same_equiv).mp F.stable_same).2
  apply Classical.byContradiction
  intro missing
  apply diff
  refine G.coarsest (R := R) ⟨?_,?_⟩ ⟨⟨[],.nil _,.nil _⟩,same⟩
  · rintro b u v ⟨⟨l,su,tv⟩,uv⟩
    exact Classical.byContradiction fun miss => missing ⟨l,u,v,b,su,tv,uv,miss⟩
  · rintro a p invariant u v ⟨⟨l,su,tv⟩,uv⟩
    have carry : ∀ u' v', P.step u a u' → P.step v a v' → F.Same u' v' → R u' v' :=
      fun _ _ left right eq => ⟨⟨l ++ [a],
        traceAppendIff.mpr ⟨_,su,traceSingletonIff.mpr left⟩,
        traceAppendIff.mpr ⟨_,tv,traceSingletonIff.mpr right⟩⟩,eq⟩
    constructor
    · rintro ⟨u',step,yes⟩
      obtain ⟨v',st,eq⟩ := matchStep a uv step
      exact ⟨v',st,(invariant (carry u' v' step st eq)).mp yes⟩
    · rintro ⟨v',step,yes⟩
      obtain ⟨u',st,eq⟩ := matchStep a (F.same_equiv.symm uv) step
      exact ⟨u',st,(invariant (carry u' v' st step (F.same_equiv.symm eq))).mpr yes⟩

variable (W : X → S → Prop) {E N : X → X → Prop}

/-- Realizable outcomes suffice. They can belong to different options
from the original rejection. A new distinction may come from better
information about an unchanged objective. -/
theorem needed (continued : ClosedOutcomes P W)
    (no : ¬ Fits (End P (tests P old)) (Hits W) E N)
    (fit : Fits (End P (tests P new)) (Hits W) E N) :
    ∃ x y, N x y ∧ ∀ f, Explains (End P (tests P new)) (Hits W) E N f →
      ∃ p a b u v c, f p ∧ Hits W y p ∧ ¬ Hits W x p ∧
        W a u ∧ W b v ∧ p u ∧ ¬ Hits W b p ∧
        (tests P old).Same u v ∧ ¬ (new c u ↔ new c v) := by
  let F := tests P old
  let G := tests P new
  have bad : ∃ x y, N x y ∧ Forced (Atom P F.state W) E x y :=
    Classical.byContradiction fun absent =>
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
    actualPair P W F (lift P old) continued forced ep.1.1 ep.2 yes miss
  have diff : ¬ G.Same s t := fun eq => absent ⟨t,bt,(eq p ep.1.2).mp ps⟩
  obtain ⟨l,u,v,c,su,tv,oldEq,now⟩ := direct P old new same diff
  exact none ⟨p,a,b,u,v,c,chosen,yes,miss,(continued a).trace su as',
    (continued b).trace tv bt,ep.1.1.trace su ps,absent,oldEq,now⟩

#print axioms lift
#print axioms direct
#print axioms needed

end DirectWitness
