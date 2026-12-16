import SamePast

/-! Causal control: previously the two forms of retention were
indistinguishable. Change who formed A and P as in DifferentParents.
The first marked response is now later than the first use of M. -/
namespace Composite.Ties
variable {H : Type*} [Group H] [DecidableEq H] {s r v : Scene H} {l m : Script H}

def Before (s : Scene H) (l : Script H) (r : Scene H) :=
  Follows s l r ∧ Unopposed s l

theorem Before.more (a : Before s l r) (b : Before r m v) : Before s (l ++ m) v :=
  ⟨a.1.more b.1,(Solo.more (s := s) (l := l) (r := r) ⟨a.2,a.1.2⟩ ⟨b.2,b.1.2⟩).1⟩

theorem Before.same (a : Before s l r) :
    shareAfter s ∅ l = (r,∅) ∧ linkedAfter s ∅ l = (r,∅) := by
  rw [same_prefix a.1.1.2,same_along a.2,no_earlier a.1.1.2,a.1.2]
  exact ⟨rfl,rfl⟩

theorem linked_append (s : Scene H) (b : Marks H) (l r : Script H) :
    linkedAfter s b (l ++ r) = linkedAfter (linkedAfter s b l).1 (linkedAfter s b l).2 r := by
  induction l generalizing s b with
  | nil => rfl
  | cons f l ih => exact ih _ _

end Composite.Ties

namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset

def another (u b : Bool) : Script G :=
  common ++ [bornA u,bornP b] ++ [(V,P),(V,P),(V,A),(V,A),(X,M)] ++
    [(K,X),(U,K)] ++ [(U,A),(U,A),(B,P),(B,P),(U,K)]
def againL (u b : Bool) : Site :=
  let q := three u b
  {q with here := insert L q.here, parents := insert (K,X) q.parents}

local macro "showBoth" : tactic =>
  `(tactic| (simp only [Before,Ties.Follows,VisiblePath,Cold,scene_eq,Unopposed]; decide))

theorem before_change (u b : Bool) :
    Before root (past ++ another u b) (more (variant u b)) := by
  have o : Before root past prepared := ⟨from_sensing,before_scanning.1⟩
  have a : Before prepared [(X,V),(X,K)] (both true) := by showBoth
  have d : Before (both true) [(K,U),(T,W)] smallB := by showBoth
  have c : Before smallB [bornA u,bornP b] (wider u b) := by cases u <;> cases b <;> showBoth
  have m : Before (wider u b) [(V,P),(V,P)] (paidP u b) := by cases u <;> cases b <;> showBoth
  have e : Before (paidP u b) [(V,A),(V,A)] (paidA u b) := by cases u <;> cases b <;> showBoth
  have f : Before (paidA u b) [(X,M)] (three u b) := by cases u <;> cases b <;> showBoth
  have g : Before (three u b) [(K,X)] (againL u b) := by cases u <;> cases b <;> showBoth
  have p : Before (againL u b) [(U,K)] (more (four u b)) := by cases u <;> cases b <;> showBoth
  have h : Before (more (four u b)) [(U,A),(U,A)] (more (withA u b)) := by
    cases u <;> cases b <;> showBoth
  have i : Before (more (withA u b)) [(B,P),(B,P)] (more (withB u b)) := by
    cases u <;> cases b <;> showBoth
  have j : Before (more (withB u b)) [(U,K)] (more (variant u b)) := by
    cases u <;> cases b <;> showBoth
  exact o.more (((((a.more d).more c).more ((m.more e).more f)).more (g.more p)).more
    ((h.more i).more j))

theorem all_unchanged (u b : Bool) :
    inventories old (past ++ another u b) = inventories old (past ++ supplement) := by
  have m : run old past = prepared.here := by
    change run root.here past = _
    rw [← Ties.same_matter,from_sensing.2]
  have h : run prepared.here common = smallB.here := by
    rw [← Ties.same_matter,grow.2]
  change inventories old (past ++ another u b) = inventories old (past ++ another true false)
  simp only [another,list_append,append,m,h,(both_births u b).2.2.1,(both_births true false).2.2.1,
    (both_births u b).2.2.2,(both_births true false).2.2.2]

theorem through_competition : Solo root (past ++ supplement) expanded :=
  ⟨(before_change true false).2,actual_competition.2⟩

theorem structural_start :
    linkedAfter root ∅ (past ++ supplement ++ [(T,X)]) = (twoOpen,twoOpen.calls) := by
  have k : Solo expanded [(T,X)] twoOpen := ⟨⟨by decide,trivial⟩,two_replies.2.1⟩
  have b := through_competition.more k
  rw [same_along b.1,b.2]
  have append (s : Site) (m : Marks G) (l r : Script G) :
      kinAfter s m (l ++ r) = kinAfter (sceneAfter s l) (kinAfter s m l) r := by
    induction l generalizing s m with
    | nil => rfl
    | cons f l ih => exact ih _ _
  rw [append,actual_competition.2,both_offers.2.2.1,kinAfter,kinAfter,two_replies.2.2.2.2.2.2.1]

end Composite.Possibility.Four.Echo.Linked.Crossing
