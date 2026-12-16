import BeforeKnowing
import RequiredAnswer

/-! One extra attempt changes whether a participant has to wait
before causing an actual change. Here the report becomes available
between the first attempt and the choice of the remaining plan. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review.Late.Online
open Composite Finset JointDecision.Hidden JointDecision.Hidden.Delivery JointDecision.Attempts
noncomputable section
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

def room (d : Two G) (p q : Past) (left : ℕ) :=
  ∃ c : Call G, (∀ k, enabled (givenStock d powers p q k) c.1 c.2) ∧
    ∀ v : Bool, ∃ tree, ∀ k : Bool,
      let start := givenStock d powers p q k
      let goal := want d powers p q (if k then v else !v)
      (goal ⊆ start ∧ d.a ∉ start) ∧
      leavesOnly d.a (step start c.1 c.2) goal left tree

variable (fr : d.Free)

include fr in
theorem toggle (p q : Past) (k : Bool) :
    let s := givenStock d powers p q k
    enabled s (partner d p) (d.mark q) ∧
    step s (partner d p) (d.mark q) = givenStock d powers p q (!k) := by
  let t := both d powers p q
  let z := extra d p q
  have on : enabled t (partner d p) (d.mark q) := ⟨inBoth _ _ _ _ (mem_insert_self ..),
    inBoth _ _ _ _ (mem_insert_of_mem (availableMark fr q.property)),clashMark fr _ _⟩
  have back : step (insert z t) (partner d p) (d.mark q) = t := consume fr q.property p.val
  cases k
  · have fwd := Composite.undo (insert z t) (partner d p) (d.mark q)
    rw [back] at fwd
    exact ⟨on,fwd⟩
  exact ⟨enabledMore (subset_insert z t) on,back⟩

variable (ne : p ≠ q)
include fr ne

theorem knownStock :
    ∃ c : Bool → Call G, ∀ k : Bool,
      let z := step (givenStock d powers p q k) (c k).1 (c k).2
      z = both d powers p q ∧ ∀ v, close z (want d powers p q v) := by
  refine ⟨fun k => if k then (partner d p,d.mark q) else (d.a,d.a),?_⟩
  intro k
  generalize h : (fun k : Bool => if k then (partner d p.val,d.mark q.val) else (d.a,d.a)) k = c
  have e : step (givenStock d powers p q k) c.1 c.2 = both d powers p q := by
    rw [← h]
    cases k
    · exact if_neg (fun h => h.2.2 rfl)
    exact (toggle fr p q true).2
  dsimp only
  rw [e]
  refine ⟨rfl,?_⟩
  intro v
  obtain ⟨_,x,y,hxy⟩ := direct fr (show p.val ≠ q.val from fun t => ne (Subtype.ext t))
    (spacedPair ne) v
  exact ⟨[(x,y)],le_rfl,by rw [run,run,← hxy,Composite.undo]⟩

theorem spare (left : ℕ) : room d p q left ↔ 2 ≤ left := by
  constructor
  · rintro ⟨c,_,can⟩
    by_contra small
    have same (v : Bool) : c = probe d p q v := by
      apply (bothCases fr ne _ _).mp
      obtain ⟨tree,works⟩ := can v
      intro k
      exact ⟨JointDecision.Attempts.path _ left tree,(size ..).trans (by omega),(works k).2.1⟩
    exact Bool.false_ne_true (twoProbes fr ne ((same false).symm.trans (same true)))
  intro time
  obtain ⟨n,rfl⟩ : ∃ n, left = n+2 := ⟨left-2,by omega⟩
  refine ⟨(partner d p,d.mark q),fun k => (toggle fr p q k).1,?_⟩
  intro v
  obtain ⟨tree,works⟩ := anyPair fr (show p.val ≠ q.val from fun e => ne (Subtype.ext e))
    (spacedPair ne) p.property q.property (!v) v n
  refine ⟨tree,?_⟩
  intro k
  dsimp only
  constructor
  · have sub : want d powers p q (if k then v else !v) ⊆ both d powers p q := by
      split_ifs <;> unfold want <;> split
      all_goals first | exact inBoth .. | rw [eitherOrder];exact inBoth ..
    cases k
    · exact ⟨sub,stillAbsent fr _ _ _⟩
    exact ⟨sub.trans (subset_insert ..),withoutA fr _ _ _⟩
  rw [(toggle fr p q k).2]
  cases k
  · exact works true
  exact works false

end
end InTime.Arrivals.Review.Late.Online

/-! Reverse the rule that says when to retain the earlier partner.
The opposite convention fits exactly the same opportunity and
memory constraints here. It never prescribes the same outcome. -/
namespace InTime.Arrivals.Review
open Composite Later Missing JointDecision.Hidden.Delivery
noncomputable section
open Classical
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {E : Type v} {I V : Type} {allowed : (I → Prop) → Prop}

def oppositeRule (issue : (E → Prop) → Prop) (s : E → Prop) := ¬ issue s

theorem oppositeAnswer (issue : (E → Prop) → Prop) (r : Option E → Prop) :
    question (oppositeRule issue) r ↔ ¬ question issue r := by
  unfold question oppositeRule
  tauto

theorem otherReading (issue : (E → Prop) → Prop) (view : (Option E → Prop) → I → V) :
    possible view allowed (fun r z => z ↔ question (oppositeRule issue) r) ↔
    possible view allowed (fun r z => z ↔ question issue r) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun z => ¬f z,?_⟩
    intro r l valid
    exact (not_congr ((h r l valid).trans (oppositeAnswer issue r))).trans not_not
  rintro ⟨f,h⟩
  exact ⟨fun z => ¬f z,fun r l valid =>
    (not_congr (h r l valid)).trans (oppositeAnswer issue r).symm⟩

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem equalOpportunity (n : ℕ) (safe : Bool) (issue : (E → Prop) → Prop)
    (view : (Option E → Prop) → I → V) (existsMask : ∃ l, allowed l) :
    accomplish d p q n safe (oppositeRule issue) view allowed ↔
    accomplish d p q n safe issue view allowed := by
  rw [actionIff fr ne _ _ _ _ existsMask,actionIff fr ne _ _ _ _ existsMask,otherReading]

theorem contrary (issue : (E → Prop) → Prop) (w : Route) (s : E → Prop) :
    want d powers p q (retainEarlier (oppositeRule issue) w s) ≠
      want d powers p q (retainEarlier issue w s) := by
  apply (distinctResults fr (show p.val ≠ q.val from fun h => ne (Subtype.ext h))).ne
  by_cases h : issue s <;> cases e : w.earlier <;>
    simp [retainEarlier,oppositeRule,h,result,e]

/-- The same local reports and the same contact process permit both
interpretations. Each actually requires a different first move.
Here v is the only bit emitted after the two meetings. -/
theorem contraryBeginnings (v : Bool) :
    let act := Late.Online.probe d p q
    act v ≠ act (!v) ∧ ∀ b ∈ ({v,!v} : Set Bool),
      ∀ k : Bool, close (step (givenStock d powers p q k) (act b).1 (act b).2)
        (want d powers p q (if k then b else !b)) := by
  refine ⟨(Late.Online.twoProbes fr ne).ne (by cases v <;> decide),?_⟩
  intro b _
  exact (Late.Online.bothCases fr ne b _).mpr rfl

end
end InTime.Arrivals.Review
