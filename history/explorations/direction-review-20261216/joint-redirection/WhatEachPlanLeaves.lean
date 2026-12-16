import RecoveredParticipants

/-! Throw away requests. Keep only behavior of successful plans:
for each, which old contacts remain possible at all tested times on
both executions? Duplicate plans and strict subsets can be discarded.
We can even restrict to exact final reunion. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Blind
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {d : Scene s} {p : Plan G} {r : Link s → Prop}

def succeeds (d : Scene s) (p : Plan G) :=
  d.goal ∈ finish s d.limit p ∧ d.goal ∈ finish (insert d.goal s) d.limit p

def reunited (d : Scene s) (p : Plan G) :=
  finish s d.limit p = insert d.goal s ∧
    finish (insert d.goal s) d.limit p = insert d.goal s

def kept (d : Scene s) (p : Plan G) (i : Link s) :=
  ∀ k ≤ d.limit,
    able (finish s k p) i ∧ able (finish (insert d.goal s) k p) i

theorem attained (ok : succeeds d p) : admits d (kept d p) :=
  ⟨p,⟨ok.1,fun k t _ h => (h k t).1⟩,ok.2,fun k t _ h => (h k t).2⟩

theorem reunited.succeeds (ok : reunited d p) : succeeds d p :=
  ⟨by rw [ok.1];exact mem_insert_self ..,by rw [ok.2];exact mem_insert_self ..⟩

theorem maximal (cost : costly d) (x : Partner d) (ok : succeeds d p)
    (safe : ∀ i, rest x i → kept d p i) : kept d p = rest x := by
  obtain ⟨y,h⟩ := (classification cost _).mp (attained ok)
  have eq := leavesOnlyOne cost (x := x) (y := y) (fun i m => h i (safe i m))
  subst y
  exact funext fun i => propext ⟨h i,safe i⟩

/-- The exact same final materials and the same deadline, whichever
maximal set of opportunities is retained. -/
theorem physically (cost : costly d) (x : Partner d) :
    ∃ p, reunited d p ∧ kept d p = rest x := by
  obtain ⟨p,only,_⟩ := criticalChoice d.absent d.attainable cost (belongsTo x)
  have result : reunited d p := only.2.2 _ (byWhatTime d.absent (rightTime d.absent d.attainable))
  obtain ⟨l,r⟩ := only.keeps (m := d.limit) (erase_subset x.val.val s) (by simp)
  refine ⟨p,result,maximal cost x result.succeeds ?_⟩
  intro i present k time
  have old := (holds i (t := s)).mp (original.mp i.property)
  have contained : i.val ⊆ s.erase x.val.val := fun y m =>
    mem_erase.mpr ⟨fun e => present (show x.val.val ∈ i.val from e ▸ m),old m⟩
  exact ⟨(holds _).mpr (contained.trans (keptAt l time)),
    (holds _).mpr (contained.trans (keptAt r time))⟩

/-- Named by their actual observations, not by an item, plan index
or request. K can be any class containing all exact reunions and
consisting only of successful plans. -/
def frontier (d : Scene s) (K : Plan G → Prop) (q : Link s → Prop) :=
  (∃ p, K p ∧ kept d p = q) ∧
    ∀ p, K p → (∀ i, q i → kept d p i) → kept d p = q

theorem sharp (cost : costly d) {K : Plan G → Prop}
    (inward : ∀ p, reunited d p → K p) (outward : ∀ p, K p → succeeds d p) :
    frontier d K r ↔ ∃ x : Partner d, r = rest x := by
  constructor
  · rintro ⟨⟨p,good,rfl⟩,best⟩
    obtain ⟨x,h⟩ := (classification cost _).mp (attained (outward p good))
    obtain ⟨q,yes,exactly⟩ := physically cost x
    have eq := best q (inward _ yes) (by rw [exactly];exact h)
    exact ⟨x,eq.symm.trans exactly⟩
  rintro ⟨x,rfl⟩
  obtain ⟨p,yes,eq⟩ := physically cost x
  exact ⟨⟨p,inward _ yes,eq⟩,fun q h => maximal cost x (outward q h)⟩

theorem sameFrontier (cost : costly d) (q : Link s → Prop) :
    frontier d (succeeds d) q ↔ frontier d (reunited d) q :=
  (sharp cost (fun _ h => h.succeeds) (fun _ h => h)).trans
    (sharp cost (fun _ h => h) (fun _ h => h.succeeds)).symm

end JointDecision.Attempts.Futures.Handoff.Blind
