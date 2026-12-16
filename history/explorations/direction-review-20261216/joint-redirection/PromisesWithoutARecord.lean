import TwoContactsForEach

/-! No named item requests. No event for a report. A stage is a set
of *unordered contacts* one can guarantee to keep available along
both executions. A single plan has to honor the entire set. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Blind
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G}
    {d : Scene s} {r q : Link s → Prop}

def protects (d : Scene s) (r : Link s → Prop) (t : State G) (p : Plan G) :=
  d.goal ∈ finish t d.limit p ∧
    ∀ k ≤ d.limit, ∀ i, r i → able (finish t k p) i

def admits (d : Scene s) (r : Link s → Prop) :=
  ∃ p, protects d r s p ∧ protects d r (insert d.goal s) p

def noReport (r : Link s → Prop) : Request (Link s)
  | none => True
  | some i => r i

theorem uses (d : Scene s) (r : Link s → Prop) :
    admits d r ↔ possibleWhile (guard s touches (noReport r)) s d.goal d.limit := by
  unfold admits possibleWhile protects fulfills
  simp only [protectsLinks,noReport]

/-- Same stages as the part of the earlier graph after renouncing
the evidence. No prior decision is needed to define admits itself. -/
theorem corresponds (d : Scene s) (r : Link s → Prop) :
    admits d r ↔ (relations (one d)).possible (noReport r) := by
  rw [uses]
  change _ ↔ ∀ a, a = d → feasible a touches (noReport r)
  rw [forall_eq]
  rw [feasible,fromRecord (belongs ..) d.absent d.attainable]
  have same : otherReport (noReport r) = false := by simp [otherReport,noReport]
  simp [same]

theorem less (ok : admits d r) (incl : ∀ i, q i → r i) : admits d q := by
  obtain ⟨p,⟨l,hl⟩,h,hr⟩ := ok
  exact ⟨p,⟨l,fun k t i x => hl k t i (incl i x)⟩,h,fun k t i x => hr k t i (incl i x)⟩

def around (x : Partner d) (i : Link s) := touches i x.val.val
def rest (x : Partner d) : Link s → Prop := fun i => ¬around x i

theorem belongsTo (x : Partner d) : x.val.val ∈ actsWith s d.goal :=
  mem_filter.mpr ⟨x.val.property,x.property⟩

theorem classification (cost : costly d) (r : Link s → Prop) :
    admits d r ↔ ∃ x : Partner d, ∀ i, r i → rest x i := by
  rw [uses]
  have sub := belongs s touches (noReport r)
  have fail := lossExactly sub d.absent d.attainable
  obtain ⟨closed,no,_⟩ := (lossExactly (Subset.refl _) d.absent d.attainable).mp cost
  constructor
  · intro ok
    have missing : ¬actsWith s d.goal ⊆ guard s touches (noReport r) :=
      fun full => fail.mpr ⟨closed,no,full⟩ ok
    obtain ⟨x,m,h⟩ := not_subset.mp missing
    obtain ⟨mx,act⟩ := mem_filter.mp m
    exact ⟨⟨⟨x,mx⟩,act⟩,fun i wanted touch =>
      h ((guarded _ _ _).mpr ⟨mx,i,wanted,touch⟩)⟩
  rintro ⟨x,free⟩
  by_contra neg
  have held := (fail.mp neg).2.2 (belongsTo x)
  obtain ⟨_,i,asked,act⟩ := (guarded _ _ _).mp held
  exact free i asked act

/-- A contact has two distinct endpoints. Its identity carries
no record of the orientation in which it was supplied. -/
theorem determined {x y : G} (ne : x ≠ y) (i : Link s)
    (a : touches i x) (b : touches i y) : i.val = {x,y} := by
  obtain ⟨u,v,h,_⟩ := original.mp i.property
  unfold touches at a b
  rw [h] at a b ⊢
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact (ne rfl).elim
  · rfl
  · rw [pair_comm]
  exact (ne rfl).elim

theorem leavesOnlyOne (cost : costly d) {x y : Partner d}
    (sub : ∀ i, rest x i → rest y i) : x = y := by
  by_contra ne
  have diff : y.val.val ≠ x.val.val := fun h => ne (Subtype.ext (Subtype.ext h.symm))
  obtain ⟨a,b,ab,l,r⟩ := twoLinks cost (belongsTo y)
  have same (i : Link s) (m : touches i y.val.val) : i.val = {y.val.val,x.val.val} := by
    have needed : touches i x.val.val := Classical.byContradiction fun h => sub i h m
    exact determined diff i m needed
  exact ab (Subtype.ext ((same a l).trans (same b r).symm))

end JointDecision.Attempts.Futures.Handoff.Blind
