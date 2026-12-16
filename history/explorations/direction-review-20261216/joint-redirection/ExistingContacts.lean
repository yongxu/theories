import WhenTheRecordMatters

/-! Commitments phrased in terms of continuing opportunities rather
than individual items. Both orders of a contact give ONE request.
The requirement concerns opportunities after each prefix; it does
not assert that all those contacts will actually be used together. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G}
    {a b z : G} {n : ℕ} {p : Plan G}

def links (s : State G) : Finset (State G) :=
  ((s ×ˢ s).filter (fun xy => xy.1*xy.2 ≠ xy.2*xy.1)).image (fun xy => {xy.1,xy.2})

abbrev Link (s : State G) := ↥(links s)

theorem original {e : State G} :
    e ∈ links s ↔ ∃ x y, e = {x,y} ∧ enabled s x y := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨both,act⟩ := mem_filter.mp m
    obtain ⟨hx,hy⟩ := mem_product.mp both
    exact ⟨x,y,rfl,hx,hy,act⟩
  rintro ⟨x,y,rfl,hx,hy,act⟩
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,act⟩,rfl⟩

def touches (i : Link s) (x : G) := x ∈ i.val
def able (t : State G) (i : Link s) := ∃ x y, i.val = {x,y} ∧ enabled t x y

theorem holds (i : Link s) : able t i ↔ i.val ⊆ t := by
  constructor
  · rintro ⟨x,y,e,m,h,_⟩
    rw [e];exact insert_subset m (singleton_subset_iff.mpr h)
  intro sub
  obtain ⟨x,y,e,_,_,act⟩ := original.mp i.property
  rw [e] at sub
  exact ⟨x,y,e,sub (by simp),sub (by simp),act⟩

theorem asksFor (r : Request (Link s)) :
    guard s touches r ⊆ t ↔ ∀ i, r (some i) → able t i := by
  constructor
  · intro sub i hi
    apply (holds i).mpr
    have orig := (holds i (t := s)).mp (original.mp i.property)
    intro x m
    exact sub ((guarded _ _ _).mpr ⟨orig m,i,hi,m⟩)
  intro all x m
  obtain ⟨_,i,hi,h⟩ := (guarded _ _ _).mp m
  exact (holds i).mp (all i hi) h

theorem protectsLinks (r : Request (Link s)) :
    keptDuring (guard s touches r) t (path t n p) ↔
      ∀ k ≤ n, ∀ i, r (some i) → able (finish t k p) i :=
  ⟨fun ok _ time => (asksFor r).mp (keptAt ok time),
    fun ok => throughDeadline fun _ time => (asksFor r).mpr (ok _ time)⟩

/-- For a single actual plan from a connected material, insisting on
all old links or on all old items amounts to the same constraint. -/
theorem whole (way : connected s t) :
    keptDuring s t (path t n p) ↔ ∀ k ≤ n, ∀ i : Link s, able (finish t k p) i := by
  constructor
  · intro ok k time i
    exact (holds _).mpr (((holds _).mp (original.mp i.property)).trans (keptAt ok time))
  intro ok
  apply throughDeadline
  intro k time x m
  by_contra gone
  obtain ⟨y,yes,_⟩ := remembered (way.trans (connected.after p k)) m gone
  let i : Link s := ⟨{y,x},original.mpr ⟨_,_,rfl,yes⟩⟩
  exact gone ((holds _).mp (ok k time i) (by simp [i]))

theorem bothStarts (d : Scene s) (l r : Plan G) :
    (keptDuring s s (path s d.limit l) ∧
      keptDuring s (insert d.goal s) (path (insert d.goal s) d.limit r)) ↔
    (∀ k ≤ d.limit, ∀ i : Link s, able (finish s k l) i) ∧
    (∀ k ≤ d.limit, ∀ i : Link s, able (finish (insert d.goal s) k r) i) := by
  obtain ⟨L,k,h⟩ := rightTime d.absent d.attainable
  obtain ⟨M,_,e⟩ := withoutResidue d.absent (d := d.limit) ⟨L,k.le,h⟩
  exact and_congr (whole ⟨[],rfl⟩) (whole ⟨M,e⟩)

end JointDecision.Attempts.Futures.Handoff
