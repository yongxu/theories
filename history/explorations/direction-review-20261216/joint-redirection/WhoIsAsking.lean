import RequestInContext

/-! Gather the offers made by local rules. The narrow list of possible authors is a consequence used to check examples, not an input to the rule. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

namespace Repair
variable {i : H} {f : Call H} {t : Scene H}

def offer (s t : Scene H) (i : H) :=
  if (atEnd s t i).card = 1 then atEnd s t i else ∅

def proposed (s t : Scene H) :=
  t.here.biUnion (fun j => (atEnd s t j).image (j,·))

def voluntary (s t : Scene H) := t.here.biUnion (offer s t)

theorem allSuggestions (a : Sound t) :
    (i,f) ∈ proposed s t ↔ f ∈ atEnd s t i := by
  rw [proposed,mem_biUnion]
  constructor
  · rintro ⟨j,_,u⟩
    obtain ⟨g,v,eq⟩ := mem_image.mp u
    cases eq
    exact v
  intro p
  obtain ⟨g,k⟩ := mem_filter.mp (mem_filter.mp p).1
  have live : i ∈ t.here := participant (a.2.2.1 _ g) (k.imp mem_singleton.mp mem_singleton.mp)
  exact ⟨i,live,mem_image.mpr ⟨_,p,rfl⟩⟩

theorem oneSuffices (a : Sound s) (p : f ∈ voluntary s (act s e)) :
    Ready (act s e) f ∧ Visible (act s e) f ∧
    (act (act s e) f).here = s.here ∧ f ∉ (act (act s e) f).calls := by
  obtain ⟨j,_,r⟩ := mem_biUnion.mp p
  rw [offer] at r
  split at r
  · have k := request a r
    exact ⟨k.2.1,k.2.2.1,ifTaken a r⟩
  simp at r

/-- The event is supplied only to the proof that no author has been omitted. -/
def checkEnds (s : Scene H) (e : Call H) :=
  (s.parents.filter (fun g => child g = child e)).biUnion pair

theorem restrictAuthors (a : Sound s)
    (write : H → Finset (Call H))
    (ok : ∀ j, write j ⊆ atEnd s (act s e) j) :
    (act s e).here.biUnion write = (checkEnds s e).biUnion write := by
  ext g
  simp only [mem_biUnion]
  constructor
  · rintro ⟨j,_,p⟩
    obtain ⟨f,m,h,t,_⟩ := grounded a (ok j p)
    refine ⟨j,mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨m,h⟩,?_⟩,p⟩
    simp only [pair,mem_insert,mem_singleton]
    exact t.imp Eq.symm Eq.symm
  rintro ⟨j,_,p⟩
  exact ⟨j,participant ((live_act a e).2.2.1 _ (request a (ok j p)).2.1.1)
    (request a (ok j p)).1,p⟩

theorem actualOffers (a : Sound s) (f : Call H) :
    voluntary s (act s f) = (checkEnds s f).biUnion (offer s (act s f)) := by
  apply restrictAuthors a
  intro i
  unfold offer
  split
  · exact Subset.refl _
  exact empty_subset _
end Repair

end Composite.Ties.Returns
