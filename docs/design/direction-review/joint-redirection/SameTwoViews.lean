import HearingItAtHome

/-! The reader need not know which contacts are permitted. Comparing the two outermost reports filters old records even if they used to be outside the current set of reporters. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {n : ℕ} {f : Call H} {allow hears : Call H → Bool}

/-- The rule depends on x and local records, not on the intervention
set, the initial global state or the source of a direct notice. -/
def byChange (x : H) (before now : Scene H) : Bool :=
  decide (∃ g ∈ now.cuts, incidentTo before.here g ∧ g ∉ before.cuts ∧ child g = x)

def compareLast (x : H) (pre post : Reports H n) :=
  byChange x (pre (Fin.last n)) (post (Fin.last n))

theorem reporters (a : Sound s) (r : Ready s e) :
    (view s (layer s e n)).here = layer s e n :=
  inter_eq_left.mpr (insideLayer a r _)

theorem withoutList (a : Sound s) (r : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) (can : testBefore allow s e n x) :
    withdrawnBy allow (compareLast x (readings s e n)) s e x := by
  unfold withdrawnBy compareLast byChange
  simp only [readings,Fin.val_last,reporters a r,decide_eq_true_eq]
  constructor
  · exact ⟨fun ⟨_,yes,_,no,_⟩ => (no yes).elim,fun z => (z live).elim⟩
  intro f permitted h _
  rw [goneJustNow live h]
  constructor
  · rintro ⟨j,inNext,nearby,newOne,rfl⟩
    have never : j ∉ s.cuts := fun p => newOne (mem_filter.mpr ⟨p,nearby⟩)
    have c := (mem_filter.mp inNext).1
    rw [act,if_pos h] at c
    split at c
    · rw [(mem_insert.mp (mem_filter.mp c).1).resolve_right never]
    exact (never (erase_subset _ _ c)).elim
  intro eq
  obtain ⟨hit,newOne⟩ := can f (mem_filter.mpr ⟨possibleExactly.mpr h,eq⟩) permitted
  subst x
  rw [act,if_pos h,if_pos live]
  exact ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_insert_self _ _,contactSurvives h⟩,
      onList (beforeVisible live r far h) hit⟩,hit,fun u => newOne (mem_filter.mp u).1,rfl⟩

theorem oneForAll (a : Sound s) (r : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1))
    (works : ∃ rule : Option H → Reports H n → Bool, answersWithNotice allow hears rule s e x) :
    answersWithNotice allow hears (defaultIfQuiet x (compareLast x (readings s e n))) s e x := by
  have k := (thoseTheyMiss a r live far).mp works
  have g := withoutList a r live far k
  refine ⟨g.1,?_⟩
  intro f p h go
  rw [told]
  split
  · rw [defaultIfQuiet,decide_eq_true_eq,goneJustNow live h]
  next no => exact g.2 f (by simp [silentPart,p,no]) h go

theorem oneMoreLayer (c : f ∈ causes s x) (live : x ∈ s.here)
    (old : f ∈ s.cuts) (hit : incidentTo (layer s e n) f) (v : Visible s f) :
    x ∈ layer s e (n+2) := by
  have sub : pair f ⊆ layer s e (n+1) := by
    intro y g
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨old,hit⟩,g⟩)))
  obtain ⟨en,rfl⟩ := causeFacts c
  exact nearMono sub s (v en live)

end Composite.Ties.Returns
