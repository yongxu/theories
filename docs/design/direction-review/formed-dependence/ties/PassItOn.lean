import WhichEdge

/-! A contact is possible when Ready. Only marked contacts can initiate
under this additional dynamics. External attempts do not get a mark by
default. Both kinds of attempt use exactly the same update. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {p : H}
  {b : Marks H} {e : Call H}

/-- A contact can pass its mark to the connections created by its
own action. On a loss the severed links can also carry a fresh pulse.
Old marks on surviving pairs remain until used in an actual birth. -/
def dispatch (loss : Scene H → Marks H → H → Marks H) (s : Scene H) (b : Marks H) (e : Call H) : Marks H :=
  if enabled s.here e.1 e.2 then
    if child e ∈ s.here then
      let added := ((joins s e).filter (fun f => ¬touches (child f.1) e)).image (now (child e))
      loss s (b ∪ (if e ∈ b then added else ∅)) (child e)
    else
      let added := (s.later.filter (fun t => touches t.1 e)).image (release (child e))
      b.erase e ∪ (if e ∈ b then added else ∅)
  else b

abbrev conduct (s : Scene H) (b : Marks H) (e : Call H) := dispatch sever s b e

theorem still_here (h : b ⊆ s.calls) (p : H) : sever s b p ⊆ (remove s p).calls := by
  intro e q
  obtain ⟨u,k⟩ := mem_filter.mp q
  exact mem_filter.mpr ⟨(mem_union.mp u).elim (@h e) (fun f => (mem_filter.mp f).1),k⟩

theorem after_action (h : b ⊆ s.calls) (e : Call H) : conduct s b e ⊆ (act s e).calls := by
  unfold conduct dispatch act
  split
  · split
    · intro f u
      obtain ⟨k,n⟩ := mem_filter.mp u
      refine mem_filter.mpr ⟨?_,n⟩
      rcases mem_union.mp k with l|l
      · rcases mem_union.mp l with a|a
        · exact mem_union_left _ (h a)
        split at a
        · exact mem_union_right _ a
        · exact (notMem_empty _ a).elim
      · exact mem_union_left _ (mem_filter.mp l).1
    · intro f u
      rcases mem_union.mp u with a|a
      · exact mem_union_left _ (erase_subset_erase _ h a)
      split at a
      · exact mem_union_right _ a
      · exact (notMem_empty _ a).elim
  · exact h

def Lit (s : Scene H) (b : Marks H) (e : Call H) := Ready s e ∧ e ∈ b

/-- This is a local test on K's old incident links, followed by J's
own call test, plus the survival of both ends. -/
theorem lit_iff (s : Scene H) (p : H) (e : Call H) :
    Lit (remove s p) (sever s ∅ p) e ↔
    Ready (remove s p) e ∧ ∃ t ∈ s.later, touches t.1 e ∧ t.1 ≠ p ∧ t.2.2 ≠ p ∧
      place t.2.1 p t.2.2 ∈ s.cuts ∧ twiceAt t.2.1 t.2.2 p = t.1 := by
  simp only [Lit,arrival,routes,mem_filter]
  constructor
  · rintro ⟨a,_,t,⟨r,h⟩,q⟩
    exact ⟨a,t,r,q,h⟩
  · rintro ⟨a,t,r,q,h⟩
    exact ⟨a,a.1,t,⟨r,h⟩,q⟩

/-- All possible senders before a filter or routing rule is chosen. -/
def raw (s : Scene H) (p : H) := s.later.filter fun t =>
  t.1 ≠ p ∧ t.2.2 ≠ p ∧ place t.2.1 p t.2.2 ∈ s.cuts

def sources (s : Scene H) (e : Call H) :=
  if enabled s.here e.1 e.2 then
    if child e ∈ s.here then raw s (child e) else ∅
  else ∅

theorem possible (s : Scene H) (p : H) : routes s p ⊆ raw s p := by
  intro t h
  obtain ⟨a,b,c,d,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,b,c,d⟩

theorem silent_step (loss : Scene H → Marks H → H → Marks H)
    (none : ∀ p, raw s p = ∅ → loss s ∅ p = ∅)
    (h : sources s e = ∅) : dispatch loss s ∅ e = ∅ := by
  unfold sources at h
  unfold dispatch
  split
  next g =>
    rw [if_pos g] at h
    split
    next b =>
      rw [if_pos b] at h
      simpa using none _ h
    · simp
  · rfl

theorem quiet_conduct (h : sources s e = ∅) : conduct s ∅ e = ∅ := by
  refine silent_step _ ?_ h
  intro q a
  have n := possible s q
  rw [a,subset_empty] at n
  simp [sever,relay,receives,n]

/-- For a supplied history, check the stronger requirement that no
port could emit even between two consecutive external attempts. -/
def Cold (s : Scene H) : Script H → Prop
  | [] => True
  | e::l => sources s e = ∅ ∧ Cold (act s e) l

theorem cold_append (s : Scene H) (l r : Script H) :
    Cold s (l ++ r) ↔ Cold s l ∧ Cold (sceneAfter s l) r := by
  induction l generalizing s with
  | nil => simp [Cold,sceneAfter]
  | cons e l ih => simp only [List.cons_append,Cold,sceneAfter,ih,and_assoc]

end Composite.Ties
