import NoAnnouncement

/-! A coarser comparison can certify an occurrence somewhere in an
interval. It does not date the occurrence or keep its request alive. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

def Idle (k : H) (l : Script H) := ∀ e ∈ l, ¬touches k e
def Supported (s : Scene H) (k : H) := ∃ g ∈ s.parents, touches k g

def Unbroken (c : H) (s : Scene H) : Script H → Prop
  | [] => c ∈ s.here
  | e::l => c ∈ s.here ∧ Unbroken c (act s e) l

def Lost (s t : Scene H) (k c : H) (f : Call H) :=
  ∃ g ∈ s.parents, g ∉ t.parents ∧ touches k g ∧ address k g = (c,f)

def Matched (s t : Scene H) (k c : H) (f : Call H) :=
  (c,f) ∈ sends s t (fun _ => false) k ∧ gets s t c

def AtStep (s : Scene H) (e : Call H) (k c : H) (f : Call H) :=
  (c,f) ∈ sends s (act s e) (participated e) k ∧ gets s (act s e) c

def Occurred (k c : H) (f : Call H) (s : Scene H) : Script H → Prop
  | [] => False
  | e::l => AtStep s e k c f ∨ Occurred k c f (act s e) l

variable {s t : Scene H} {e f g : Call H} {k c : H} {l : Script H}

omit [Group H] [DecidableEq H] in
theorem Idle.cons (a : Idle k (e::l)) : ¬touches k e ∧ Idle k l :=
  ⟨a _ (by simp),fun u p => a _ (List.mem_cons.mpr (.inr p))⟩

theorem Unbroken.start (a : Unbroken c s l) : c ∈ s.here := by
  cases l
  · exact a
  · exact a.1

theorem Unbroken.last (a : Unbroken c s l) : c ∈ (sceneAfter s l).here := by
  induction l generalizing s with
  | nil => exact a
  | cons e l ih => exact ih a.2

theorem supported_before (n : ¬touches k e) (u : touches k g)
    (b : g ∈ (act s e).parents) : g ∈ s.parents := by
  rw [act] at b
  split at b
  · split at b
    · exact (mem_filter.mp b).1
    · exact (mem_insert.mp b).resolve_left (fun t => n (t ▸ u))
  · exact b

theorem idle_back (a : Idle k l) (u : touches k g)
    (b : g ∈ (sceneAfter s l).parents) : g ∈ s.parents := by
  induction l generalizing s with
  | nil => exact b
  | cons e l ih => exact supported_before a.cons.1 u (ih a.cons.2 b)

theorem remains_active (a : Idle k l) (b : Supported (sceneAfter s l) k) :
    Supported s k := by
  obtain ⟨g,m,n⟩ := b
  exact ⟨_,idle_back a n m,n⟩

theorem lost_split (a : Idle k (e::l)) :
    Lost s (sceneAfter s (e::l)) k c f ↔
      Lost s (act s e) k c f ∨ Lost (act s e) (sceneAfter (act s e) l) k c f := by
  constructor
  · rintro ⟨g,m,n,u,v⟩
    by_cases z : g ∈ (act s e).parents
    · exact .inr ⟨_,z,n,u,v⟩
    · exact .inl ⟨_,m,z,u,v⟩
  · rintro (⟨g,m,n,u,v⟩|⟨g,m,n,u,v⟩)
    · exact ⟨_,m,fun y => n (idle_back a.cons.2 u y),u,v⟩
    · exact ⟨_,supported_before a.cons.1 u m,n,u,v⟩

theorem report_as_loss (b : Sound t) (u : Supported t k) (n : c ∈ t.here)
    {active : H → Bool} (idle : active k = false) :
    ((c,f) ∈ sends s t active k ∧ gets s t c) ↔ Lost s t k c f := by
  rw [sends_iff]
  refine ⟨fun a => a.1.2.2.2,?_⟩
  intro v
  have m : k ∈ t.here := by
    obtain ⟨g,p,h⟩ := u
    exact participant (b.1 _ p).1 h
  refine ⟨⟨m,idle,u,v⟩,gets_iff.mpr ?_⟩
  obtain ⟨g,p,d,_,y⟩ := v
  exact ⟨n,_,p,d,congrArg Prod.fst y⟩

theorem occurred_as_loss (b : Sound s) (a : Idle k l)
    (u : Supported (sceneAfter s l) k) (n : Unbroken c s l) :
    Occurred k c f s l ↔ Lost s (sceneAfter s l) k c f := by
  induction l generalizing s with
  | nil =>
    exact ⟨False.elim,fun ⟨_,m,d,_⟩ => d m⟩
  | cons e l ih =>
    have t := live_act b e
    have v : participated e k = false := decide_eq_false a.cons.1
    rw [Occurred,lost_split a,ih t a.cons.2 u n.2,AtStep,
      report_as_loss t (remains_active a.cons.2 u) n.2.start v]

theorem during (b : Sound s) (a : Idle k l) (u : Supported (sceneAfter s l) k)
    (n : Unbroken c s l) :
    Matched s (sceneAfter s l) k c f ↔ Occurred k c f s l := by
  rw [occurred_as_loss b a u n]
  exact report_as_loss (live_path b _) u n.last rfl

end Composite.Ties.Return.Interval
