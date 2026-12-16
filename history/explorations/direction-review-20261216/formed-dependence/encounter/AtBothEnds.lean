import FromOneSide

/-! Can the missing participant be omitted from the messages?
Each surviving end sees the change of its own incident births.
Parent and child make independent contributions. The packet carries
no name of the lost endpoint or tag for the original birth. -/
namespace Composite.Ties.Return
open Finset
variable {H : Type*} [Group H] [DecidableEq H]

abbrev Packet (H : Type*) := H × Call H

def address (k : H) (g : Call H) : Packet H :=
  (child g,place (decide (g.2 = k)) (child g) k)

def send (k : H) (before after : Scene H) (active : Bool) : Finset (Packet H) :=
  if k ∈ after.here ∧ active = false ∧ ∃ g ∈ after.parents, touches k g then
    ((before.parents \ after.parents).filter (touches k)).image (address k)
  else ∅

def receives (c : H) (before after : Scene H) :=
  c ∈ after.here ∧ ∃ f ∈ before.parents \ after.parents, child f = c

instance (c : H) (b a : Scene H) : Decidable (receives c b a) := by
  unfold receives
  infer_instance

def gets (s t : Scene H) (c : H) := receives c (view s {c}) (view t {c})
instance (s t : Scene H) (c : H) : Decidable (gets s t c) := by unfold gets;infer_instance

def sends (s t : Scene H) (active : H → Bool) (k : H) :=
  send k (view s {k}) (view t {k}) (active k)

def participated (e : Call H) (k : H) := decide (touches k e)

/-- The union describes all successful deliveries. A sender only
uses addresses already present on one of its own lost births. -/
def deliveries (s t : Scene H) (active : H → Bool) : Marks H :=
  s.here.biUnion fun k =>
    ((sends s t active k).filter (fun packet => gets s t packet.1)).image Prod.snd

variable {s t : Scene H} {k c : H} {f e : Call H}

theorem gets_iff : gets s t c ↔
    c ∈ t.here ∧ ∃ g ∈ s.parents, g ∉ t.parents ∧ child g = c := by
  simp only [gets,receives,view,mem_inter,mem_singleton,mem_sdiff,mem_filter]
  grind

theorem sends_iff (active : H → Bool) :
    (c,f) ∈ sends s t active k ↔
    k ∈ t.here ∧ active k = false ∧ (∃ g ∈ t.parents, touches k g) ∧
      ∃ g ∈ s.parents, g ∉ t.parents ∧ touches k g ∧ address k g = (c,f) := by
  have m : (∃ g ∈ (view t {k}).parents, touches k g) ↔ ∃ g ∈ t.parents, touches k g := by
    simp only [view,touches,mem_filter,mem_singleton]
    grind
  have n (g : Call H) (h : touches k g) (r : Scene H) :
      g ∈ (view r {k}).parents ↔ g ∈ r.parents := by
    simp only [view,mem_filter,mem_singleton]
    exact and_iff_left (h.imp_right Or.inl)
  simp only [sends,send,m,show k ∈ (view t {k}).here ↔ k ∈ t.here by simp [view]]
  split
  · simp only [mem_image,mem_filter,mem_sdiff]
    grind
  · simp only [notMem_empty]; grind

theorem delivery_iff (active : H → Bool) :
    f ∈ deliveries s t active ↔
      ∃ k ∈ s.here, ∃ c, (c,f) ∈ sends s t active k ∧ gets s t c := by
  simp only [deliveries,mem_biUnion,mem_image,mem_filter]
  constructor
  · rintro ⟨k,a,⟨c,g⟩,⟨b,d⟩,rfl⟩; exact ⟨_,a,_,b,d⟩
  · rintro ⟨k,a,c,b,d⟩; exact ⟨_,a,(c,f),⟨b,d⟩,rfl⟩

theorem losing_a_birth {g : Call H} (a : g ∈ s.parents) (b : g ∉ (act s e).parents) :
    enabled s.here e.1 e.2 ∧ child e ∈ s.here ∧
      (touches (child e) g ∨ child g = child e) := by
  rw [act] at b
  split at b
  next m =>
    split at b
    next n =>
      refine ⟨m,n,?_⟩
      by_contra! k
      exact b (mem_filter.mpr ⟨a,k⟩)
    · exact (b (mem_insert_of_mem a)).elim
  · exact (b a).elim

end Composite.Ties.Return
