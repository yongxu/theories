import UsingTheRecord
import EvenIfTheReplyIsLate

/-! A record can guide the next contact only while its bearer can use it. It is erased at the bearer’s departure. The prospective calls below are for the proof, never supplied as inputs to the participants. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {b : Notes H} {f : Call H} {c d : Finset (Call H)}

def held (s : Scene H) (b : Notes H) := ∀ u ∈ b, u.1 ∈ s.here
instance (s : Scene H) (b : Notes H) : Decidable (held s b) := by unfold held;infer_instance

theorem heldAfter (b : Notes H) (s : Scene H) (e : Call H) (t : Scene H) :
    held t (revise b s e t) := by
  intro u h
  rcases mem_union.mp h with now|old
  · obtain ⟨p,m,v⟩ := mem_biUnion.mp now
    have present := (mem_filter.mp m).2.1
    rcases mem_insert.mp v with rfl|k
    · exact present
    rw [mem_singleton.mp k]
    exact present
  exact (mem_filter.mp old).2.1

structure supported (s : Scene H) (b : Notes H) (c : Finset (Call H)) : Prop where
  valid : held s b
  readings : correct s b c
  same : single c

theorem supported.now (v : supported s b c) (fire : Ready s e) (live : e ∈ c) :
    readPair b e ↔ child e ∈ s.here := (onMeeting fire).symm.trans (v.readings e live)

theorem supported.update (v : supported s b c) (sound : Sound s) (h : Ready s e) (go : e ∈ c)
    (sub : d ⊆ c) (used : e ∈ d → child e ∈ s.here)
    (safe : child e ∈ s.here → ∀ g ∈ d, ¬ touches (child e) g) :
    supported (act s e) (revise b s e (act s e)) d := by
  refine ⟨heldAfter b s e _,?_,fewerSources v.same sub⟩
  intro g can
  refine afterChange sound v.valid h (v.readings g (sub can)) ?_ (fun p => safe p _ can)
  intro eq
  have same := v.same g (sub can) e go eq
  exact ⟨same,used (same ▸ can)⟩

theorem supported.settled (a : Settling s) (v : supported s b (options s))
    (sound : Sound s) (h : Ready s e) :
    supported (act s e) (revise b s e (act s e)) (options (act s e)) := by
  have sub : options (act s e) ⊆ options s := by
    rw [a.available h]
    split
    · exact Subset.refl _
    · exact erase_subset _ _
  refine v.update sound h (ready_iff.mp h) sub ?_
    (fun _ g k => a.2.1 e h.1 g (ready_iff.mpr (sub k)).1)
  rw [a.available h]
  split
  next p => exact fun _ => p
  exact fun k => (notMem_erase _ _ k).elim

/-- Count the pending reply itself along with the calls that could
be enabled if it acted now. Earlier moves can only shrink this set. -/
def waitingFor (s : Scene H) (e : Call H) := insert e (options (born s e))

theorem earlierIncluded {t : Later H} (a : Pending s e t) (h : Ready s f) :
    f ∈ waitingFor s e := by
  by_cases same : f = e
  · exact mem_insert.mpr (.inl same)
  exact mem_insert_of_mem (ready_iff.mp (a.after h same).1)

end Composite.Ties.Returns
