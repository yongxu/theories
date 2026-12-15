import LocalNotes

/-! When the two participants hold records, which comparison remains correct across an intervening contact? The hypotheses concern the possible products and ends, not the truth of the later readings. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {b : Notes H} {f : Call H} {c d : Finset (Call H)}

def report (s : Scene H) (b : Notes H) (f : Call H) :=
  ∃ i ∈ pair f, i ∈ s.here ∧ (i,child f) ∈ b

instance (s : Scene H) (b : Notes H) (f : Call H) : Decidable (report s b f) := by
  unfold report;infer_instance

theorem onMeeting (h : Ready s f) : report s b f ↔ readPair b f := by
  simp [report,pair,readPair,h.2.1,h.2.2.1]

def correct (s : Scene H) (b : Notes H) (c : Finset (Call H)) :=
  ∀ f ∈ c, report s b f ↔ child f ∈ s.here

def single (c : Finset (Call H)) :=
  ∀ f ∈ c, ∀ g ∈ c, child f = child g → f = g

instance (s : Scene H) (b : Notes H) (c : Finset (Call H)) : Decidable (correct s b c) := by
  unfold correct;infer_instance

instance (c : Finset (Call H)) : Decidable (single c) := by unfold single;infer_instance

omit [DecidableEq H] in
theorem fewerSources (u : single c) (sub : d ⊆ c) : single d :=
  fun f p g q => u f (sub p) g (sub q)

theorem afterChange (sound : Sound s) (valid : ∀ u ∈ b, u.1 ∈ s.here) (h : Ready s e)
    (ok : report s b f ↔ child f ∈ s.here)
    (same : child f = child e → f = e ∧ child e ∈ s.here)
    (safe : child e ∈ s.here → ¬touches (child e) f) :
    report (act s e) (revise b s e (act s e)) f ↔ child f ∈ (act s e).here := by
  constructor
  · rintro ⟨i,ip,_,m⟩
    rcases mem_union.mp m with recent|kept
    · exact learnNow sound recent
    obtain ⟨note,_,read⟩ := mem_filter.mp kept
    have ne : child f ≠ child e := by
      intro q
      obtain ⟨rfl,_⟩ := same q
      apply (read.resolve_right (by exact not_not.mpr q))
      simp only [pair,mem_insert,mem_singleton] at ip
      unfold touches;grind
    have prior : i ∈ s.here := valid _ note
    rw [matter,step,if_pos h.2]
    exact (other _ ne).mpr (ok.mp ⟨i,ip,prior,note⟩)
  intro m
  rw [matter,step,if_pos h.2] at m
  have ne : child f ≠ child e := by
    intro q
    obtain ⟨rfl,p⟩ := same q
    exact (target _ _).mp m p
  obtain ⟨i,ip,v,note⟩ := ok.mpr ((other _ ne).mp m)
  have still : i ∈ (act s e).here := by
    rw [matter,step,if_pos h.2]
    apply (other _ _).mpr v
    intro eq
    subst i
    apply safe v
    simp only [pair,mem_insert,mem_singleton] at ip
    unfold touches child;grind
  exact ⟨i,ip,still,mem_union_right _ (mem_filter.mpr ⟨note,still,.inr ne⟩)⟩

end Composite.Ties.Returns
