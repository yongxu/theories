import JointDecision

/-!
Extremes of a monotone gate. A rule requiring all signatures can use
the union of views. One accepting any signature needs a single view
covering the whole issue. Individual assertions of a global conclusion
are more demanding still.
-/
set_option autoImplicit false
namespace JointDecision

universe u v
variable {I : Type u} {E : Type v} {V : I → E → Prop}
  {g : Unit → Team I → Prop} {eligible : I → Prop}

theorem allSign (mono : ∀ t, Increasing (g t))
    (acts : ∀ C, g () C ↔ ∀ i, eligible i → C i) :
    (∃ vote, Exact (read V) (fun _ => g) full vote) ↔
      ∀ e, ∃ i, eligible i ∧ V i e := by
  rw [coverIff mono]
  constructor
  · rintro ⟨C, pass, no⟩ e
    apply Classical.byContradiction
    intro none
    exact no e () ((acts _).mpr (fun i yes =>
      ⟨(acts _).mp (pass ()) i yes, fun see => none ⟨i, yes, see⟩⟩))
  · intro all
    refine ⟨eligible, fun _ => (acts _).mpr (fun _ => id), ?_⟩
    intro e t ok
    obtain ⟨i, yes, see⟩ := all e
    exact ((acts _).mp ok i yes).2 see

theorem oneSign (mono : ∀ t, Increasing (g t))
    (acts : ∀ C, g () C ↔ ∃ i, eligible i ∧ C i) :
    (∃ vote, Exact (read V) (fun _ => g) full vote) ↔
      ∃ i, eligible i ∧ ∀ e, V i e := by
  rw [coverIff mono]
  constructor
  · rintro ⟨C, pass, no⟩
    obtain ⟨i, yes, member⟩ := (acts _).mp (pass ())
    exact ⟨i, yes, fun e => Classical.byContradiction fun miss =>
      no e () ((acts _).mpr ⟨i, yes, member, miss⟩)⟩
  · rintro ⟨i, yes, all⟩
    refine ⟨(· = i), fun _ => (acts _).mpr ⟨i, yes, rfl⟩, ?_⟩
    intro e _ ok
    obtain ⟨_, _, rfl, miss⟩ := (acts _).mp ok
    exact miss (all e)

/-- All-sign solutions are forced on every observation that actually
occurs with all demands; if one source is private they also have a
forced negative response when just that demand disappears. -/
theorem pivotal {vote : I → (E → Prop) → Prop}
    (acts : ∀ C, g () C ↔ ∀ i, eligible i → C i)
    (ok : Exact (read V) (fun _ => g) full vote)
    (e : E) (i : I) (privateTo : ∀ j, eligible j → V j e → j = i) :
    eligible i ∧ V i e ∧ vote i (read V i (fun _ => True)) ∧
      ¬ vote i (read V i (fun d => d ≠ e)) := by
  have active := (acts _).mp ((ok (fun _ => True) ()).mpr (fun _ => trivial))
  have someNo : ∃ j, eligible j ∧ ¬ vote j (read V j (fun d => d ≠ e)) := by
    apply Classical.byContradiction
    intro none
    exact (ok (fun d => d ≠ e) ()).mp ((acts _).mpr
      (fun j yes => Classical.byContradiction (fun no => none ⟨j, yes, no⟩))) e rfl
  obtain ⟨j, yes, no⟩ := someNo
  have sees : V j e := Classical.byContradiction fun miss =>
    no ((blind j miss) ▸ (show vote j (read V j (fun _ => True)) from active j yes))
  cases privateTo j yes sees
  exact ⟨yes, sees, active _ yes, no⟩

end JointDecision
