import ManyLosses

/-!
A comparison of *sets* of locally supported reasons. No observer has to
see the full situation or choose one reason alone. A reason counts only
if everyone supports that SAME reason. This is not a byte count.
-/
set_option autoImplicit false
namespace JointDecision

universe u v w z
variable {H : Type u} {I : Type v} {M : Type w} {K : Type z}

def coordinated (see : I → H → M) (issue : H → Prop) (K : Type z) :=
  ∃ vote : I → M → K → Prop, ∀ h, (∃ k, ∀ i, vote i (see i h) k) ↔ issue h

theorem oneReason (see : I → H → M) (issue : H → Prop) :
    coordinated see issue Unit ↔ implementsAll see issue := by
  constructor
  · rintro ⟨vote, ok⟩
    exact ⟨fun i m => vote i m (), fun h _ =>
      ⟨fun v => (ok h).mp ⟨(),v⟩, fun y => ((ok h).mpr y).elim fun _ v => v⟩⟩
  · rintro ⟨vote, ok⟩
    exact ⟨fun i m _ => vote i m, fun h =>
      ⟨fun ⟨_,v⟩ => (ok h ()).mp v, fun y => ⟨(), (ok h ()).mpr y⟩⟩⟩

/-- Group positive histories. In every negative history, each group
needs at least one observer who can exclude the *entire* group.
The grouping can be a mathematical witness unavailable to any one agent. -/
theorem reasonsIff (see : I → H → M) (issue : H → Prop) (K : Type z) :
    coordinated see issue K ↔
    ∃ name : {h // issue h} → K, ∀ h, ¬ issue h → ∀ k, ∃ i,
      ∀ p, name p = k → see i p.val ≠ see i h := by
  constructor
  · rintro ⟨vote, ok⟩
    have give (p : {h // issue h}) := (ok p.val).mpr p.property
    refine ⟨fun p => (give p).choose, ?_⟩
    intro h no k
    exact Classical.byContradiction fun none => no ((ok h).mp ⟨k, fun i =>
      Classical.byContradiction fun quiet => none ⟨i, fun p eq same => quiet
        (eq ▸ same ▸ (give p).choose_spec i)⟩⟩)
  · rintro ⟨name, separate⟩
    refine ⟨fun i m k => ∃ p, name p = k ∧ see i p.val = m, fun h => ⟨?_, ?_⟩⟩
    · rintro ⟨k, all⟩
      apply Classical.byContradiction
      intro no
      obtain ⟨i, excludes⟩ := separate h no k
      obtain ⟨p, eq, same⟩ := all i
      exact excludes p eq same
    · exact fun yes => ⟨name ⟨h,yes⟩, fun _ => ⟨⟨h,yes⟩,rfl,rfl⟩⟩

end JointDecision
