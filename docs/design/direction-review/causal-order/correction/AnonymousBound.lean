import AnonymousMessages

/-!
# AnonymousBound: Finite-Message Compilation of Anonymous-Feed Grantors

- `SmallAnonymous I free b n` refines `Anonymous I free b` by bounding the message
  carrier `M` by an exhaustive list of length at most `n`.
- `SmallAnonymous.toAnonymous` forgets the carrier size bound.
- `finite_signals` compiles any anonymous-feed pattern `pat` covered by a finite
  input-closed event list `ys` into a uniform anonymous set-message machine with
  at most `ys.length + 1` messages via `finite_table`, preserving distinguishability
  of table signals.
- `small_anonymous` packages `finite_signals` as a `SmallAnonymous` witness.
- Scope limit: this bounds only the number of distinct signal values; it does not
  provide or claim a learning mechanism for acquiring the table or update rule.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Anonymous-feed realizability with a finite message carrier of size at most `n`. -/
def SmallAnonymous (I : Feed H) (free b : E → Prop) (n : Nat) : Prop :=
  ∃ (M : Type u) (update : (M → Prop) → M) (grant : M → Prop) (v : E → M),
    Signals I update v ∧ (∀ e, b e ↔ free e ∨ grant (v e)) ∧
      ∃ xs : List M, xs.length ≤ n ∧ ∀ a, a ∈ xs

/-- Any finite-message anonymous grantor is in particular an anonymous grantor. -/
theorem SmallAnonymous.toAnonymous {I : Feed H} {free b : E → Prop} {n : Nat}
    (h : SmallAnonymous I free b n) : Anonymous I free b :=
  let ⟨M, update, grant, v, hsig, hb, _⟩ := h
  ⟨M, update, grant, v, hsig, hb⟩

/-- Compile any anonymous-feed pattern `pat` covered by a finite input-closed event
list `ys` into a finite-message signal machine that distinguishes all table views. -/
theorem finite_signals (I : Feed H) (ys : List E)
    (down : ∀ e, e ∈ ys → ∀ d, I.input d e → d ∈ ys)
    (pat : Report.{u} → Prop) (cover : ∀ t, pat t → ∃ d, d ∈ ys ∧ I.view d = t) :
    ∃ (M : Type u) (update : (M → Prop) → M) (grant : M → Prop) (v : E → M),
      Signals I update v ∧
      (∀ d e, d ∈ ys → v d = v e → I.view d = I.view e) ∧
      (∀ d, grant (v d) ↔ pat (I.view d)) ∧
      ∃ xs : List M, xs.length ≤ ys.length + 1 ∧ ∀ a, a ∈ xs := by
  rcases finite_table I.view ys pat cover with
    ⟨M, enc, other, grant, detect, miss, offer, size⟩
  let InTable : Report.{u} → Prop := fun t => ∃ d, d ∈ ys ∧ I.view d = t
  let decode : (M → Prop) → Report.{u} → Prop := fun A t => InTable t ∧ A (enc t)
  let update : (M → Prop) → M := fun A =>
    @dite M (A other) (Classical.propDecidable _)
      (fun _ => other)
      (fun _ => enc (collect (decode A)))
  let v : E → M := fun e => enc (I.view e)
  have hsig : Signals I update v := by
    intro e
    by_cases hother : inbox I v e other
    · have hnot : ¬ InTable (I.view e) := by
        rintro ⟨f, hfys, hfe⟩
        rcases hother with ⟨d, hde, hvd⟩
        rcases Feed.match_inputs hfe.symm hde with ⟨c, hcf, hcd⟩
        exact (miss (I.view d)).mp hvd ⟨c, down f hfys c hcf, hcd⟩
      have hupd : update (inbox I v e) = other := dif_pos hother
      rw [hupd]
      exact (miss (I.view e)).mpr hnot
    · have hdec : decode (inbox I v e) = inbox I I.view e := by
        funext t
        apply propext
        constructor
        · rintro ⟨htIn, d, hde, hvd⟩
          have hEq : t = I.view d := detect t (I.view d) htIn hvd.symm
          exact ⟨d, hde, hEq.symm⟩
        · rintro ⟨d, hde, rfl⟩
          have hdNotOther : enc (I.view d) ≠ other := fun hEq => hother ⟨d, hde, hEq⟩
          have hdIn : InTable (I.view d) :=
            Classical.byContradiction fun hnIn => hdNotOther ((miss (I.view d)).mpr hnIn)
          exact ⟨hdIn, d, hde, rfl⟩
      have hupd : update (inbox I v e) = enc (collect (decode (inbox I v e))) := dif_neg hother
      rw [hupd]
      exact congrArg enc ((I.view_signals e).trans (congrArg collect hdec.symm))
  exact ⟨M, update, grant, v, hsig,
    fun d e hd h => detect (I.view d) (I.view e) ⟨d, hd, rfl⟩ h,
    fun d => offer (I.view d), size⟩

/-- Compile any anonymous-feed pattern `pat` covered by a finite input-closed event
list `ys` into an anonymous set-message machine using at most `ys.length + 1` messages. -/
theorem small_anonymous (I : Feed H) (free : E → Prop) (pat : Report.{u} → Prop)
    (ys : List E) (down : ∀ e, e ∈ ys → ∀ d, I.input d e → d ∈ ys)
    (cover : ∀ t, pat t → ∃ d, d ∈ ys ∧ I.view d = t) :
    SmallAnonymous I free (fun e => free e ∨ pat (I.view e)) (ys.length + 1) := by
  rcases finite_signals I ys down pat cover with ⟨M, update, grant, v, hsig, _, hgrant, size⟩
  refine ⟨M, update, grant, v, hsig, ?_, size⟩
  intro e
  exact ⟨fun h => h.elim Or.inl (fun hp => Or.inr ((hgrant e).mpr hp)),
         fun h => h.elim Or.inl (fun hg => Or.inr ((hgrant e).mp hg))⟩

end

end Intrinsic.Repair
