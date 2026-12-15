import WhatTheRecordForces

/-! Two, three or four distinguishable values. These are exact
characterizations of which records work, including redundant ones. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

theorem usingMore {D : Type*} {label : History → D} {protect : Bool → State G}
    (enough : informed s g protect R label) (refines : tells f label) :
    informed s g protect R f := by
  obtain ⟨use,works⟩ := enough
  classical
  let first (b : B) := if h : ∃ t, f t = b then h.choose else (false,false)
  have known (t : History) : label (first (f t)) = label t := by
    have e : ∃ k, f k = f t := ⟨t,rfl⟩
    rw [show first (f t) = e.choose from dif_pos e]
    exact refines _ _ e.choose_spec
  exact ⟨fun b => use (label (first b)),fun h i => by dsimp only; rw [known]; exact works h i⟩

theorem parityIff (d : Two s g) : informed s g (own s g) ∅ f ↔ tells f parity := by
  refine ⟨needParity d (empty_subset _),fun more => usingMore ?_ more⟩
  apply (byClass d (ownSub s g) (empty_subset _)).mpr
  intro b i
  obtain ⟨r,hr,no⟩ := d.spare i
  refine .inr (.inr ⟨_,member g (!i),r,hr,no,?_⟩)
  cases b
  · left
    rintro _ ⟨h,m,rfl⟩
    rw [atHand d,atHand d]
    exact (by decide : ∀ h : History, parity h = false → ∀ j,
      (bit h j = true ↔ bit h (!j) = true)) h m i
  right
  refine ⟨?_,notMem_empty _⟩
  rintro _ ⟨h,m,rfl⟩
  rw [atHand d,atHand d]
  exact (by decide : ∀ h : History, parity h = true → ∀ j,
    (bit h j = true ↔ ¬bit h (!j) = true)) h m i

theorem tellingIff (d : Two s g) : informed s g (own s g) s f ↔ tells f telling := by
  refine ⟨needTelling d,fun more => usingMore ?_ more⟩
  apply (byClass d (ownSub s g) (Subset.refl _)).mpr
  intro b i
  by_cases same : b = .alike
  · subst b
    obtain ⟨r,hr,no⟩ := d.spare i
    refine .inr (.inr ⟨_,member g (!i),r,hr,no,.inl ?_⟩)
    rintro _ ⟨h,m,rfl⟩
    rw [atHand d,atHand d]
    exact (by decide : ∀ h : History, telling h = .alike → ∀ j,
      (bit h j = true ↔ bit h (!j) = true)) h m i
  have single (h k : History) (a : telling h = b) (e : telling k = b) : h = k :=
    (by decide : ∀ h k : History, telling h ≠ .alike → telling h = telling k → h = k)
      h k (a.symm ▸ same) (a.trans e.symm)
  by_cases yes : ∃ h, telling h = b ∧ bit h i = true
  · obtain ⟨h,a,t⟩ := yes
    left
    rintro _ ⟨k,e,rfl⟩
    rw [atHand d,single k h e a];exact t
  refine .inr (.inl ?_)
  rintro _ ⟨k,e,rfl⟩ t
  exact yes ⟨k,e,(atHand d k i).mp t⟩

theorem everyIff (d : Two s g) (last : R ⊆ s) :
    informed s g (fun _ => s) R f ↔ Function.Injective f := by
  refine ⟨needAll d last,fun inj => ?_⟩
  apply (byClass d (fun _ => Subset.refl s) last).mpr
  intro b i
  by_cases yes : ∃ h, f h = b ∧ bit h i = true
  · obtain ⟨h,a,t⟩ := yes
    left
    rintro _ ⟨k,e,rfl⟩
    rw [atHand d,inj (e.trans a.symm)];exact t
  refine .inr (.inl ?_)
  rintro _ ⟨k,e,rfl⟩ t
  exact yes ⟨k,e,(atHand d k i).mp t⟩

end JointDecision.Attempts.Futures.Handoff.Several
