import TwoEarlierAnswers

/-! A record which serves either announced goal must preserve a
specific difference, regardless of how decisions are computed. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s P R : State G}
    {g : Bool → G} {B : Type v} {f : (Bool × Bool) → B}

def parity (h : History) := h.1 != h.2

inductive Telling where
  | alike | onlyFirst | onlySecond
  deriving DecidableEq

def telling (h : History) : Telling :=
  if parity h then (if h.1 then .onlyFirst else .onlySecond) else .alike

def tells {D : Type*} (f : History → B) (label : History → D) :=
  ∀ h k, f h = f k → label h = label k

theorem forOne (d : Two s g) {protect : Bool → State G} (sub : ∀ i, protect i ⊆ s)
    (last : R ⊆ s) (ok : informed s g protect R f)
    (h k : History) (same : f h = f k) (i : Bool) :
    bit h i = bit k i ∨
    ∃ w ∈ options g, ∃ r ∈ actsWith s w, r ∉ protect i ∧
      (((g i ∈ delivered s g h ↔ w ∈ delivered s g h) ∧
        (g i ∈ delivered s g k ↔ w ∈ delivered s g k)) ∨
       ((g i ∈ delivered s g h ↔ w ∉ delivered s g h) ∧
        (g i ∈ delivered s g k ↔ w ∉ delivered s g k) ∧ r ∉ R)) := by
  have l : classOf s g f (f k) (delivered s g h) := ⟨h,same,rfl⟩
  have r : classOf s g f (f k) (delivered s g k) := ⟨k,rfl,rfl⟩
  rcases (byClass d sub last).mp ok (f k) i with yes|no|⟨w,hw,x,m,c,same|⟨opp,abs⟩⟩
  · exact .inl (((atHand d h i).mp (yes _ l)).trans ((atHand d k i).mp (yes _ r)).symm)
  · left
    have a := mt (atHand d h i).mpr (no _ l)
    have b := mt (atHand d k i).mpr (no _ r)
    simp only [Bool.not_eq_true] at a b
    exact a.trans b.symm
  · exact .inr ⟨w,hw,x,m,c,.inl ⟨same _ l,same _ r⟩⟩
  exact .inr ⟨w,hw,x,m,c,.inr ⟨opp _ l,opp _ r,abs⟩⟩

def alternativesFor (lossAllowed : Prop) (h k : History) (i : Bool) :=
  bit h i = bit k i ∨
  (bit h i = bit h (!i) ∧ bit k i = bit k (!i)) ∨
  (bit h i ≠ bit h (!i) ∧ bit k i ≠ bit k (!i) ∧ lossAllowed)

theorem forOwn (d : Two s g) (last : R ⊆ s) (ok : informed s g (own s g) R f)
    (h k : History) (same : f h = f k) (i : Bool) :
    alternativesFor (R ≠ s) h k i := by
  rcases forOne d (ownSub s g) last ok h k same i with eq|⟨w,hw,r,hr,risk,c⟩
  · exact .inl eq
  have e := otherBit i hw hr risk
  subst w
  have matching (u v : Bool) : (u = true ↔ v = true) ↔ u = v := by
    cases u <;> cases v <;> decide
  have contrary (u v : Bool) : (u = true ↔ ¬v = true) ↔ u ≠ v := by
    cases u <;> cases v <;> decide
  simp only [atHand d,matching,contrary] at c
  rcases c with c|⟨l,h,miss⟩
  · exact .inr (.inl c)
  exact .inr (.inr ⟨l,h,fun a => miss (a.symm ▸ (mem_filter.mp hr).1)⟩)

theorem needParity (d : Two s g) (last : R ⊆ s) (ok : informed s g (own s g) R f) :
    tells f parity := by
  have split : ∀ h k : History, (∀ i, alternativesFor True h k i) →
      parity h = parity k := by
    unfold alternativesFor
    decide
  intro h k same
  apply split
  intro i
  rcases forOwn d last ok h k same i with e|e|⟨l,r,_⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr ⟨l,r,trivial⟩)

theorem needTelling (d : Two s g) (ok : informed s g (own s g) s f) : tells f telling := by
  have split : ∀ h k : History, (∀ i, alternativesFor False h k i) →
      telling h = telling k := by
    unfold alternativesFor
    decide
  intro h k same
  apply split
  intro i
  have x := forOwn d (Subset.refl _) ok h k same i
  simpa only [ne_eq,not_true_eq_false] using x

theorem needAll (d : Two s g) (last : R ⊆ s) (ok : informed s g (fun _ => s) R f) :
    Function.Injective f := by
  intro h k eq
  have same (i : Bool) : bit h i = bit k i := by
    rcases forOne d (fun _ => Subset.refl _) last ok h k eq i with e|⟨w,_,r,hr,no,_⟩
    · exact e
    exact (no (mem_filter.mp hr).1).elim
  exact Prod.ext (same false) (same true)

end JointDecision.Attempts.Futures.Handoff.Several
