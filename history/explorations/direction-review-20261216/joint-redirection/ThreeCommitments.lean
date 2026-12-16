import AChoiceAmongUses

/-! The three commitments are the short time limit and the two
conflicting kinds of future use. No rule favoring speed is imposed.
Every combination is produced by requests for actual feasible uses. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open JointDecision JointDecision.Attempts.Futures

abbrev Term := Option Bool
abbrev Terms := Term → Prop

def asks (v : Requests) (fast : Bool) : Terms
  | none => fast = true
  | some i => blocked v i

theorem exactlyWhen (v : Requests) (fast : Bool) :
    admits v fast ↔ ∃ i, ¬asks v fast i := by
  cases fast
  · exact iff_of_true (flexible v) ⟨none,Bool.false_ne_true⟩
  rw [quickIff]
  constructor
  · rintro ⟨s,h⟩;exact ⟨some s,h⟩
  rintro ⟨_|s,no⟩
  · exact (no rfl).elim
  exact ⟨s,no⟩

def instances (r : Terms) : Requests := fun g => ∃ s, r (some s) ∧ g = exampleUse s

theorem occurs (r : Terms) (i : Bool) : blocked (instances r) i ↔ r (some i) := by
  constructor
  · rintro ⟨g,⟨s,h,rfl⟩,bad⟩
    have e : i = s := by
      by_contra ne
      exact (allUses i (original s)).mp ((difference i s).mpr (Ne.symm ne)) bad
    exact e.symm ▸ h
  intro h
  exact ⟨_,⟨i,h,rfl⟩,dangerous i⟩

open Classical in
noncomputable def deadline (r : Terms) := decide (r none)

theorem everySet (r : Terms) : asks (instances r) (deadline r) = r := by
  funext i
  apply propext
  cases i with
  | none => simp [asks,deadline]
  | some i => exact occurs r i

def termsPossible (r : Terms) := admits (instances r) (deadline r)

theorem proper (r : Terms) : termsPossible r ↔ ∃ i, ¬r i := by
  rw [termsPossible,exactlyWhen,everySet]

def termAt : Fin 3 → Term
  | 0 => none
  | 1 => some true
  | 2 => some false

theorem coversAll (t : Term) : ∃ i, termAt i = t := by
  cases t with
  | none => exact ⟨0,rfl⟩
  | some t => cases t
              · exact ⟨2,rfl⟩
              exact ⟨1,rfl⟩

def number (r : Terms) : Fin 3 → Prop := fun i => r (termAt i)
def asTerms (v : Fin 3 → Prop) : Terms
  | none => v 0
  | some true => v 1
  | some false => v 2

theorem properNumber (r : Terms) : termsPossible r ↔ ∃ i, ¬number r i := by
  rw [proper]
  constructor
  · rintro ⟨t,no⟩
    obtain ⟨i,rfl⟩ := coversAll t
    exact ⟨i,no⟩
  rintro ⟨i,no⟩;exact ⟨termAt i,no⟩

theorem numbered (v : Fin 3 → Prop) : number (asTerms v) = v := by
  funext i;fin_cases i <;> rfl

/-- Exactly the feasible sets of commitments. We are comparing
the possibilities of committing before delivery, not identifying a
contact in the group with an action in a poset. -/
def feasibleSets : {r : Terms // termsPossible r} ≃ JointLoss.State 1 where
  toFun r := ⟨number r.val,(properNumber _).mp r.property⟩
  invFun v := ⟨asTerms v.val,(properNumber _).mpr (by rw [numbered];exact v.property)⟩
  left_inv := by
    intro r
    apply Subtype.ext
    change asTerms (number r.val) = r.val
    funext i
    cases i with
    | none => rfl
    | some i => cases i <;> rfl
  right_inv := fun s => Subtype.ext (numbered s.val)

abbrev situation := JointLoss.sys 1
abbrev earlyChoice := JointLoss.first 1
noncomputable abbrev source := others 1
def opposition (v : Requests) (i : Fin 2) := blocked v (i == 0)

/-- Taking the short-deadline commitment destroys joint access to
the uses iff the earlier causal model loses that joint extension. -/
theorem lossOfTime (v : Requests) :
    ¬admits v true ↔ loss situation source situation.root earlyChoice (opposition v) := by
  rw [(anySize 1).lossIff,quickIff,not_exists]
  constructor
  · intro all i;exact Classical.byContradiction (all (i == 0))
  intro all i no
  cases i
  · exact no (all 1)
  exact no (all 0)

theorem jointMeaning (v : Requests) :
    admits v = jointTest situation source situation.root earlyChoice (opposition v) := by
  funext early
  apply propext
  cases early
  · exact iff_of_true (flexible v) ((anySize 1).available _)
  have e := lossOfTime v
  unfold loss at e
  rw [and_iff_right ((anySize 1).available _)] at e
  exact not_iff_not.mp e

end InTime.Arrivals.Remainder
