import WhichPromise

/-! Which action can be selected before making any attempt?
If the commitments are known to fit, produce a real plan. Without
that assurance the selector must also recognize a genuine conflict.
The lower bounds concern one summary used to select a whole plan. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open JointDecision Missing

def answers (r : Terms) (p : Decision) := meets (instances r) (deadline r) p
def promised (r : Terms) (p : Decision) := termsPossible r → answers r p

def checked (r : Terms) : Option Decision → Prop
  | none => ¬termsPossible r
  | some p => answers r p

def validName (r : Terms) (m : Term) := termsPossible r → ¬r m
def reports (r : Terms) : Option Term → Prop
  | none => full r
  | some m => ¬r m

theorem works {r : Terms} {m : Term} (no : ¬r m) : answers r (offer m) := by
  have h : ¬asks (instances r) (deadline r) m := by rw [everySet];exact no
  exact implement h

theorem reveals {r : Terms} {p : Decision} (h : answers r p) : ¬r (reads p) := by
  have v := requiredInformation h
  rw [everySet] at v
  exact v

theorem allThree (r : Terms) : ¬termsPossible r ↔ full r := by
  rw [proper];simp [full]

theorem implementIf {r : Terms} {m : Option Term} (h : reports r m) :
    checked r (m.map offer) := by
  cases m with
  | none => exact (allThree r).mpr h
  | some s => exact works (m := s) h

theorem whatWasKnown {r : Terms} {p : Option Decision} (h : checked r p) :
    reports r (p.map reads) := by
  cases p with
  | none => exact (allThree r).mp h
  | some p => exact reveals h

theorem promisedIff {I V : Type} (view : Terms → I → V) (allowed : (I → Prop) → Prop) :
    possible view allowed promised ↔ possible view allowed validName := by
  constructor
  · rintro ⟨p,ok⟩;exact ⟨fun z => reads (p z),fun r l a t => reveals (ok r l a t)⟩
  rintro ⟨m,ok⟩;exact ⟨fun z => offer (m z),fun r l a t => works (ok r l a t)⟩

theorem checkedIff {I V : Type} (view : Terms → I → V) (allowed : (I → Prop) → Prop) :
    possible view allowed checked ↔ possible view allowed reports := by
  constructor
  · rintro ⟨p,ok⟩;exact ⟨fun z => (p z).map reads,fun r l a => whatWasKnown (ok r l a)⟩
  rintro ⟨m,ok⟩;exact ⟨fun z => (m z).map offer,fun r l a => implementIf (ok r l a)⟩

/-- Three feasible maximal commitments, and their infeasible union. -/
def exceptFor (m : Option Term) : Terms := fun i => some i ≠ m

theorem unique {m y : Option Term} (v : reports (exceptFor m) y) : y = m := by
  cases y with
  | some i => exact Classical.byContradiction v
  | none =>
    cases m with
    | none => rfl
    | some i => exact (v i rfl).elim

theorem oneMissing {i j : Term} (v : validName (exceptFor (some i)) j) : j = i :=
  Option.some.inj (unique (m := some i) (y := some j)
    (v ((proper _).mpr ⟨i,fun bad => bad rfl⟩)))

theorem threeStates {V : Type} [Fintype V] (encode : Terms → V) (act : V → Decision)
    (ok : ∀ r, promised r (act (encode r))) : 3 ≤ Fintype.card V := by
  have recover (i : Term) : reads (act (encode (exceptFor (some i)))) = i :=
    oneMissing fun h => reveals (ok _ h)
  have inj : Function.Injective (fun i => encode (exceptFor (some i))) := by
    intro i j h
    exact (recover i).symm.trans ((congrArg (fun x => reads (act x)) h).trans (recover j))
  simpa [Term] using Fintype.card_le_of_injective _ inj

theorem fourStates {V : Type} [Fintype V] (encode : Terms → V) (act : V → Option Decision)
    (ok : ∀ r, checked r (act (encode r))) : 4 ≤ Fintype.card V := by
  have recover (i : Option Term) : (act (encode (exceptFor i))).map reads = i :=
    unique (whatWasKnown (ok _))
  have inj : Function.Injective (fun i => encode (exceptFor i)) := by
    intro i j h
    exact (recover i).symm.trans ((congrArg (fun x => (act x).map reads) h).trans (recover j))
  simpa [Term] using Fintype.card_le_of_injective _ inj

end InTime.Arrivals.Remainder
