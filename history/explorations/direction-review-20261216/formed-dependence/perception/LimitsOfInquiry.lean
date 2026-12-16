import ProtectedInquiry

/-! Compare finite experiments under different accounts of how commands
are executed. A controller is even allowed to see the entire chart at
each command boundary. No claim about unobserved internal microsteps. -/
namespace Composite.Possibility.Four.Echo

section History
variable {S A : Type}

/-- A policy has the current state and the entire reverse history of
pre-command states and issued commands. The trace records every result. -/
def trace (f : S → A → S) (π : S → List (S × A) → A) :
    ℕ → S → List (S × A) → List (A × S)
  | 0, _, _ => []
  | n+1, x, r =>
    let a := π x r
    (a,f x a)::trace f π n (f x a) ((x,a)::r)

def throughout (p : S → Prop) (l : List (A × S)) := ∀ q ∈ l, p q.2

/-- Necessary and sufficient across all initial states, with the
constraint evaluated in the first dynamics. For a particular start
only reachable states need to be checked. -/
theorem indistinguishable (f g : S → A → S) (p : S → Prop) :
    (∀ x a, p x → p (f x a) → f x a = g x a) ↔
    ∀ π n x r, p x → throughout p (trace f π n x r) →
      trace f π n x r = trace g π n x r := by
  constructor
  · intro same π n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro x r hx h
      have hy : p (f x (π x r)) := h _ (List.mem_cons_self ..)
      have rest : throughout p (trace f π n (f x (π x r)) ((x,π x r)::r)) :=
        fun q hq => h q (List.mem_cons_of_mem _ hq)
      rw [trace,trace,← same x (π x r) hx hy,ih _ _ hy rest]
  · intro same x a hx hy
    have t := same (fun _ _ => a) 1 x [] hx (by
      intro q hq
      simp only [trace,List.mem_singleton] at hq
      exact hq ▸ hy)
    simpa [trace] using t
end History

/-- An alternative actuator runs A twice while J is missing. The outside
observer sees the first receipt and the final state, not the repeat. -/
def rival (b : Bits) (a : Bool) : Bits :=
  if !a && !b.2 then b else delta b a

theorem two_explanations :
    (∀ q ∈ notes, rival q.1 q.2.1 = q.2.2) ∧
    (∀ b a, rival (rival b a) a = b) ∧
    (∀ b a, doAct (scene true b) a = scene true (rival b a) ∨
      doAct (doAct (scene true b) a) a = scene true (rival b a)) ∧
    (∀ a, estimate notes forkPoint a ≠ some (rival forkPoint a) ↔ a = false) := by
  rw [observed.1]
  refine ⟨by decide,?_,?_,?_⟩
  · rintro ⟨v,j⟩ a; cases a <;> cases v <;> cases j <;> decide
  · rintro ⟨v,j⟩ a; cases a <;> cases v <;> cases j <;> decide
  · intro a; cases a <;> decide

theorem without_C (π : Bits → List (Bits × Bool) → Bool) (n : ℕ) (b : Bits)
    (h : reserve (scene true b))
    (p : throughout (fun x => reserve (scene true x)) (trace delta π n b [])) :
    trace delta π n b [] = trace rival π n b [] := by
  refine (indistinguishable delta rival (fun x => reserve (scene true x))).mp ?_ π n b [] h p
  rintro ⟨v,j⟩ a
  simp only [reserve_iff]
  cases a <;> cases v <;> cases j <;> unfold enough <;> decide

abbrev World := Bool × Bits
abbrev Command := Option Bool
def site (x : World) := if x.1 then sheltered x.2 else scene true x.2
def issue : Command → Call G
  | none => summon
  | some a => act a

/-- The actual dynamics, a uniform alternative, and a context-dependent
alternative. Only the first is the original single-step law. -/
def extendFlow (f : Bool → Bits → Bool → Bits) (x : World) : Command → World
  | none => (xor x.1 x.2.1,x.2)
  | some a => (x.1,f x.1 x.2 a)

def actual := extendFlow (fun _ => delta)
def repeatA := extendFlow (fun _ => rival)
def localRepeat := extendFlow (fun c => if c then delta else rival)

theorem physical (x : World) (a : Command) :
    offer (site x) (issue a) = site (actual x a) := by
  obtain ⟨c,v,j⟩ := x
  cases a with
  | none => cases c <;> cases v <;> cases j <;> decide
  | some a =>
    cases c
    · exact (transition true _ _).1
    · exact (unchanged _ _).1

def protect (x : World) := reserve (site x)
def includeC (x : World) := protect x ∧ (C ∈ site x → Repairs (site x) C)

/-- With V present C can be restored by V,U. Without V and J it cannot.
No characterisation of repairs in the remaining states is required. -/
theorem protect_iff (x : World) : protect x ↔ x.1 = true ∨ enough x.2 := by
  obtain ⟨c,b⟩ := x
  cases c
  · simpa [protect,site] using reserve_iff b
  · exact iff_of_true (.inl (backups b).1) (.inl rfl)

theorem includeC_needs (x : World) (h : includeC x) : enough x.2 := by
  rcases (protect_iff _).mp h.1 with e|e
  · obtain ⟨c,v,j⟩ := x
    change c = true at e
    subst c
    cases v <;> cases j <;> try first | exact .inl rfl | exact .inr rfl
    exact (exposed.2.2.1 (h.2 (by decide))).elim
  · exact e

theorem price_of_evidence (π : World → List (World × Command) → Command)
    (n : ℕ) (x : World) (h : includeC x)
    (p : throughout includeC (trace actual π n x [])) :
    trace actual π n x [] = trace repeatA π n x [] := by
  refine (indistinguishable actual repeatA includeC).mp ?_ π n x [] h p
  rintro ⟨c,v,j⟩ a h₁ h₂
  have h₃ := includeC_needs _ h₁
  have h₄ := includeC_needs _ h₂
  revert h₃ h₄
  cases a with
  | none => exact fun _ _ => rfl
  | some a => cases a <;> cases v <;> cases j <;> simp [enough,actual,extendFlow,delta,repeatA,rival]

/-- A protected trial need not tell how the actuator behaves outside
the protection. Even allowing the formation and departure of C does
not overcome this limitation for the specified commands. -/
theorem cannot_transfer (π : World → List (World × Command) → Command)
    (n : ℕ) (x : World) (h : protect x)
    (p : throughout protect (trace actual π n x [])) :
    trace actual π n x [] = trace localRepeat π n x [] := by
  refine (indistinguishable actual localRepeat protect).mp ?_ π n x [] h p
  rintro ⟨c,v,j⟩ a
  simp only [protect_iff]
  cases a with
  | none => exact fun _ _ => rfl
  | some a =>
    cases c <;> cases a <;> cases v <;> cases j <;>
      simp [enough,actual,extendFlow,delta,localRepeat,rival]

end Composite.Possibility.Four.Echo
