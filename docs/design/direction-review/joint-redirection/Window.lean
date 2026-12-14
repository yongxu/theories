import SecondHearing

/-!
A stated coupling for an expiring opportunity. If the current brake
is lifted during a successful poll, the requested operation can be
resumed from x. Otherwise the closing step x → y happens. The coupling
itself and the criterion that no unnecessary intervention is allowed
are supplied. The vote, earlier loss and exact conditions are derived.
-/
set_option autoImplicit false
namespace JointDecision.Window
open RosterRevoke Hearing JointPracticeContinuation
open OrganizationalRuleInheritance (voters)

variable (s : State) (k : Nat)

/-- Test the actual accumulated messages after every slot, including
the initial instant. A successful prefix is acted upon immediately. -/
def enough (w : List Notice) : Bool :=
  match inbox w with
  | none => false
  | some ids => decide (k ≤ (voters s.org ids).length)

theorem enoughIff (w : List Notice) : enough s k w = true ↔ ByVote s k w := by
  rw [enough,byVoteIff]
  cases inbox w <;> simp

def catchFirst (past : List Notice) : List Notice → Bool
  | [] => enough s k past
  | a::rest => enough s k past || catchFirst (past ++ [a]) rest

theorem caught (past rest : List Notice) :
    catchFirst s k past rest = true ↔
    ∃ pre post, rest = pre ++ post ∧ ByVote s k (past ++ pre) := by
  induction rest generalizing past with
  | nil =>
    simp [catchFirst,enoughIff]
  | cons a rest ih =>
    rw [catchFirst,Bool.or_eq_true,enoughIff,ih]
    constructor
    · rintro (now | ⟨pre,post,eq,ok⟩)
      · exact ⟨[],_,rfl,by simpa using now⟩
      · exact ⟨a::pre,post,by rw [eq,List.cons_append], by simpa using ok⟩
    · rintro ⟨(_ | ⟨b,pre⟩),post,eq,ok⟩
      · exact .inl (by simpa using ok)
      · rw [List.cons_append] at eq
        obtain ⟨rfl,h⟩ := List.cons.inj eq
        exact .inr ⟨pre,post,h,by simpa using ok⟩

theorem latch (w : List Notice) :
    catchFirst s k [] w = true ↔ HadOpportunity s k w := by
  simpa [HadOpportunity] using caught s k [] w

/-- Suppressing silent slots preserves exactly the set of possible
prefixes, although several old prefixes can result in one new prefix. -/
private theorem pull (C : Team Nat) (w u v : List Notice) (eq : send w C = u ++ v) :
    ∃ pre post, w = pre ++ post ∧ send pre C = u := by
  induction w generalizing u with
  | nil =>
    have h : u = [] := (List.append_eq_nil_iff.mp eq.symm).1
    exact ⟨[],[],rfl,h.symm⟩
  | cons a w ih =>
    unfold send at eq
    rw [List.filter_cons] at eq
    split at eq
    · next yes =>
      cases u with
      | nil => exact ⟨[],_,rfl,rfl⟩
      | cons b u =>
        obtain ⟨rfl,eq'⟩ := List.cons.inj eq
        obtain ⟨p,q,e,h⟩ := ih u eq'
        exact ⟨a::p,q,by rw [List.cons_append,e],by simp [send,yes] at h ⊢; exact h⟩
    · next no =>
      obtain ⟨p,q,e,h⟩ := ih u eq
      exact ⟨a::p,q,by rw [List.cons_append,e],by simp [send,no] at h ⊢; exact h⟩

def ever (w : List Notice) (C : Team Nat) := catchFirst s k [] (send w C) = true

theorem preIff (w : List Notice) (C : Team Nat) :
    ever s k w C ↔ ∃ pre post, w = pre ++ post ∧ gate s k pre C := by
  rw [ever,latch]
  constructor
  · rintro ⟨u,v,eq,ok⟩
    obtain ⟨p,q,e,h⟩ := pull C w u v eq
    exact ⟨p,q,e,by rw [gate,h];exact ok⟩
  · rintro ⟨p,q,rfl,ok⟩
    exact ⟨send p C,send q C,List.filter_append p q,ok⟩

theorem everIncreasing (w : List Notice) : Increasing (ever s k w) := by
  intro A B sub hit
  obtain ⟨p,q,e,h⟩ := (preIff ..).mp hit
  exact (preIff ..).mpr ⟨p,q,e,increases s k p sub h⟩

theorem expiry {w : List Notice} {C : Team Nat} (yes : gate s k w C) :
    ever s k (w ++ [.tick]) C ∧ ¬ gate s k (w ++ [.tick]) C := by
  have eq : send (w ++ [.tick]) C = send w C ++ [.tick] := by
    simp [send,used]
  rw [ever,gate,eq,latch]
  exact ⟨(missed yes).1,(missed yes).2.1⟩

/-- A later invocation can still pass, but it cannot recover this
opportunity. Restart before expiry clears votes without buying time. -/
def untilClose : List Notice → List Notice
  | [] => []
  | .tick :: _ => []
  | .arrived i :: w => .arrived i :: untilClose w
  | .restart :: w => .restart :: untilClose w

theorem cut (w tail : List Notice) :
    untilClose (w ++ (.tick :: tail)) = untilClose w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp only [List.cons_append,untilClose,ih]

def lifted (w : List Notice) (C : Team Nat) := ever s k (untilClose w) C

theorem increasing (w : List Notice) : Increasing (lifted s k w) :=
  everIncreasing s k (untilClose w)

theorem irrevocable (w tail : List Notice) (C : Team Nat) :
    lifted s k (w ++ (.tick :: tail)) C ↔ lifted s k w C := by
  rw [lifted,cut]; rfl

theorem anotherRound :
    let w : List Notice := [.tick,.restart,.arrived 1,.arrived 3]
    ever late 2 w (fun _ => True) ∧ ¬ lifted late 2 w (fun _ => True) ∧
    lifted late 2 [.arrived 1,.arrived 3,.tick] (fun _ => True) ∧
    ¬ gate late 2 [.arrived 1,.arrived 3,.tick] (fun _ => True) := by
  intro w
  have sendAll (u : List Notice) : send u (fun _ => True) = u := by
    apply List.filter_eq_self.mpr
    intro a _
    cases a with
    | arrived i => exact (signsIff (fun _ => True) i).mpr trivial
    | _ => rfl
  have after : gate late 2 w (fun _ => True) := by
    rw [gate,sendAll,byVoteIff]
    exact ⟨[1,3],rfl,by decide⟩
  have before : gate late 2 [.arrived 1,.arrived 3] (fun _ => True) := by
    rw [gate,sendAll]
    exact timing.2.2.2.2.2.1
  refine ⟨(preIff ..).mpr ⟨w,[],(List.append_nil _).symm, after⟩,?_,
    (preIff ..).mpr ⟨_,[],rfl,before⟩, (expiry _ _ before).2⟩
  change ¬ ever late 2 [] (fun _ => True)
  rw [ever,sendAll,catchFirst]
  decide

universe u v z
variable {S : Type u} {E : Type v} {D : Intrinsic.System S}
  {a : E → S} {x y : S}

/-- The default consumes an opportunity. Lifting the brake releases
the same starting state for other uses. -/
noncomputable def settle (x y : S) (w : List Notice) (C : Team Nat) :=
  if catchFirst s k [] (send (untilClose w) C) then x else y

theorem physical (xy : D.step x y) (w : List Notice) (C : Team Nat) :
    D.Reach x (settle s k x y w C) := by
  unfold settle
  split
  · exact .refl _
  · exact .ofStep xy

/-- Insist both on retaining a joint continuation for the active requests
and on avoiding every unnecessary release. -/
theorem releaseIff (h : Critical D a x y) (r : E → Prop) (w : List Notice) (C : Team Nat) :
    (together D a (settle s k x y w C) r ∧ (lifted s k w C → ¬ together D a y r)) ↔
      (lifted s k w C ↔ full r) := by
  rw [← h.lossIff r]
  unfold settle lifted ever
  split
  · next hit => simp [hit,loss,h.available r]
  · next miss => simp [miss,loss,h.available r]

theorem recover (h : Critical D a x y) (V : Nat → E → Prop) {T : Type z}
    (slots : T → List Notice) :
    (∃ rule : Nat → (E → Prop) → Prop, ∀ r t,
      let C := fun i => rule i (read V i r)
      together D a (settle s k x y (slots t) C) r ∧
        (lifted s k (slots t) C → ¬ together D a y r)) ↔
    ∃ C, Covers V (fun t => lifted s k (slots t)) C := by
  simp only [releaseIff s k h]
  exact coverIff (fun _ => increasing _ _ _)

end JointDecision.Window
