import Dao.Core.Kernel.FiniteResponse

/-!
# Can we book a time while one reply is missing?

Keep the reading fixed. An entry is true, false, or still unknown. Every
way of filling the unknown entries independently is allowed. At most two calls
to the ordinary solver suffice. A pending result carries an open
question about a possible policy, plus evidence that two completions
disagree about feasibility. Fill that entry and check again. A single
reply need not settle the whole problem.
-/
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Test.BookingClient
open Dao.Core.Kernel.FiniteResponse

universe u v w
variable {S : Type u} {A : Type v} {E : Type w}
variable (rows : List S) (menu : List A) (read : S → E)
variable (p : S → A → Option Bool)

def fill (d : Bool) (s : S) (a : A) := (p s a).getD d

def Completes (q : S → A → Bool) : Prop :=
  ∀ s a b, p s a = some b → q s a = b

theorem fills (d : Bool) : Completes p (fill p d) := by
  intro s a b eq
  unfold fill
  rw [eq]
  rfl

abbrev Accept (q : S → A → Bool) (s : S) (a : A) := q s a = true

abbrev Works (q : S → A → Bool) (f : E → Option A) :=
  ∀ z, CorrectAt rows menu (Accept q) read z (f z)

private theorem weaken {q r : S → A → Bool} {f : E → Option A}
    (step : ∀ s a, Accept q s a → Accept r s a)
    (good : Works rows menu read q f) : Works rows menu read r f := by
  intro z
  have h := good z
  cases e : f z with
  | none => rw [e] at h; exact h
  | some a =>
    rw [e] at h
    exact ⟨h.1, h.2.1, fun s m same => step s a (h.2.2 s m same)⟩

private theorem extremes {q : S → A → Bool} (h : Completes p q) (s : S) (a : A) :
    (Accept (fill p false) s a → Accept q s a) ∧
    (Accept q s a → Accept (fill p true) s a) := by
  unfold Accept fill
  cases e : p s a with
  | none => exact ⟨(fun eq => nomatch eq), fun _ => rfl⟩
  | some b => rw [h s a b e]; exact ⟨id, id⟩

-- Select an actual row. A proof of existence alone disappears at runtime.
private def locate (test : S → Prop) [∀ s, Decidable (test s)] :
    (xs : List S) → (∃ s ∈ xs, test s) → {s // s ∈ xs ∧ test s}
  | [], h => (show False by obtain ⟨_, m, _⟩ := h; cases m).elim
  | s :: rest, h =>
    if ok : test s then ⟨s, .head _, ok⟩ else
      let hit := locate test rest (by
        obtain ⟨t, m, h⟩ := h
        cases m with
        | head => exact (ok h).elim
        | tail _ mt => exact ⟨t, mt, h⟩)
      ⟨hit.val, .tail _ hit.property.1, hit.property.2⟩

/-- Each policy answers on exactly the represented readings. A proposed
action in the last branch is conditional and cannot yet be used. -/
inductive Answer where
  | ready (f : E → Option A)
      (safe : ∀ q, Completes p q → Works rows menu read q f)
  | blocked (z : E) (b : Obstruction rows menu (Accept (fill p true)))
      (present : Occupied rows read z) (same : ∀ s ∈ b.rows, read s = z)
      (impossible : ∀ q, Completes p q → ¬ ∃ f, Works rows menu read q f)
  | pending (z : E)
      (possible : E → Option A) (action : A)
      (atReport : possible z = some action)
      (who : S) (gap : who ∈ rows ∧ read who = z ∧ p who action = none)
      (yes : Works rows menu read (fill p true) possible)
      (no : ¬ ∃ f, Works rows menu read (fill p false) f)

variable [DecidableEq E]

/-- Try the conservative reading first. Only a failed choice needs the
optimistic pass. An open question is local to one possible policy. -/
def inspect : Answer rows menu read p :=
  match solve rows menu (Accept (fill p false)) read with
  | .rule f ok => .ready f fun _ h =>
    weaken rows menu read (fun s a => (extremes p h s a).1) ok
  | .blocked z b present same =>
    match solve rows menu (Accept (fill p true)) read with
    | .blocked t c seen together => .blocked t c seen together (by
        rintro q h ⟨f, good⟩
        have yes := weaken rows menu read (fun s a => (extremes p h s a).2) good
        exact c.notSplit together ((repairIff _ _ _ _).mp ⟨f, yes⟩ c))
    | .rule f yes =>
      have atZ := yes z
      match e : f z with
      | none => (show False by rw [e] at atZ; exact atZ present).elim
      | some a =>
        let who := locate (fun s => p s a = none) b.rows (by
          rw [e] at atZ
          obtain ⟨s, m, fails⟩ := b.rejects a atZ.2.1
          have passes := atZ.2.2 s (b.listed s m) (same s m)
          refine ⟨s, m, ?_⟩
          unfold Accept fill at passes fails
          cases g : p s a with
          | none => exact g
          | some x =>
            rw [g] at passes fails
            exact (fails passes).elim)
        .pending z f a e who.val
          ⟨b.listed _ who.property.1, same _ who.property.1, who.property.2⟩ yes
          (fun h => b.notSplit same ((repairIff _ _ _ _).mp h b))

-- Two possible rosters. Book either the morning (false) or evening (true).
-- The first roster can only come in the morning. The second can come in
-- the evening and has yet to tell us about the morning.
def roster (reply : Option Bool) : Bool → Bool → Option Bool
  | false, evening => some (!evening)
  | true, false => reply
  | true, true => some true

def book (reply : Option Bool) :=
  inspect [false, true] [false, true] (fun _ => ()) (roster reply)

#guard match book none with
  | .pending _ _ a _ who .. => !a && who
  | _ => false
#guard match book (some false) with
  | .blocked .. => true
  | _ => false
#guard match book (some true) with
  | .ready f _ => f () == some false
  | _ => false

-- One positive reply need not be enough if several entries are missing.
#guard match inspect [false, true] [false, true] (fun _ => ())
    (fun s a => if a then some false else if s then some true else none) with
  | .pending _ _ a _ who .. => !a && !who
  | _ => false

/-! What if a reading is missing as well? Two known rosters (report false
and report true) both need morning. A third roster with an unknown report
needs evening. Both observed groups look fine before placing the third
roster. Either placement makes a rule impossible. -/

def rosters : List (Option Bool) := [some false, some true, none]
def needs (s : Option Bool) (evening : Bool) : Bool := evening == s.isNone

theorem unknownReading (actual : Bool) :
    ¬ ∃ f, Works rosters [false, true] (fun s => s.getD actual) needs f := by
  rintro ⟨f, works⟩
  have h := works actual
  have fresh : (none : Option Bool) ∈ rosters := .tail _ (.tail _ (.head _))
  have earlier : some actual ∈ rosters := by
    cases actual
    · exact .head _
    · exact .tail _ (.head _)
  cases e : f actual with
  | none =>
    rw [e] at h
    exact h ⟨none, fresh, rfl⟩
  | some a =>
    rw [e] at h
    have morning := h.2.2 (some actual) earlier rfl
    have evening := h.2.2 none fresh rfl
    cases a
    · cases evening
    · cases morning

end Dao.Test.BookingClient
