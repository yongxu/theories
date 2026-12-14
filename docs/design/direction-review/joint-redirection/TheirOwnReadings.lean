import TooSoonToKnow
import UseWhatRemains

/-! Use private data from the six-site process. The responses
are to this proposal, not consent carried over from an older one.
No actor is told the origin or who else is going to participate. -/
set_option autoImplicit false
namespace InTime.Arrivals
open LastCrossing SharedDecision JointDecision.Raw.Four JointDecision.Attempts
open AtTheReceiver Composite Division.Return.Replies
noncomputable section
open scoped Classical
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past} {n : ℕ}

/-- The single additional local reading used for coordination:
the sum of the signed components, not just their squared norm. -/
def stamp (row : Axes → ℤ) : Past :=
  let b := ∑ k, row k
  if b = 1 then history 0 else if b = 0 then history 1 else history 2

def label : Places → Past
  | none => history 0
  | some none => history 1
  | some (some _) => history 2

theorem different : Function.Injective label := by
  rintro (_|(_|⟨⟨⟩⟩)) (_|(_|⟨⟨⟩⟩)) h <;>
    first | rfl | revert h;decide

theorem rowStamp (way : Bool) (u : Shares) (i : Places) :
    stamp ((whole way u).rows (place middle i)) = label i := by
  have zero := goneAtD way
  rcases i with _|(_|⟨⟨⟩⟩) <;>
    simp [stamp,whole,place,label,WhoActs.splitAt,Division.divide,Fintype.sum_option,zero]

def readHere (row : Axes → ℤ) (info : View n) : Option Bool :=
  let k := if strong row (atStep info 1 - atStep info 2) then 1 else 2
  if info.1 = some true ∨ atStep info k ≠ atStep info n then none
  else if atStep info n = -1 ∨ atStep info n = 0 then some true
  else if atStep info n = 1 then some false else none

omit [DecidableEq G] in
/-- The old successful reader factors through a factual bit and
a stop. No old command has to be issued to extract that bit. -/
theorem factual (d : Two G) (p q : Past) (row : Axes → ℤ) (info : View n) :
    (readHere row info).map (action d p q) = feel d p q row info := by
  simp only [readHere,feel,compareAt,interpret]
  split_ifs <;> rfl

theorem whatItSays (fr : d.Free) (ne : p ≠ q) {e : Bool} {stop : Prop}
    {row : Axes → ℤ} {info : View n}
    (yes : acceptable true d (which p q e) stop (feel d p q row info)) :
    (stop → readHere row info = none) ∧ (¬stop → readHere row info = some e) := by
  rw [← factual] at yes
  cases reply : readHere row info with
  | none =>
    rw [reply] at yes
    exact ⟨fun _ => rfl,fun no => (no yes).elim⟩
  | some a =>
    rw [reply] at yes
    change (¬stop ∧ WhoActs.restore d (which p q e) (action d p q a)) ∨
      (stop ∧ true = false ∧ _) at yes
    rcases yes with ⟨no,ok⟩|⟨_,bad,_⟩
    · refine ⟨fun h => (no h).elim,fun _ => ?_⟩
      by_cases h : e = a
      · rw [h]
      exact (WhoActs.changesScene ok (noChange fr ne e a h)).elim
    contradiction

/-- Private reading and stamp at the *actual* descendant, using
all six simultaneous writers and their individual release times. -/
def instruction (d : Two G) (p q : Past) (row : Axes → ℤ) (info : View n) :=
  (readHere row info).map fun e =>
    (stamp row,(useStock d (which p q e) (which p q (!e))).pair (stamp row))

def orders (d : Two G) (p q : Past) (available : Entire → ℕ) (way : Bool)
    (u : Shares) (votes : Entire → Bool) (n : ℕ) (i : Places) :=
  let r := whole way u
  let τ := fun j => issue (r.rows j) (available j) (votes j)
  instruction d p q (r.rows (place middle i)) (localView r τ n votes (place middle i))

theorem everyone (fr : d.Free) (ne : p ≠ q)
    (available : Entire → ℕ) (time : 3 ≤ n ∧ inReach (available ∘ place middle) n)
    (way e old : Bool) (w : H → ℤ) {v : Division.Values (Option J)} {u : Shares}
    (x : JointDecision.Field.inherits (changed d p q way e w (if old then 3 else 0)) middle v)
    (y : JointDecision.Field.inherits v none u) (votes : Entire → Bool) (i : Places) :
    let send := orders d p q available way u votes n i
    let veto := refused old (votes ∘ place middle)
    (veto → send = none) ∧ (¬veto → send =
      some (label i,(useStock d (which p q e) (which p q (!e))).pair (label i))) := by
  have h := whatItSays fr ne (noAssignment fr ne available time true way e old w x y votes i)
  dsimp only [orders,instruction]
  constructor
  · intro yes;rw [h.1 yes];rfl
  intro no;rw [h.2 no,rowStamp];rfl

end
end InTime.Arrivals
