import Perturb

/-! Carry the controlled interruption into the same joint work. The
experimenter pauses the shared activity for the two private events. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Author

def pause (f : Author → Option Bool → Author) (reverse : Bool)
    (s : Bool × Author) (o : Option Bool) : Bool × Author :=
  let t := f s.2 o
  if s.1 then (true,t)
  else if o = none then (false,t) else (true,replaceFirst reverse t)

theorem past_pause (f : Author → Option Bool → Author) (reverse : Bool)
    (s : Author) (xs : Log) :
    xs.foldl (pause f reverse) (true,s) = (true,xs.foldl f s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons o xs ih => exact ih _

theorem pause_once (f : Author → Option Bool → Author) (reverse : Bool)
    (s : Author) (xs : Log) :
    (xs.foldl (pause f reverse) (false,s)).2 = intervene f reverse s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons o xs ih =>
    cases o with
    | none => exact ih _
    | some b =>
      rw [List.foldl_cons]
      exact congrArg Prod.snd (past_pause f reverse (replaceFirst reverse (f s (some b))) xs)

def delay (copy reverse : Bool) (q : Window sample) (i : Nat) (d e : H) :=
  let f := if copy then listenInstead false else step (testing false)
  size (play (pause f reverse) (false,begin sample) (fun s => s.2.pen.text) q i d e).ear

theorem pay (copy reverse : Bool) (q : Window sample) (i : Nat) (d e : H) (xs : Log)
    (link : stream q i d e = xs) (b : Bool) (k : Nat) (m : Option Bool)
    (score : inspected copy reverse xs = (some b,3,k,m)) :
    delay copy reverse q i d e = if b = !wire e then 0 else 2 := by
  simp only [inspected,Prod.mk.injEq] at score
  dsimp only [delay]
  rw [play_eq,pause_once,link]
  change size (together sample (q.resume i d) e (trial copy reverse xs).pen.text).ear = _
  rw [first_use _ _ (q.resumed i d).1 _ _ score.2.1,score.1]
  simp

def costs (copy reverse : Bool) :=
  (delay copy reverse (backlog sample 0) 0 [] [quiet],
   delay copy reverse (backlog sample 1) 2 [quiet] [])

theorem separable :
    (∀ copy, costs copy false = (0,0)) ∧
    costs false true = (0,2) ∧ costs true true = (2,0) := by
  refine ⟨fun c => ?_,?_,?_⟩
  · rw [costs,pay _ _ _ _ _ _ _ exposures.1 _ _ _ (controls c).1,
      pay _ _ _ _ _ _ _ exposures.2 _ _ _ (controls c).2]
    rfl
  · rw [costs,pay _ _ _ _ _ _ _ exposures.1 _ _ _ altered.1,
      pay _ _ _ _ _ _ _ exposures.2 _ _ _ altered.2.1]
    rfl
  · rw [costs,pay _ _ _ _ _ _ _ exposures.1 _ _ _ altered.2.2.1,
      pay _ _ _ _ _ _ _ exposures.2 _ _ _ altered.2.2.2]
    rfl

end Organizing.Ports.Drafts.Feedback.Arrival.Author
