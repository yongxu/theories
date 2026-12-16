import Reopen

/-! Closing the old recording loop. A policy may inspect all past actions
    and *all* recorded states, including the full occupancy log. It does
    not get the trips, a clock, an outcome label, or a hidden world id. -/
set_option autoImplicit false
namespace Concern.Reaction.Window.Feedback
open OldUse

universe u v
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {n lag life w : Nat} {A : Type v}

/-- Same two delivered flags and same two contacts at the recording
    deadline. No equality of paths, travel times or other deadlines. -/
def SameInput (o : S) (life : Nat) (r t : Round edge x y) :=
  (r.first.stop = o ↔ t.first.stop = o) ∧ (r.second.stop = o ↔ t.second.stop = o) ∧
  (timely o life r.first ↔ timely o life t.first) ∧
  (timely o life r.second ↔ timely o life t.second)

theorem same_step {r t : Round edge x y} (eq : SameInput o life r t)
    (s : State S) : tick n lag o life w s r = tick n lag o life w s t := by
  obtain ⟨a,b,c,d⟩ := eq
  have sup : supply w o r = supply w o t := by
    unfold supply
    by_cases f : t.first.stop = o <;> by_cases g : t.second.stop = o <;> simp [a,b,f,g]
  have wr {i : S} {p q : Trip edge i} (h : timely o life p ↔ timely o life q)
      (z : Nat) (b : Memory S) : save o life p z b = save o life q z b :=
    by by_cases ok : timely o life q <;> simp [save,h,ok]
  have rem {i : S} {p q : Trip edge i} (h : timely o life p ↔ timely o life q)
      (z : Nat) : unbound o life p z = unbound o life q z :=
    by by_cases ok : timely o life q <;> simp [unbound,h,ok]
  simp only [tick,post,frame,capture,hold,contest,sup,wr c,wr d,rem c,rem d]

abbrev Log (A : Type v) (S : Type u) := List (A × State S)
abbrev Policy (A : Type v) (S : Type u) := Log A S → A

def current : Log A S → State S
  | [] => ⟨[],[]⟩
  | (_,s)::_ => s

/-- The policy itself determines the next encounter. An environment
    may also adapt to the complete public history. -/
def run (n lag : Nat) (o : S) (life w : Nat)
    (env : Log A S → A → Round edge x y) (choose : Policy A S) : Nat → Log A S
  | 0 => []
  | k+1 =>
    let h := run n lag o life w env choose k
    let a := choose h
    (a,tick n lag o life w (current h) (env h a))::h

/-- No amount of feedback can separate two environments through this
    interface. It suffices to compare requests reachable on the left. -/
theorem indistinguishable {e f : Log A S → A → Round edge x y}
    {choose : Policy A S} (eq : ∀ k,
      let h := run n lag o life w e choose k
      SameInput o life (e h (choose h)) (f h (choose h))) (k : Nat) :
    run n lag o life w e choose k = run n lag o life w f choose k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,run,← ih]
    simp only [same_step (n := n) (lag := lag) (w := w) (eq k)]

/-- What the recording interface says in the first trial which sends
    only the first probe to the outlet. No spare-capacity hypothesis. -/
theorem first_book {r : Round edge x y} (gain : 0 < w)
    (hit : r.first.stop = o) (miss : r.second.stop ≠ o) (n lag life : Nat) :
    (tick n lag o life w ⟨[],[]⟩ r).book =
      if r.first.ticks < life then [((),x)] else [] := by
  let p := contest w o r [] true
  let u := min (free n lag []) (demand p)
  have win : Left p := by
    apply (left_iff ..).2
    unfold p
    rw [margin]
    simp [supply,diff,hit,miss,show OldUse.read x y [] = ⟨0,0⟩ from rfl]
    omega
  have e : Early (free n lag []) p u (leftOver p u) := early_iff.mpr ⟨rfl,rfl⟩
  have alive := (marks e).1.mpr (Or.inl win)
  change capture o life r (leftOver p u) [] = _
  simp [capture,save,alive,timely,hit,miss]

end Concern.Reaction.Window.Feedback
