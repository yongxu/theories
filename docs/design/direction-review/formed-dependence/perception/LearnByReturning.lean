import BeliefFromContact

/-! Learn transitions solely from recorded attempts and replies. delta
is not called by collect, lookup, expect, select or correct. -/
namespace Composite.Possibility.Four.Echo

abbrev Sample := Bits × Bool × Bits
abbrev Log := List Sample

/-- Each row takes nine attempts: two double pulses on each side
of one command. Only returns and the issued command enter the log. -/
def collect (s : Scene) : List Bool → Log × Scene
  | [] => ([],s)
  | a::as =>
    let pre := sense s
    let post := sense (doAct pre.2 a)
    let rest := collect post.2 as
    ((pre.1,a,post.1)::rest.1,rest.2)

def lookup (b : Bits) (a : Bool) : Log → Option Bits
  | [] => none
  | (x,u,y)::more => if x = b ∧ u = a then some y else lookup b a more

def expect (log : Log) (b : Bits) : List Bool → Option Bits
  | [] => some b
  | a::as => (lookup b a log).bind (fun x => expect log x as)

def attempt (s : Scene) : List Bool → Scene
  | [] => s
  | a::as => attempt (doAct s a) as

def train : List Bool := [false,true,false,true,false,true,false,true]

/-- Reference calculations for the proof only. -/
def path (b : Bits) : List Bool → Bits
  | [] => b
  | a::as => path (delta b a) as

def rows (b : Bits) : List Bool → Log
  | [] => []
  | a::as => (b,a,delta b a)::rows (delta b a) as

theorem measured (b : Bits) (as : List Bool) :
    collect (scene true b) as = (rows b as,scene true (path b as)) := by
  induction as generalizing b with
  | nil => rfl
  | cons a as ih =>
    simp only [collect,restored,(transition _ _ _).1,response,if_true,ih,path,rows]

theorem enact (b : Bits) (as : List Bool) :
    attempt (scene true b) as = scene true (path b as) := by
  induction as generalizing b with
  | nil => rfl
  | cons a as ih => rw [attempt,(transition _ _ _).1,ih,path]

theorem closed_tour (b : Bits) : (collect (scene true b) train).2 = scene true b := by
  rw [measured]
  suffices path b train = b by simp only [this]
  obtain ⟨v,j⟩ := b; cases v <;> cases j <;> decide

/-- Any starting configuration suffices. The eight queries see both
commands at each of the four signals. -/
theorem learned (fromState b : Bits) (a : Bool) :
    lookup b a (collect (scene true fromState) train).1 = some (delta b a) := by
  rw [measured]
  obtain ⟨u,j⟩ := fromState
  obtain ⟨v,w⟩ := b
  cases u <;> cases j <;> cases v <;> cases w <;> cases a <;> decide

theorem forecast (fromState b : Bits) (as : List Bool) :
    expect (collect (scene true fromState) train).1 (sense (scene true b)).1 as =
      some (sense (attempt (scene true b) as)).1 := by
  simp only [enact,response,if_true]
  induction as generalizing b with
  | nil => rfl
  | cons a as ih =>
    rw [expect,learned,Option.bind_some,ih,path]

/-- A finite-horizon search in the recorded model. No command sequence
is attached to any specific observation. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

def select (log : Log) (b goal : Bits) : List (List Bool) → Option (List Bool)
  | [] => none
  | p::ps => if expect log b p = some goal then some p else select log b goal ps

def choose (log : Log) (b goal : Bits) := select log b goal (words 2)

def correct (log : Log) (s : Scene) (goal : Bits) : Option Scene :=
  let current := sense s
  (choose log current.1 goal).map (attempt current.2)

/-- Return to the signal of the first training observation, in a
world in which that initial observation meant both could be replaced. -/
def memory : Log := (collect (scene true full) train).1
def reference : Bits := (sense (scene true full)).1

theorem no_data (b : Bits) (diff : b ≠ full) :
    correct [] (scene true b) reference = none := by
  obtain ⟨v,j⟩ := b
  cases v <;> cases j <;> first | exact absurd rfl diff | decide

theorem recovered (b : Bits) :
    correct memory (scene true b) reference = some (scene true full) := by
  simp only [correct,restored,response,if_true,memory,reference,measured]
  obtain ⟨v,j⟩ := b
  cases v <;> cases j <;> decide

theorem both_again (as : List Bool) :
    let s := (collect (step (run old firstW) U T) train).2
    ∃ t, correct memory (attempt s as) reference = some t ∧ Repairs t U ∧ Repairs t T := by
  dsimp only
  rw [start.2.2.1,closed_tour,enact,recovered]
  refine ⟨_,rfl,(meaning true full).1.mp ?_,(meaning true full).2.mp ?_⟩ <;>
    rw [response] <;> rfl

/-- The same fixed list of attempts cannot merge different worlds.
A compressed code used to pick that list must distinguish them. -/
theorem distinct_codes {C : Type} (encode : Bits → C) (plan : C → Script G)
    (works : ∀ b, run (scene true b) (plan (encode b)) = scene true full) :
    Function.Injective encode := by
  intro b c h
  have e := works b
  rw [h,← works c] at e
  have f := congrArg (fun s => run s (plan (encode c)).reverse) e
  simp only [rewind] at f
  have g := congrArg (fun s => (sense s).1) f
  simpa only [response,if_true] using g

end Composite.Possibility.Four.Echo
