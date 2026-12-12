import ReadingDelay

/-!
# A common intervention on four mechanisms

Always start the cue and the matching work in phase false. Make a
first contact at 0 and the second at any g ≥ 1. All other ticks are
ordinary waits. Each outgoing port is supplied by the contacted line.
The same two contacts feed four alternative cue generators. Only one
mechanism is installed on any trial.
-/

namespace GapProbe

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open WornPaths TwoPassages TwoDrops FixedContact

inductive Method where
  | reverse | delay | hold | pass
  deriving DecidableEq

def odd (n : Nat) := decide (n%2 = 1)
def event (g n : Nat) := decide (n = 0 ∨ n = g)
def source (g : Nat) : Nat → State
  | 0 => fresh false
  | n+1 => move (source g n) (event g n)
def which (g n : Nat) : Level :=
  if n = 0 then .new else if n ≤ g then .marked else .spent
def emitted (g n : Nat) := if event g n then mouth (source g n) else (false,false)
def saved (g : Nat) : Nat → PairRelay.Store
  | 0 => PairRelay.vacant
  | n+1 => PairRelay.collect (-1) 1 (saved g n) (emitted g n)
def crossing (g : Nat) : Nat → ThroughVote.Track
  | 0 => ⟨(false,false),dark⟩
  | n+1 => ThroughVote.flow 2 (crossing g n) (emitted g n)
def delayed (g : Nat) : Nat → Bool
  | 0 => false
  | 1 => false
  | n+2 => source g n (-1)

def cues (g : Nat) (m : Method) : Cue := fun n =>
  match m with
  | .reverse => SpentSignal.read Bool.not (source g n)
  | .delay => source g n 1 || delayed g n
  | .hold => source g n 1 || (saved g n).out 1
  | .pass => source g n 1 || (crossing g n).line 2

variable {g : Nat}

theorem next (n : Nat) : odd (n+1) = !odd n := by
  unfold odd
  by_cases e : n%2 = 1
  · rw [decide_eq_true e,decide_eq_false (show (n+1)%2 ≠ 1 by omega)]
    rfl
  · rw [decide_eq_false e,decide_eq_true (show (n+1)%2 = 1 by omega)]
    rfl

theorem everyTwo (n : Nat) : odd (n+2) = odd n := by
  rw [next,next]
  cases odd n <;> rfl

theorem physical (pos : 0 < g) (n : Nat) :
    Same (source g n) (line (which g n) (odd n)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    have q := LearnContact.closed ih (event g n)
    rw [source,next]
    have eq : which g (n+1) = update (which g n) (event g n) := by
      unfold which event
      by_cases z : n = 0
      · subst n
        rw [if_neg (by decide : ¬ 0+1 = 0),if_pos (show 0+1 ≤ g from pos)]
        rfl
      rw [if_neg (Nat.succ_ne_zero n),if_neg z]
      by_cases e : n = g
      · rw [if_neg (by omega : ¬n+1 ≤ g),if_pos (by omega : n ≤ g),
          decide_eq_true (Or.inr e)]
        rfl
      rw [decide_eq_false (by omega : ¬(n=0 ∨ n=g))]
      by_cases w : n ≤ g
      · rw [if_pos w,if_pos (by omega : n+1 ≤ g)]
        rfl
      · rw [if_neg w,if_neg (by omega : ¬n+1 ≤ g)]
        rfl
    rw [eq]
    exact q

theorem first (g : Nat) : emitted g 0 = (false,true) := rfl

theorem second (pos : 0 < g) : emitted g g = (odd g,!odd g) := by
  unfold emitted mouth
  rw [show event g g = true by unfold event; exact decide_eq_true (Or.inr rfl),
    physical pos g 1,physical pos g 2]
  unfold which
  rw [if_neg (by omega : g ≠ 0),if_pos (Nat.le_refl g)]
  cases odd g <;> rfl

theorem blank {n : Nat} (nonzero : n ≠ 0) (other : n ≠ g) :
    emitted g n = (false,false) :=
  if_neg (by unfold event; intro e; exact (of_decide_eq_true e).elim nonzero other)

theorem bits (pos : 0 < g) (n : Nat) :
    source g n (-1) = !odd n ∧ source g n 0 = odd n ∧
    source g n 1 = (decide (n ≤ g) && odd n) ∧
    register (source g n) = decide (g < n) := by
  unfold register right
  rw [physical pos n _,physical pos n _,physical pos n _,physical pos n _]
  cases n with
  | zero => exact ⟨rfl,rfl,rfl,by rw [decide_eq_false (Nat.not_lt_zero _)]; rfl⟩
  | succ n =>
    unfold which
    rw [if_neg (Nat.succ_ne_zero n)]
    by_cases w : n+1 ≤ g
    · rw [if_pos w,decide_eq_true w,decide_eq_false (by omega : ¬g < n+1)]
      cases odd (n+1) <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · rw [if_neg w,decide_eq_false w,decide_eq_true (by omega : g < n+1)]
      cases odd (n+1) <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem waiting {n : Nat} (h : n < g) :
    (saved g (n+1)).held = (false,true) ∧ Same (saved g (n+1)).out dark := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    rw [saved,blank (by omega) (by omega)]
    unfold PairRelay.collect
    rw [a]
    exact ⟨rfl,d.step⟩

def seed (g : Nat) := TwoDrops.pair 1 (if odd g then 2 else 3)
theorem released (pos : 0 < g) (n : Nat) :
    (saved g (g+1+n)).held = (false,false) ∧
    Same (saved g (g+1+n)).out (evolve (seed g) n) := by
  induction n with
  | zero =>
    have e : (saved g g).held = (false,true) ∧ Same (saved g g).out dark := by
      cases g with
      | zero => exact False.elim (Nat.lt_irrefl _ pos)
      | succ k => exact waiting (Nat.lt_succ_self k)
    rw [Nat.add_zero,saved,second pos]
    unfold PairRelay.collect seed
    rw [e.1]
    have zero (i : Int) : step (saved g g).out i = false := e.2.step i
    cases odd g <;> refine ⟨rfl,fun i => ?_⟩ <;>
      simp [FixedContact.any,zero,PairRelay.site,evolve]
  | succ n ih =>
    rw [Nat.add_succ,saved,blank (by omega) (by omega)]
    unfold PairRelay.collect
    rw [ih.1]
    exact ⟨rfl,ih.2.step⟩

#print axioms physical
#print axioms second
#print axioms bits
#print axioms waiting
#print axioms released

end GapProbe
