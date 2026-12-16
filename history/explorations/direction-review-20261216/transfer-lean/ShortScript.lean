import TwoReplies

/-!
# Compile the waiting test with a single additional observation along any path
-/
set_option autoImplicit false
namespace ShortScript

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply MarkReply TwoReplies SpareFlight RemainingTests

/-- A selection from the permitted rounds, independent of the hidden split. -/
structure Menu (R : Round edge x y → Prop) where
  i : Leg R
  l : Leg R
  c : Leg R
  extra : Option (Leg R)

def permits (R : Round edge x y → Prop) (o : S) (life : Nat) : Option (Leg R) → Prop
  | none => ¬ spare R o life
  | some m => ¬ AssayMarks.touch o life m.val

structure Valid (o : S) (life : Nat) (p : Menu R) : Prop where
  hi : FirstOnly o life p.i.val
  lo : SecondOnly o life p.l.val
  both : timely o life p.c.val.first ∧ timely o life p.c.val.second
  more : permits R o life p.extra

variable {d : Device R} {p : Menu R}

def quick (p : Menu R) (N lag w : Nat) (s : State S) : Trial R (j+1) 1 :=
  if w = 1 ∨ w = 2 ∧ gap x y s.book % 2 = 0 then center p.c
  else if (free N lag s.busy : Int) = cut x y w s.book then soloTest p.i
  else jointTest p.c

def build (p : Menu R) (N lag : Nat) (o : S) (w : Nat) :
    (j : Nat) → State S → Trial R j 1
  | 0,_ => .done (false,false)
  | 1,s => quick p N lag w s
  | j+2,s =>
    if TrialBudget.direct x y N lag w s then quick p N lag w s
    else match p.extra with
      | some m => TwoReplies.skip p.i p.l m o w
      | none =>
        if cut x y w s.book ≤ (free N lag s.busy : Int) then across p.i p.l
        else if level x y w s.book = 0 then postpone p.l (highTest p.i)
        else postpone p.l (build p N lag o w (j+1) (Occupied.delay s))

theorem quickCorrect (m : Valid o life p) (ok : faithful N lag o life w s.book f d)
    (pos : 0 < w) (yes : easy x y w s.book (free N lag s.busy)) :
    reads x y w s.book f (run d (quick (j := j) p N lag w s) s) := by
  unfold quick
  split
  · exact byCenter m.both ok (by assumption)
  split
  · exact bySolo m.hi ok pos (by assumption)
  · apply byJoint m.both ok pos
    simp only [easy,Narrow] at yes
    omega

theorem buildCorrect (m : Valid o life p) (ok : faithful N lag o life w s.book f d)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (yes : ready R N lag o life w j s) :
    reads x y w s.book f (run d (build p N lag o w j s) s) := by
  induction j generalizing s with
  | zero => exact False.elim yes
  | succ j ih =>
    cases j with
    | zero => exact quickCorrect m ok pos yes
    | succ k =>
      rw [build]
      split
      · rename_i fast
        apply quickCorrect m ok pos
        simpa only [TrialBudget.direct,decide_eq_true_eq,easy,Narrow,or_assoc] using fast
      · rename_i slow
        have no : ¬ easy x y w s.book (free N lag s.busy) := by
          simpa only [TrialBudget.direct,decide_eq_true_eq,easy,Narrow,or_assoc] using slow
        have extra := m.more
        cases e : p.extra with
        | some a =>
          rw [e] at extra
          exact bySkip m.hi m.lo ok extra
        | none =>
          rw [e] at extra
          rw [ready] at yes
          have h := (yes.resolve_left no).resolve_left extra
          simp only [low,cut] at h
          dsimp only
          split
          · exact byAcross m.hi m.lo ok pos (by assumption)
          split
          · rename_i l
            apply byDelay m.lo ok pos lead (by split at h <;> omega)
            intro a
            exact higher rfl ok m.hi (by omega)
          · rename_i t z
            have delay : (read x y s.book).r < free N lag s.busy ∧
                ready R N lag o life w (k+1) (Occupied.delay s) := by
              apply h.resolve_left
              rw [if_neg z]
              exact t
            apply byDelay m.lo ok pos lead delay.1
            intro _
            exact ih ok lead delay.2

#print axioms quickCorrect
#print axioms buildCorrect

end ShortScript
