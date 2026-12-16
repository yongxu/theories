import AllReaders
import RelayGeometry
import FixedStations

/-!
# Which delays can replace an inhibitory cue reader?

Grant a positive reader the entire current cue and the entire preceding
one. Even its first output may be arbitrary. Requiring success from
both work phases and both cue phases rules it out. A two-tick delay
of one tap suffices. A separate passing track grown from the discarded
lights realizes exactly this signal without a two-tick delay register.
-/

namespace ReadingDelay

open Dao.Core.LocalRegeneration WorkReserve EncounterTrace TwoPassages WornPaths
open TrialTimes Restart TwoDrops

/-- First argument is the previous snapshot, second is current. -/
def Positive (r : State → State → Bool) :=
  ∀ x y a b, Below x a → Below y b → r x y = true → r a b = true
def lagOne (r : State → State → Bool) (g : Bool → Bool) (p : Bool) : Cue
  | 0 => g p
  | n+1 => r (struck p n) (struck p (n+1))

def Covers (c : Bool → Cue) := ∀ u b p, Ready u b → Settles u (c p)

private theorem equal {r : State → State → Bool} (m : Positive r)
    {s t u v : State} (a : Same s u) (b : Same t v) : r s t = r u v := by
  have lo : r s t = true → r u v = true :=
    m _ _ _ _ (fun i e => (a i).symm.trans e) (fun i e => (b i).symm.trans e)
  have hi : r u v = true → r s t = true :=
    m _ _ _ _ (fun i e => (a i).trans e) (fun i e => (b i).trans e)
  revert lo hi
  cases r s t <;> cases r u v <;> decide

private theorem under (p : Bool) : Below (twice p) (fresh p) ∧ Below (twice p) (once p) := by
  constructor <;> intro i <;> cases p <;> cases i with
  | negSucc n => match n with | 0 | 1 | 2 | _+3 => exact fun h => h
  | ofNat n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | _+5 =>
      first | exact fun h => h | exact fun h => False.elim (Bool.noConfusion h)

/-- The first output can even be chosen with full knowledge of p.
There is no clock input to the later positive rule. -/
theorem impossible {r : State → State → Bool} (m : Positive r) (g : Bool → Bool) :
    ¬ Covers (lagOne r g) := by
  intro ok
  have pulse (p : Bool) (n : Nat) :
      lagOne r g p (n+3) = r (twice (advance p n)) (twice (!(advance p n))) :=
    equal m (SpentSignal.spent _ _) (SpentSignal.spent p (n+1))
  have loop (p : Bool) (n : Nat) : lagOne r g p (n+6) = lagOne r g p (n+4) := by
    rw [pulse p (n+3),pulse p (n+1),advance,advance,advance]
    cases advance p n <;> rfl
  have both (p : Bool) := (AllReaders.cover (lagOne r g p 0) (lagOne r g p 1)
      (lagOne r g p 4) (lagOne r g p 5)).mp
    ⟨(afterFour (initial false false p p p p) (loop p)).mp
        (ok _ _ _ (initial false false p p p p)),
      (afterFour (initial false true p p p p) (loop p)).mp
        (ok _ _ _ (initial false true p p p p))⟩
  have low (p : Bool) : lagOne r g p 5 = true → lagOne r g p 1 = true := by
    rw [pulse p 2]
    have a : Below (twice (!p)) (struck p 1) :=
      fun i e => ((strikes p).1 i).trans ((under _).2 i e)
    cases p <;> exact m _ _ _ _ (under _).1 a
  have no (p : Bool) : lagOne r g p 0 = false := by
    have e := low p
    rw [(both p).2.2,(both p).1] at e
    revert e
    cases lagOne r g p 0 <;> decide
  have l := (both false).2.1
  have u := (both true).2.2
  rw [pulse false 1,no] at l
  rw [pulse true 2,no] at u
  exact Bool.noConfusion (u.symm.trans l)

def shifted (p : Bool) : Nat → Bool
  | 0 => false
  | 1 => false
  | n+2 => struck p n (-1)
def lagTwo (p : Bool) : Cue := fun n => struck p n 1 || shifted p n

theorem delayed (p : Bool) (n : Nat) :
    lagTwo p n = SpentSignal.cue Bool.not p n := by
  have q := SpentSignal.ordinary Bool.not p
  match n with
  | 0 => rw [q.1]; cases p <;> rfl
  | 1 => rw [q.2.1]; cases p <;> rfl
  | n+2 =>
    rw [q.2.2]
    change (fromLine p (n+2) || struck p n (-1)) = _
    rw [(fades p).2.2]
    match n with
    | 0 | 1 => cases p <;> rfl
    | k+2 =>
      rw [SpentSignal.spent p k (-1),advance,advance]
      cases advance p k <;> rfl

/-- The final passing lamp votes at an already occupied site. -/
theorem redundant (p : Bool) :
    ThroughVote.second 2 p (PairRelay.address (!p) + 2) = true := by
  cases p <;> rfl

private theorem trackPhase (p : Bool) :
    Same (ThroughVote.second 2 p)
      (if p then TwoDrops.pair 1 4 else TwoDrops.pair 2 3) := by
  cases p <;> exact checked rfl (fun _ => rfl)

def trackPair (p : Bool) := if p then TwoDrops.pair 1 4 else TwoDrops.pair 2 3

theorem passive (p : Bool) (n : Nat) :
    Same (ThroughVote.track 2 p (n+2)).line (trackPair (advance p n)) := by
  have s (b : Bool) : Same (step (trackPair b)) (trackPair (!b)) := by
    cases b <;> exact checked rfl (fun _ => rfl)
  have all : Same (step (ThroughVote.second 2 p)) (ThroughVote.third 2 p) := by
    apply Same.step
    intro i
    dsimp only
    by_cases e : i = PairRelay.address (!p)+2
    · rw [e,redundant]
      rfl
    · rw [decide_eq_false e]
      cases ThroughVote.second 2 p i <;> rfl
  match n with
  | 0 => exact (ThroughVote.two 2 p).2.trans (trackPhase p)
  | n+1 =>
    apply (ThroughVote.free 2 p n).trans
    induction n with
    | zero => exact all.symm.trans ((trackPhase p).step.trans (s _))
    | succ n ih => exact ih.step.trans (s _)

theorem same (p : Bool) (t : Nat) :
    ThroughVote.cue 2 2 p t = SpentSignal.cue Bool.not p t := by
  have q := SpentSignal.ordinary Bool.not p
  match t with
  | 0 => exact (ThroughVote.firstTwo 2 2 p).1.trans q.1.symm
  | 1 => exact (ThroughVote.firstTwo 2 2 p).2.trans q.2.1.symm
  | n+2 =>
    rw [q.2.2]
    change (fromLine p (n+2) || (ThroughVote.track 2 p (n+2)).line 2) = _
    rw [(fades p).2.2 n,passive p n 2]
    cases advance p n <;> rfl

/-- Three physically different ways to generate the signal reproduce
the same routed work, gates and four path lines at every time. -/
theorem replay (u : Device) (p : Bool) (t : Nat) :
    let ref := Restart.run u (SpentSignal.cue Bool.not p) t
    Restart.run u (lagTwo p) t = ref ∧
    Restart.run u (PairRelay.signal (-1) 1 1 p) t = ref ∧
    Restart.run u (ThroughVote.cue 2 2 p) t = ref := by
  have transfer (c : Cue) (e : ∀ j, c j = SpentSignal.cue Bool.not p j) :
      Restart.run u c t = Restart.run u (SpentSignal.cue Bool.not p) t := by
    induction t with
    | zero => rfl
    | succ n ih => rw [Restart.run,Restart.run,ih,e]
  exact ⟨transfer _ (delayed p),RelayGeometry.sameWork _ _ _,transfer _ (same p)⟩

theorem enough : Covers lagTwo := by
  intro u b p h
  have a := (FixedStations.exact 2 2).mpr (by unfold FixedStations.Fits; decide) u b p h
  obtain ⟨t,e⟩ := a
  refine ⟨t,fun j ge => ?_⟩
  unfold onAt
  rw [(replay u p j).1,← (replay u p j).2.2]
  exact e _ ge

#print axioms impossible
#print axioms delayed
#print axioms redundant
#print axioms passive
#print axioms same
#print axioms replay
#print axioms enough

end ReadingDelay
