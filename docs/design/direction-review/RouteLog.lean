import TwoPassages
import Dao.Core.FiniteLog

/-!
# A finite certificate and its exact failure under a single late break

Keep the very same device and the same readout. With a permanently
connected path reader, readiness after two passages decides infinite
operation, even with arbitrary future cues. With just one possible
future disconnection, even the complete past of every site, cue and
switch cannot certify continued operation. In that comparison the
cue line is fixed and both trials are identical until the break.
-/

namespace RouteLog

open WornPaths TwoPassages Dao.Core.FiniteLog

variable {u : Device} {b : Bool}

private theorem untold {a : Bool} {n : Option Bool} (h : Form u b a none n) (c : Bool) :
    advanceWith true u c = advanceWith false u c := by
  have d := direction h.2.1 c
  obtain ⟨x,y⟩ := outlets h.1
  unfold advanceWith
  change operate u (choose u.l c) (choose u.r c) = operate u c c
  cases b
  · change choose u.l c = c at d
    rw [d]
    have off : rightOn u = false := by rw [y]; cases a <;> rfl
    unfold operate
    rw [off]
    rfl
  · change choose u.r c = c at d
    rw [d]
    have off : leftOn u = false := by rw [x]; cases a <;> rfl
    unfold operate
    rw [off]
    rfl

/-- The intervention has no effect at all on the first two full states. -/
theorem sameStart (h : Form u b true none none) (c : Cue) :
    runWith true u c 1 = runWith false u c 1 ∧
    runWith true u c 2 = runWith false u c 2 := by
  have e := untold h (c 0)
  exact ⟨e,(untold (nextForm h (c 0)) (c 1)).trans
    (congrArg (fun t => advanceWith false t (c 1)) e)⟩

structure History where
  cue : Cue
  connected : Nat → Bool

def device (u : Device) (w : History) : Nat → Device
  | 0 => u
  | n+1 => advanceWith (w.connected n) (device u w n) (w.cue n)

def Continual (u : Device) (w : History) :=
  ∀ n, running (device u w n) = true

abbrev Page := Device × Bool × Bool
def page (u : Device) (w : History) (n : Nat) :=
  (device u w n,w.cue n,w.connected n)

def past (u : Device) : Nat → History → List Page
  | 0,w => [page u w 0]
  | n+1,w => page u w (n+1) :: past u n w

def intact (w : History) := ∀ t, w.connected t = true

private theorem intactRun {w : History} (h : intact w) (u : Device) (n : Nat) :
    device u w n = runWith true u w.cue n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [device,h _,ih,runWith]

theorem certificate (h : Form u b true none none) :
    ExactPrefixCert (past u) intact (Continual u) 2 := by
  let read : List Page → Prop
    | [] => False
    | z :: _ => running z.1 = true
  refine ⟨read,fun w ok => ?_⟩
  change Continual u w ↔ running (device u w 2) = true
  rw [intactRun ok]
  constructor
  · intro e
    rw [← intactRun ok]
    exact e 2
  · intro hi n
    rw [intactRun ok]
    exact (criterion h _).mpr ((two h _).mp hi) n

def clean : History := ⟨fromLine true,fun _ => true⟩
def blink (j : Nat) : History := ⟨fromLine true,fun t => if t = j then false else true⟩
def vulnerable (w : History) := w = clean ∨ ∃ j, w = blink j

private theorem beforeBlink (u : Device) {t j : Nat} (e : t ≤ j) :
    device u (blink j) t = device u clean t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [device,device,ih (Nat.le_of_succ_le e)]
    have off : (blink j).connected t = true := if_neg (Nat.ne_of_lt e)
    rw [off]
    rfl

theorem identical (u : Device) {t j : Nat} (e : t < j) :
    past u t clean = past u t (blink j) := by
  have same (n : Nat) (k : n < j) : page u clean n = page u (blink j) n := by
    unfold page
    rw [beforeBlink u (Nat.le_of_lt k),show (blink j).connected n = true from
      if_neg (Nat.ne_of_lt k)]
    rfl
  induction t with
  | zero => rw [past,past,same 0 e]
  | succ t ih =>
    rw [past,past,same _ e,ih (Nat.lt_of_succ_lt e)]

private theorem even (h : Form u false true none none) (k : Nat) :
    SetBoth (device u clean (2 + (k+k))) false := by
  rw [intactRun (w := clean) (fun _ => rfl)]
  induction k with
  | zero => exact formed h ⟨rfl,rfl⟩
  | succ k ih =>
    rw [show 2+(k+1+(k+1)) = 2+(k+k)+1+1 by
      change 2+(k.succ+k).succ = _
      rw [Nat.succ_add k k]
      rfl]
    exact stable (stable ih _) _

theorem stops (h : Form u false true none none) (k : Nat) :
    let j := 2+(k+k)
    running (device u (blink j) (j+1)) = false := by
  intro j
  rw [device,beforeBlink u (Nat.le_refl j)]
  have mask : (blink j).connected j = false := if_pos rfl
  have dark : (blink j).cue j = false := by
    change fromLine true (2+(k+k)) = _
    rw [Nat.add_comm]
    exact (fades true).2.2 _
  rw [mask,dark]
  exact reads (withoutRead (even h k).1 false)

theorem split (h : Form u false true none none) (T : Nat) :
    PrefixSplit (past u) vulnerable (Continual u) T := by
  let j := 2+(T+T)
  refine ⟨clean,blink j,Or.inl rfl,Or.inr ⟨j,rfl⟩,identical u (Nat.lt_of_le_of_lt (Nat.le_add_right T T)
      (by unfold j; rw [Nat.add_comm 2]; exact Nat.lt_add_of_pos_right (Nat.succ_pos 1))),?_,?_⟩
  · intro n
    rw [intactRun (w := clean) (fun _ => rfl)]
    exact (criterion h _).mpr ⟨rfl,rfl⟩ n
  · intro hey
    exact Bool.noConfusion ((stops h T).symm.trans (hey (j+1)))

theorem cannot (h : Form u false true none none) (T : Nat) :
    ¬ ExactPrefixCert (past u) vulnerable (Continual u) T :=
  (neverCertified (split h) T).2

#print axioms sameStart
#print axioms certificate
#print axioms identical
#print axioms stops
#print axioms split
#print axioms cannot

end RouteLog
