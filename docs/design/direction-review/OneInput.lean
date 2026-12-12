import CueSource

/-!
One input to an eight-state cue source.

The exchange is the only external input. It is announced *after* the
current output and changes only the transition into the following tick.
The two fixed machines have the same states, initial state, ordinary
transition and readout. Their responses do not see the side or date.
Only the source's independence is relaxed. No changes to the device,
the intervention, its bill, or the original retry rule.
-/

namespace OneInput
open EncounterTrace (advance)
open LocalPeriod (History)
open WornPaths TwoPassages Restart TrialTimes SharedCue SwitchCost AfterProbe

inductive Mode where
  | a | b | c | d | e | f | g | h

open Mode

def lamp : Mode → Bool
  | a => false
  | b => true
  | c => true
  | d => false
  | e => true
  | f => false
  | g => false
  | h => true

def nextMode : Mode → Mode
  | a => b
  | b => c
  | c => d
  | d => e
  | e => f
  | f => g
  | g => h
  | h => e

-- q is fixed by the manufacturer. Signal the event once, never its side.
def step (q : Bool) (m : Mode) (notice : Bool) : Mode :=
  if notice then (if q then f else h) else nextMode m

def drift (q : Bool) (m : Mode) (n : Nat) : Mode :=
  Nat.rec (motive := fun _ => Mode → Mode) (fun u => u)
    (fun _ previous u => previous (step q u false)) n m

-- The shared ordinary transition above applies at every quiet tick.
def idle (q : Bool) : History := fun n _ => lamp (drift q a n)

def following (q : Bool) (t : Nat) : History :=
  fun n _ => lamp (drift q (step q (drift q a t) true) n)

theorem quiet (m : Mode) (q : Bool) : step q m false = nextMode m := rfl

theorem indistinguishable (q r : Bool) : idle q = idle r := rfl

theorem shape (n : Nat) : idle false (4+n) 0 = ProbeLimit.wave true n := by
  rw [Nat.add_comm]
  change lamp (drift false e n) = _
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => rfl
          | succ k => exact ih k (Nat.lt_add_of_pos_right (by decide : 0 < 4))

theorem eligible (q : Bool) : ProbeLimit.Simple (idle q) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,4,true,shape⟩

theorem passiveBound (q : Bool) : CueSource.Bounded 8 (idle q) :=
  ⟨ProbeLimit.late (eligible q), CueSource.autonomous (r := 4) (p := true) shape⟩

-- At the first post-repair trial it has been eight ticks since the
-- exchange. The new cue received in the first silent tick has index 0.
theorem firstBit (q : Bool) (t k : Nat) :
    following q t (7+4*k) 0 = q := by
  induction k with
  | zero => cases q <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    change lamp (drift q (if q then f else h) (7+4*k+4)) = _
    cases q <;> exact ih

theorem secondBit (q : Bool) (t : Nat) : following q t 8 0 = !q := by
  cases q <;> rfl

theorem fails (q : Bool) (t : Nat) :
    ¬ ∃ i, Matches q (signal (following q t) 7) (trial q (signal (following q t) 7) i) := by
  let w := signal (following q t) 7
  have bits (k : Nat) : w (4*k) = q := firstBit q t k
  have dates (i : Nat) : trial q w i = 4*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [trial,jump,ih,bits,if_pos (beq_iff_eq.mpr rfl),Nat.mul_succ]
  change ¬ ∃ i, Matches q w (trial q w i)
  rintro ⟨i,u⟩
  rw [dates] at u
  have bad := (bits i).symm.trans u.1
  cases q <;> contradiction

def Works (u : Device) (q : Bool) (t : Nat) (p : Bool) : Prop :=
  let w := signal (idle q) 0
  let v := run u w t
  let y := RouteMemory.exchanged v p (w t)
  y ≠ GateRepair.tick v (w t) ∧ Settles y (signal (following q t) 0)

variable {u : Device}

-- Right start. The pre-intervention run has both roads fully worn by 4.
theorem exact (init : Ready u true) (q : Bool) (j : Nat) (p : Bool) :
    Works u q (j+4) p ↔ p = advance true (j+4) ∧ q ≠ p := by
  let w := signal (idle q) 0
  let t := j+4
  let v := run u w t
  let y := RouteMemory.exchanged v p (w t)
  have g : Matches true w 0 := ⟨rfl,rfl⟩
  have ab : SetBoth v (advance true t) ∧ lost v = 7 := by
    have k := delayed (u := u) (c := w) (t := 0) init g (j+2)
    dsimp only at k
    rw [Nat.add_comm j 2,← Nat.add_assoc,Nat.add_comm (0+2+2) j] at k
    have r : SetBoth v (advance true (2+j)) ∧ lost v = 7 := k
    have z := phase init r.1
    exact ⟨z ▸ r.1, r.2⟩
  have back (z : SetBoth v p) :
      Ready (run y (signal (following q t) 0) 7) p := by
    have k := (cost z (w t) (signal (following q t) 0)).1
    rw [ab.2,show advance p (7+1) = p from advanceEven p 4] at k
    exact k
  change (y ≠ GateRepair.tick v (w t) ∧ Settles y (signal (following q t) 0)) ↔ _
  constructor
  · rintro ⟨a,z⟩
    have k := (effect init w t p (w t)).mp a
    refine ⟨phase init k,?_⟩
    intro eq
    subst q
    exact fails p t ((TrialTimes.exact (back k) _).mp (later 0 7 z))
  · rintro ⟨hp,diff⟩
    have k : SetBoth v p := hp.symm ▸ ab.1
    refine ⟨(effect init w t p (w t)).mpr k, success (back k) ?_⟩
    change following q t 7 0 = !p ∧ following q t 8 0 = p
    have eq : q = !p := by cases q <;> cases p <;> first | rfl | contradiction
    rw [secondBit, show following q t 7 0 = q from firstBit q t 0,eq,Bool.not_not]
    exact ⟨rfl,rfl⟩

-- The two admissible actions here are consecutive opportunities.
-- No upper bound on the waiting time is needed in the negative result.
theorem oneBit (init : Ready u true) (q : Bool) (j : Nat) :
    Works u q (j+4) (advance true (j+4)) ∨
    Works u q (j+1+4) (advance true (j+1+4)) := by
  by_cases e : q = advance true (j+4)
  · apply Or.inr
    refine (exact init q (j+1) _).mpr ⟨rfl,?_⟩
    change q ≠ !(advance true (j+4))
    rw [← e]
    cases q <;> decide
  · exact Or.inl ((exact init q j _).mpr ⟨rfl,e⟩)

-- With a truthful indication of the reset rule, delay by at most one
-- tick beyond the first permitted date. The active side is public.
def offset (q : Bool) (j : Nat) :=
  if advance true (j+4) = q then j+1 else j

theorem informed (init : Ready u true) (q : Bool) (j : Nat) :
    let t := offset q j + 4
    Works u q t (advance true t) := by
  dsimp only
  apply (exact init _ _ _).mpr
  refine ⟨rfl,?_⟩
  unfold offset
  split
  · rename_i h
    change q ≠ !(advance true (j+4))
    rw [h]
    cases q <;> decide
  · rename_i h
    exact fun z => h z.symm

theorem noCommon (init : Ready u true) (j : Nat) (p : Bool) :
    ¬ (Works u false (j+4) p ∧ Works u true (j+4) p) := by
  rintro ⟨a,b⟩
  have c := ((exact init _ _ _).mp a).2
  have d := ((exact init _ _ _).mp b).2
  cases p
  · exact c rfl
  · exact d rfl

-- Even a selector given the entire no-action output cannot succeed on
-- both. A selector returns the offset past the first permitted tick 4.
theorem noSelector (init : Ready u true) (choose : Cue → Nat × Bool) :
    ¬ ∀ q, let a := choose (signal (idle q) 0)
           Works u q (a.1+4) a.2 := by
  intro w
  exact noCommon init (choose (signal (idle false) 0)).1
    (choose (signal (idle false) 0)).2 ⟨w false, w true⟩

theorem inhabited : ∃ u : Device, Ready u true :=
  ⟨_,WornPaths.initial false true false false false false⟩

/-- Change just the notification in the existing first screen of
when-to-test. The original controller acts before the source receives
the notification. Cutting this input restores the original prediction. -/
theorem cut (init : Ready u true) (q : Bool) :
    CueSource.waitFor 8 u (idle q) 18 18 true ∧
    Probe (idle q) u 18 true ∧ (Works u q 18 true ↔ q = false) := by
  have source := passiveBound q
  let w := signal (idle q) 0
  have g : Matches true w 0 := ⟨rfl,rfl⟩
  have seen : SetBoth (run u w 16) true :=
    (delayed (u := u) (c := w) (t := 0) init g 14).1
  have pick : ProbeChoice.candidate u (idle q) 18 18 = some true :=
    (ProbeChoice.criterion 16).mpr
      ⟨Nat.le_refl _,(visible init w 16 true).mpr seen,⟨rfl,rfl⟩⟩
  refine ⟨⟨(CueSource.sameTest source.2 u 18 18).trans pick,?_⟩,
    (ProbeChoice.works init pick).2,?_⟩
  · intro i l
    rw [CueSource.sameTest source.2]
    change ProbeChoice.candidate u (idle q) 18 i = none
    match i with
    | 0 | 1 => rfl
    | r+2 => rw [ProbeChoice.candidate,if_neg (Nat.not_le_of_lt l)]
  · apply Iff.trans (exact init q 14 true)
    change (true = true ∧ q ≠ true) ↔ q = false
    cases q <;> decide

#print axioms cut
#print axioms quiet
#print axioms indistinguishable
#print axioms shape
#print axioms eligible
#print axioms passiveBound
#print axioms firstBit
#print axioms secondBit
#print axioms fails
#print axioms exact
#print axioms oneBit
#print axioms informed
#print axioms noCommon
#print axioms noSelector
#print axioms inhabited
end OneInput
