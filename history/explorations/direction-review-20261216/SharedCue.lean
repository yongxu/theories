import LocalPeriod
import TrialTimes

/-!
# Can the same independent source start a second batch?

Time on the source is absolute. Each launch gets a ready device, possibly
in either work phase. The source is not restarted, cannot see that phase,
and supplies exactly the central bit. The repairs are still GateRepair.tick.
-/

namespace SharedCue

open Dao.Core.LocalRegeneration LocalPeriod WornPaths TwoPassages Restart TrialTimes

def signal (x : History) (s : Nat) : Cue := fun t => x (s+t) 0

/-- d bounds the absolute START of a matching pair. Its second bit
comes at most at d+1. The two runs need not succeed at the same time. -/
def Both (x : History) (s d : Nat) :=
  ∀ b, ∃ i, s + trial b (signal x s) i ≤ d ∧
    Matches b (signal x s) (trial b (signal x s) i)

/-- An actual statement about the two possible runs, including failed
trials and their repairs. In the reverse direction just one real ready
device per phase suffices. -/
theorem operational (x : History) (s : Nat) :
    (∃ d, Both x s d) ↔ ∀ b u, Ready u b → Settles u (signal x s) := by
  constructor
  · rintro ⟨d,h⟩ b u init
    obtain ⟨i,_,e⟩ := h b
    exact (TrialTimes.exact init _).mpr ⟨i,e⟩
  · intro h
    have starts (b : Bool) := (TrialTimes.exact (initial false b false false false false)
      (signal x s)).mp (h _ _ (initial false b false false false false))
    obtain ⟨i,p⟩ := starts false
    obtain ⟨j,q⟩ := starts true
    refine ⟨(s + trial false (signal x s) i) + (s + trial true (signal x s) j), ?_⟩
    intro b
    cases b
    · exact ⟨i,Nat.le_add_right _ _,p⟩
    · exact ⟨j,Nat.le_add_left _ _,q⟩

theorem gap {a b : Nat} (h : a ≤ b) : ∃ k, b = a+k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨k+1,rfl⟩

theorem evenStart (b : Bool) (c : Cue) (i : Nat) :
    ∃ k, trial b c i = 2*k := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨k,e⟩ := ih
    rw [trial,jump,e]
    by_cases m : (c (2*k) == b) = true
    · rw [if_pos m]
      exact ⟨k+2,(Nat.mul_add 2 k 2).symm⟩
    · rw [if_neg m]
      exact ⟨k+3,(Nat.mul_add 2 k 3).symm⟩

private theorem mono (x : History) {a b : Nat} (h : a ≤ b) :
    changes x a ≤ changes x b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

open EncounterTrace (advance)

theorem advanceEven (b : Bool) (n : Nat) : advance b (2*n) = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change (!(!advance b (2*n))) = b
    rw [ih]; cases b <;> rfl

/-- Mismatch against the same alternating reference, even when
the observer picks a new starting time of the opposite parity. -/
private def mismatch (x : History) (i : Nat) (d : Bool) :=
  (x i 0 != !d).toNat + (x (i+1) 0 != d).toNat

theorem switchCost {x : History} {i : Nat} {b : Bool} (k : Nat)
    (a : Good b (x i 0) (x (i+1) 0))
    (e : Good (!advance b k) (x (i+k) 0) (x (i+k+1) 0)) :
    changes x i + 2 ≤ changes x (i+k) := by
  have path (n : Nat) :
      changes x i + mismatch x (i+n) (advance b n) ≤ changes x (i+n) := by
    induction n with
    | zero =>
      unfold mismatch
      rw [Nat.add_zero,advance,a.1,a.2]
      cases b <;> exact Nat.le_refl _
    | succ n ih =>
      have tri (t : Nat) (p : Bool) :
          mismatch x (t+1) (!p) ≤ mismatch x t p + changed (x t) (x (t+2)) := by
        unfold mismatch changed
        cases x t 0 <;> cases x (t+1) 0 <;> cases x (t+2) 0 <;> cases p <;> decide
      rw [Nat.add_succ,advance,changes]
      apply Nat.le_trans (Nat.add_le_add_left (tri _ _) _)
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right ih _
  have last : mismatch x (i+k) (advance b k) = 2 := by
    unfold mismatch
    rw [e.1,e.2]
    cases advance b k <;> rfl
  exact last ▸ path k

private theorem twoChanges {x : History} {s d : Nat} (w : Both x s d) :
    changes x s + 2 ≤ changes x d := by
  have pick (b : Bool) : ∃ k, s+2*k ≤ d ∧ Good b (x (s+2*k) 0) (x (s+2*k+1) 0) := by
    obtain ⟨i,le,good⟩ := w b
    obtain ⟨k,e⟩ := evenStart b (signal x s) i
    rw [e] at le good
    exact ⟨k,le,good⟩
  have ordered (p q : Nat) (le : p ≤ q) (hi : s+2*q ≤ d) (b : Bool)
      (a : Good b (x (s+2*p) 0) (x (s+2*p+1) 0))
      (e : Good (!b) (x (s+2*q) 0) (x (s+2*q+1) 0)) : changes x s + 2 ≤ changes x d := by
    apply Nat.le_trans _ (mono x hi)
    apply Nat.le_trans (Nat.add_le_add_right (mono x (Nat.le_add_right s (2*p))) _)
    obtain ⟨r,rfl⟩ := gap le
    rw [Nat.mul_add,← Nat.add_assoc] at e ⊢
    apply switchCost (2*r) a
    rw [advanceEven]
    exact e
  obtain ⟨i,li,a⟩ := pick false
  obtain ⟨j,lj,c⟩ := pick true
  cases Nat.le_total i j with
  | inl p => exact ordered i j p lj false a c
  | inr p => exact ordered j i p li true c a

/-- Non-overlapping batches are included. Even letting the last pair
of one batch double as the first of the next does not evade the bound. -/
inductive Batches (x : History) : Nat → Nat → Prop
  | empty : Batches x 0 0
  | add {k a s d} : Batches x k a → a ≤ s → Both x s d → Batches x (k+1) d

theorem demand {x : History} {k d : Nat} (h : Batches x k d) :
    2*k ≤ changes x d := by
  induction h with
  | empty => exact Nat.le_refl _
  | add _ le w ih =>
    rw [Nat.mul_succ]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans ih (mono x le)) 2) (twoChanges w)

theorem budget {x : History} {k d : Nat} (h : Batches x k d) :
    2*k ≤ 3 + 4 * faults x (d+1) :=
  Nat.le_trans (demand h) (bound x d)

/-- No single shared raw bit, even started from an arbitrary infinite
configuration, can provide two separated guarantees with these nine
updates intact. -/
theorem onceOnly {x : History} {a b c d : Nat}
    (clean : ∀ t, valid (x t) (x (t+1)) = true)
    (one : Both x a b) (nextBatch : b ≤ c) (two : Both x c d) : False := by
  have four : 4 ≤ changes x d :=
    demand (.add (.add .empty (Nat.zero_le a) one) nextBatch two)
  exact (show ¬4 ≤ 3 by decide) (Nat.le_trans four (three x clean d))

/-- The bound of one batch is attained without even an exterior drive.
For one phase the first attempt works. For the other it fails and the
device uses its own four-tick repair. -/
theorem once : Both (evolve (sites [0,5,6,7])) 0 4 := by
  intro b
  cases b
  · exact ⟨0, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, by decide +kernel, by decide +kernel⟩

#print axioms operational
#print axioms demand
#print axioms budget
#print axioms onceOnly
#print axioms once

/-! A wider independent readout. Values off the output site are
irrelevant to the retry protocol. No assumption that the output itself
obeys the update law is made. -/

def readout (v : State) (is : List Int) (f : List Bool → Bool) : History :=
  fun t _ => f (is.map (evolve v t))

private def total (v : State) (n : Nat) : List Int → Nat
  | [] => 0
  | i::is => changes (fun t => around i (evolve v t)) n + total v n is

private theorem cancel {n a b : Nat} (h : n + a = n + b) : a = b := by
  induction n with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem sumStep (v : State) (is : List Int) (n : Nat) :
    total v n is ≤ total v (n+1) is ∧
    (total v n is = total v (n+1) is → is.map (evolve v n) = is.map (evolve v (n+2))) := by
  induction is with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons i is ih =>
    rw [total,total,changes]
    refine ⟨Nat.add_le_add (Nat.le_add_right _ _) ih.1, ?_⟩
    intro e
    rw [Nat.add_assoc] at e
    have same := cancel e
    change total v n is = (if evolve v n i == evolve v (n+2) i then 0 else 1)
      + total v (n+1) is at same
    by_cases h : evolve v n i = evolve v (n+2) i
    · rw [if_pos (beq_iff_eq.mpr h),Nat.zero_add] at same
      rw [List.map_cons,List.map_cons,h,ih.2 same]
    · rw [if_neg (fun w => h (beq_iff_eq.mp w)),Nat.succ_add,Nat.zero_add] at same
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_le ih.1) same)

theorem windowChanges (v : State) (is : List Int) (f : List Bool → Bool) (d : Nat) :
    changes (readout v is f) d ≤ 3*is.length := by
  have count (n : Nat) : changes (readout v is f) n ≤ total v n is := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have e := sumStep v is n
      rw [changes]
      apply Nat.le_trans (Nat.add_le_add_right ih _)
      cases Nat.eq_or_lt_of_le e.1 with
      | inl k =>
        unfold changed readout
        rw [e.2 k]
        cases f (is.map (evolve v (n+2))) <;> exact e.1
      | inr k =>
        apply Nat.le_trans _ k
        refine Nat.add_le_add_left (m := 1) ?_ _
        unfold changed
        cases readout v is f n 0 <;> cases readout v is f (n+2) 0 <;> decide
  have cap (js : List Int) : total v d js ≤ 3*js.length := by
    induction js with
    | nil => exact Nat.le_refl _
    | cons i js ih =>
      rw [total,List.length_cons,Nat.mul_succ,Nat.add_comm (3*js.length)]
      exact Nat.add_le_add (LocalPeriod.unforced v i d) ih
  exact Nat.le_trans (count d) (cap is)

theorem window {v : State} {is : List Int} {f : List Bool → Bool} {k d : Nat}
    (h : Batches (readout v is f) k d) : 2*k ≤ 3*is.length :=
  Nat.le_trans (demand h) (windowChanges _ _ _ _)

#print axioms switchCost
#print axioms windowChanges
#print axioms window

/-! The SAME pulse that refutes the radius-four bound can supply this
guarantee for every launch time. The driver beyond four is external. -/

private def Works (c : Cue) (b : Bool) :=
  ∃ i, trial b c i ≤ 18 ∧ Matches b c (trial b c i)

private theorem copy {c e : Cue} (same : ∀ k, c k = e k) {b : Bool}
    (w : Works c b) : Works e b := by
  have eq (i : Nat) : trial b c i = trial b e i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [trial,trial,ih,jump,jump,same]
  obtain ⟨i,h,x,y⟩ := w
  refine ⟨i,?_,?_⟩
  · rw [← eq]; exact h
  · unfold Matches Good
    rw [← eq,← same,← same]
    exact ⟨x,y⟩

private theorem table (s : Nat) (h : s < 5) : ∀ b, Works (signal LocalPeriod.pulse s) b := by
  have test (a i j : Nat)
      (e : (trial false (signal LocalPeriod.pulse a) i ≤ 18 ∧ Matches false
        (signal LocalPeriod.pulse a) (trial false (signal LocalPeriod.pulse a) i)) ∧
        (trial true (signal LocalPeriod.pulse a) j ≤ 18 ∧ Matches true
        (signal LocalPeriod.pulse a) (trial true (signal LocalPeriod.pulse a) j))) :
      ∀ b, Works (signal LocalPeriod.pulse a) b := by
    intro b
    cases b
    · exact ⟨i,e.1⟩
    · exact ⟨j,e.2⟩
  match s with
  | 0 => exact test 0 1 3 (by decide +kernel)
  | 1 => exact test 1 2 2 (by decide +kernel)
  | 2 => exact test 2 3 1 (by decide +kernel)
  | 3 => exact test 3 4 0 (by decide +kernel)
  | 4 => exact test 4 0 1 (by decide +kernel)
  | k+5 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 k) h)

private theorem five (s : Nat) (b : Bool) : Works (signal LocalPeriod.pulse s) b := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    cases Nat.lt_or_ge s 5 with
    | inl h => exact table s h b
    | inr h =>
      obtain ⟨k,rfl⟩ := gap h
      apply copy (c := signal LocalPeriod.pulse k) _ (ih k (Nat.lt_add_of_pos_left (by decide)))
      intro i
      unfold signal
      rw [Nat.add_comm 5 k, Nat.add_right_comm k 5 i, fivePeriod]

theorem driven (s : Nat) : Both LocalPeriod.pulse s (s+18) := by
  intro b
  obtain ⟨i,h,z⟩ := five s b
  exact ⟨i,Nat.add_le_add_left h _,z⟩

#print axioms driven

/-! Can the recorded success distinguish a read path from fixed wiring?
At an active transfer the unused switch may point anywhere. -/

def fixed (u : Device) : Nat → Device
  | 0 => u
  | n+1 => operate (fixed u n) true false

variable {u : Device} {b : Bool}

theorem always (h : Frame u b true) (n : Nat) :
    ∃ p, Frame (fixed u n) p true := by
  induction n with
  | zero => exact ⟨b,h⟩
  | succ n ih =>
    obtain ⟨p,f⟩ := ih
    refine ⟨!p,?_⟩
    cases p <;> exact WornPaths.shift f true false

private theorem only (h : Frame u b true) (i j : Bool)
    (yes : running (operate u i j) = true) :
    operate u i j = operate u true false := by
  have k := reads (WornPaths.shift h i j)
  rw [yes] at k
  unfold operate
  rw [(outlets h).1,(outlets h).2]
  cases b <;> cases i <;> cases j <;> first | rfl | exact False.elim (Bool.noConfusion k)

/-- Equality of all device fields, not only of the running lamp. The
comparison keeps all wear and transfers, changing only the routing rule. -/
theorem sameRun (h : Ready u b) (c : Cue) :
    (∀ n, runWith true u c n = fixed u n) ↔ FitsFirst b c := by
  apply Iff.trans _ (criterion h c)
  constructor
  · intro same n
    obtain ⟨_,f⟩ := always h.1 n
    unfold active
    rw [same]
    exact reads f
  · intro yes n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨p,f⟩ := always h.1 n
      have now := yes (n+1)
      unfold active at now
      rw [runWith,ih] at now
      rw [runWith,ih,fixed]
      exact only f _ _ now

#print axioms always
#print axioms sameRun

private theorem fullGates {v : Device} (h : running v = true) :
    FixedContact.any v.gates = true := by
  unfold running leftOn rightOn at h
  unfold FixedContact.any
  cases p : v.gates.1 <;> cases q : v.gates.2 <;>
    first | rfl | (rw [p,q] at h; exact False.elim (Bool.noConfusion h))

/-- Use the actual device with its repair branch enabled. A failed
attempt, even one that is later repaired, cannot match this history. -/
theorem sameWithRepair (h : Ready u b) (c : Cue) :
    (∀ n, Restart.run u c n = fixed u n) ↔ FitsFirst b c := by
  constructor
  · intro eq
    apply (sameRun h c).mp
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_,v⟩ := always h.1 n
      have e := eq (n+1)
      rw [Restart.run,eq n,GateRepair.tick,if_pos (fullGates (reads v))] at e
      rw [runWith,ih]
      exact e
  · intro fits n
    have eq := (sameRun h c).mpr fits
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_,v⟩ := always h.1 n
      rw [Restart.run,ih,GateRepair.tick,if_pos (fullGates (reads v)),← eq n]
      exact eq (n+1)

#print axioms sameWithRepair

end SharedCue
