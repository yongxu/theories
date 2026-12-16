import SingleGap
import FocusHandoff

/-!
# How many separate histories must be kept for the next reader?

Precommit one probe per reset copy. The identity of a missing
record is known. The surviving records are exact. The question is the
identity of the mechanism shared across copies. No coin independence
assumption is needed for worst-case erasures.
-/

namespace LostRecords

open GapProbe ProbeReport AdaptiveTrials WornPaths Restart FocusHandoff
open Method

abbrev Batch := List Probe
def kept (u : Device) (ps : Batch) (m : Method) (i : Fin ps.length) :=
  ask u (ps.get i) m
def readable (u : Device) (ps : Batch) (k : Nat) :=
  Exact (fun _ => ()) (kept u ps) (fun m (_ : Unit) => m) k
def dist (u : Device) (ps : Batch) (m n : Method) := distance (kept u ps m) (kept u ps n)
def within (T : Nat) (ps : Batch) := ∀ p ∈ ps, Allowed T p
def possible (u : Device) (T k N : Nat) :=
  ∃ ps : Batch, within T ps ∧ ps.length ≤ N ∧ readable u ps k

variable {u : Device} {ps : Batch} {T k : Nat}

theorem criterion (u : Device) (ps : Batch) (k : Nat) :
    readable u ps k ↔ ∀ m n, m ≠ n → k+1 ≤ dist u ps m n := by
  apply (handoffIff _ _ _ _).trans
  exact ⟨fun h m n e => h m n rfl () e,fun h m n _ _ e => h m n e⟩

def gap (r : Four) (m n : Method) := if get r m = get r n then 0 else 1

theorem cons (u : Device) (x : Probe) (ps : Batch) (m n : Method) :
    dist u (x::ps) m n =
      gap (column u x.1 x.2) m n + dist u ps m n := by
  have e (a : Method) : get (column u x.1 x.2) a = ask u x a := by cases a <;> rfl
  unfold gap
  rw [e,e]
  change (if ask u x m = ask u x n then false else true).toNat + dist u ps m n = _
  split <;> rfl

private theorem shortCol {r : Four} (e : Early r) :
    gap r reverse delay + gap r reverse hold + gap r hold pass ≤ 1 := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem squareCol (r : Four) (e : r.1 = r.2.2.1 ∨ r.2.2.1 = r.2.2.2) :
    gap r reverse delay + gap r delay pass + gap r pass hold + gap r hold reverse ≤ 2 := by
  rcases r with ⟨x,y,z,w⟩
  revert e
  cases x <;> cases y <;> cases z <;> cases w <;> decide

private theorem beforeFive (h : Ready u false) (w : within T ps) (early : T < 5) :
    dist u ps reverse delay = 0 := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    have v := w x List.mem_cons_self
    have same (m : Method) : get (column u x.1 x.2) m = decide (x.2 = 0 ∨ x.2 = 4) := by
      have q := noInfo h v.1 m (Nat.lt_of_le_of_lt v.2 early)
      cases m <;> exact q
    rw [cons,ih (fun y d => w y (List.mem_cons_of_mem _ d))]
    unfold gap
    rw [same,same,if_pos rfl]

private theorem path (h : Ready u false) (w : within T ps) (le : T ≤ 8) :
    dist u ps reverse delay + dist u ps reverse hold + dist u ps hold pass ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons x ps ih =>
    have v := w x List.mem_cons_self
    have e := shortCol (early h v.1 (Nat.le_trans v.2 le))
    have d := ih (fun y a => w y (List.mem_cons_of_mem _ a))
    rw [cons,cons,cons,List.length_cons]
    omega

private theorem square (h : Ready u false) (w : within T ps) :
    dist u ps reverse delay + dist u ps delay pass +
    dist u ps pass hold + dist u ps hold reverse ≤ 2*ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons x ps ih =>
    have v := w x List.mem_cons_self
    have e := squareCol _ (SingleGap.neverThird h v.1 x.2)
    have d := ih (fun y a => w y (List.mem_cons_of_mem _ a))
    rw [cons,cons,cons,cons,List.length_cons]
    omega

theorem necessary (h : Ready u false) (w : within T ps) (ok : readable u ps k) :
    5 ≤ T ∧ 2*(k+1) ≤ ps.length ∧ (T ≤ 8 → 3*(k+1) ≤ ps.length) := by
  have d := (criterion _ _ _).mp ok
  have rd := d reverse delay (by decide)
  have dp := d delay pass (by decide)
  have ph := d pass hold (by decide)
  have hr := d hold reverse (by decide)
  have rh := d reverse hold (by decide)
  have hp := d hold pass (by decide)
  refine ⟨?_,?_,?_⟩
  · by_cases e : T < 5
    · have := beforeFive h w e
      omega
    · omega
  · have := square h w
    omega
  · intro le
    have := path h w le
    omega

def earlyBatch : Batch := [(2,5),(3,5),(4,5)]
def lateBatch : Batch := [(2,5),(5,9)]

private theorem split (h : Ready u false) (m n : Method) (ne : m ≠ n) :
    1 ≤ dist u earlyBatch m n ∧ 1 ≤ dist u lateBatch m n := by
  obtain ⟨a,b,c,d⟩ := probes h
  unfold earlyBatch lateBatch
  simp only [cons,a,b,c,d]
  have empty : dist u [] m n = 0 := rfl
  rw [empty]
  revert ne
  cases m <;> cases n <;> decide

def times (ps : Batch) : Nat → Batch
  | 0 => []
  | n+1 => ps ++ times ps n

private theorem together (xs ys : Batch) (u : Device) (m n : Method) :
    dist u (xs++ys) m n = dist u xs m n + dist u ys m n := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append,cons,cons,ih,Nat.add_assoc]

private theorem copies (w : within T ps)
    (d : ∀ m n, m ≠ n → 1 ≤ dist u ps m n) (k : Nat) :
    within T (times ps (k+1)) ∧ (times ps (k+1)).length = ps.length*(k+1) ∧
    readable u (times ps (k+1)) k := by
  have all (a : Nat) : within T (times ps a) ∧
      (times ps a).length = ps.length*a ∧ ∀ m n, m ≠ n → a ≤ dist u (times ps a) m n := by
    induction a with
    | zero => exact ⟨fun _ bad => False.elim (List.not_mem_nil bad),rfl,fun _ _ _ => Nat.zero_le _⟩
    | succ a ih =>
      rw [times]
      refine ⟨fun p v => (List.mem_append.mp v).elim (w p) (ih.1 p),?_,?_⟩
      · rw [List.length_append,ih.2.1,Nat.mul_succ,Nat.add_comm]
      · intro m n e
        rw [together]
        have := d m n e
        have := ih.2.2 m n e
        omega
  have v := all (k+1)
  exact ⟨v.1,v.2.1,(criterion _ _ _).mpr v.2.2⟩

theorem exact (h : Ready u false) (T k N : Nat) :
    possible u T k N ↔ 5 ≤ T ∧ (if T ≤ 8 then 3 else 2)*(k+1) ≤ N := by
  constructor
  · rintro ⟨xs,w,e,v⟩
    obtain ⟨a,b,c⟩ := necessary h w v
    refine ⟨a,?_⟩
    split <;> omega
  · rintro ⟨ge,budget⟩
    split at budget
    · have w : within T earlyBatch := by
        intro p v
        simp [earlyBatch] at v
        rcases v with rfl|rfl|rfl <;> exact ⟨by decide,ge⟩
      obtain ⟨a,b,c⟩ := copies w (fun m n d => (split h m n d).1) k
      exact ⟨_,a,by rw [b]; exact budget,c⟩
    · have w : within T lateBatch := by
        intro p v
        simp [lateBatch] at v
        rcases v with rfl|rfl
        · exact ⟨by decide,ge⟩
        · exact ⟨by decide,by change 9 ≤ T; omega⟩
      obtain ⟨a,b,c⟩ := copies w (fun m n d => (split h m n d).2) k
      exact ⟨_,a,by rw [b]; exact budget,c⟩

#print axioms criterion
#print axioms necessary
#print axioms exact

end LostRecords
