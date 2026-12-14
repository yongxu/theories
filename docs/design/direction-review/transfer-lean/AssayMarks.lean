import MovingAssay

/-!
# The exact information in the follow-up book and occupancy
-/
set_option autoImplicit false
namespace AssayMarks

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


def left (p : Pulses) (k : Nat) := 0 < diff p ∨ k < p.l
def right (p : Pulses) (k : Nat) := diff p < 0 ∨ k < p.r

theorem marks (p : Pulses) (k : Nat) :
    let z := leftOver p (min k (demand p))
    (0 < z.l ↔ left p k) ∧ (0 < z.r ↔ right p k) := by
  simp only [leftOver,demand,diff,left,right]
  omega

theorem gain (N lag : Nat) (o : S) (life w : Nat) (s : State S) (q : Round edge x y)
    (p : Pulses) :
    let k := free N lag s.busy
    (receive N lag o life w s q p).book.length =
      s.book.length + (if 0 < p.l - min k (demand p) ∧ timely o life q.first then 1 else 0) +
        (if 0 < p.r - min k (demand p) ∧ timely o life q.second then 1 else 0) := by
  simp only [receive,post,capture,save,leftOver]
  split <;> split <;> simp

theorem noWrite (N lag : Nat) (o : S) (life w : Nat) (s : State S) (q : Round edge x y)
    (p : Pulses) :
    (receive N lag o life w s q p).book = s.book ↔
    (timely o life q.first → ¬ left p (free N lag s.busy)) ∧
    (timely o life q.second → ¬ right p (free N lag s.busy)) := by
  have a := marks p (free N lag s.busy)
  rw [← a.1,← a.2]
  simp only [receive,post,capture,save]
  split
  · rename_i m
    refine ⟨fun bad => ?_,fun c => (c.2 m.2 m.1).elim⟩
    have l := congrArg List.length bad
    split at l <;> simp only [List.length_cons] at l <;> omega
  · rename_i m
    split
    · rename_i h
      exact ⟨fun bad => by have := congrArg List.length bad; simp at this,
        fun c => (c.1 h.2 h.1).elim⟩
    · rename_i n
      exact ⟨fun _ => ⟨fun p h => n ⟨h,p⟩,fun p h => m ⟨h,p⟩⟩,fun _ => rfl⟩

def touch (o : S) (life : Nat) (q : Round edge x y) :=
  timely o life q.first ∨ timely o life q.second

theorem longer (contact : touch o life q) {p : Pulses}
    (a : free N lag s.busy < p.l) (b : free N lag s.busy < p.r) :
    s.book.length < (receive N lag o life w s q p).book.length := by
  have c : 0 < p.l - min (free N lag s.busy) (demand p) := by omega
  have d : 0 < p.r - min (free N lag s.busy) (demand p) := by omega
  have h := gain N lag o life w s q p
  dsimp only at h
  rw [h]
  rcases contact with l|r
  · rw [if_pos ⟨c,l⟩]
    omega
  · simp only [r,d,and_self,if_true]
    omega

/-- Equal mark presence on each side suffices. The exact number of
cancelled pairs can still differ once at least two sites were used. -/
theorem same {p b : Pulses} (q : Round edge x y)
    (l : left p (free N lag s.busy) ↔ left b (free N lag s.busy))
    (r : right p (free N lag s.busy) ↔ right b (free N lag s.busy))
    (sizes : demand p = demand b ∨ (2 ≤ demand p ∧ 2 ≤ demand b)) :
    receive N lag o life w s q p = receive N lag o life w s q b := by
  let k := free N lag s.busy
  let a := min k (demand p)
  let d := min k (demand b)
  let m := leftOver p a
  let z := leftOver b d
  have j : 0 < m.l ↔ 0 < z.l := (marks p k).1.trans (l.trans (marks b k).1.symm)
  have i : 0 < m.r ↔ 0 < z.r := (marks p k).2.trans (r.trans (marks b k).2.symm)
  have saveEq {t : S} (u : Trip edge t) {x y : Nat} (e : 0 < x ↔ 0 < y)
      (h : Memory S) : save o life u x h = save o life u y h := by
    by_cases c : 0 < x ∧ timely o life u
    · simp [save,c.1,c.2,e.mp c.1]
    · have no : ¬ (0 < y ∧ timely o life u) := fun a => c ⟨e.mpr a.1,a.2⟩
      exact (if_neg c).trans (if_neg no).symm
  have unboundEq {t : S} (u : Trip edge t) {x y : Nat} (e : 0 < x ↔ 0 < y) :
      unbound o life u x = unbound o life u y := by
    have same : x = 0 ↔ y = 0 := by omega
    by_cases a : x = 0
    · simp [unbound,a,same.mp a]
    · have no := mt same.mpr a
      simp [unbound,a,no]
  have sameBook : capture o life q m s.book = capture o life q z s.book := by
    rw [capture,capture,saveEq _ j,saveEq _ i]
  have sameUse : hold (frame o life w q s.book) a m = hold (frame o life w q s.book) d z := by
    simp only [hold,frame,unboundEq _ j,unboundEq _ i]
    have up {t : S} (u : Trip edge t) (x : Nat) : unbound o life u x ≤ 1 := by
      unfold unbound
      split <;> decide
    have f := up q.first z.l
    have g := up q.second z.r
    unfold a d
    omega
  change State.mk (capture o life q m s.book) (hold (frame o life w q s.book) a m :: s.busy) =
    State.mk (capture o life q z s.book) (hold (frame o life w q s.book) d z :: s.busy)
  rw [sameBook,sameUse]

theorem solo (hi : FirstOnly o life r) (N lag w : Nat) (s : State S) (p : Pulses) :
    (receive N lag o life w s r p).book = s.book ↔
    diff p ≤ 0 ∧ p.l ≤ free N lag s.busy := by
  have miss : ¬ timely o life r.second := fun a => hi.2 a.1
  simp [noWrite,hi.1,miss,left]

theorem opposite (lo : SecondOnly o life t) (N lag w : Nat) (s : State S) (p : Pulses) :
    (receive N lag o life w s t p).book = s.book ↔
    0 ≤ diff p ∧ p.r ≤ free N lag s.busy := by
  have miss : ¬ timely o life t.first := fun a => lo.2 a.1
  simp [noWrite,lo.1,miss,right]

theorem together (both : timely o life q.first ∧ timely o life q.second)
    (N lag w : Nat) (s : State S) (p : Pulses) :
    (receive N lag o life w s q p).book.length ≤ s.book.length + 1 ↔
      demand p ≤ free N lag s.busy := by
  have e := gain N lag o life w s q p
  dsimp only at e
  rw [e]
  simp only [both.1,both.2,and_true,demand]
  split <;> split <;> omega

#print axioms marks
#print axioms gain
#print axioms noWrite
#print axioms longer
#print axioms same
#print axioms solo
#print axioms opposite
#print axioms together

end AssayMarks
