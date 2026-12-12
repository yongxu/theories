import VoicePause

/-!
# One reader, two concurrent commitments

Both plans are agreed at opening, before either task is carried out.
The reader can opt out of either or both. Only agreed E visits draw an
advance. Reimbursement happens after both tasks. One physical reference
line is touched by both owners, even when the reader does not attend.
-/

namespace VoiceOverlap

open Dao.Core.LocalRegeneration EncounterTrace EncounterStart EncounterSuccession
open VoiceReturn VoicePause

/-- The reference is in pair.1. The current owner is in pair.2. -/
structure Three where
  pair : Pair
  other : State
  cash : Nat

def swap (x : Three) : Three := ⟨(x.pair.1,x.other),x.pair.2,x.cash⟩
def Valid (due : Bool) (x : Three) :=
  Named false due x.pair ∧ Fits false x.other ∧ x.cash = 1

def beginAt (p q m r : Bool) : Three :=
  let s := start p q m
  ⟨s.lines,fresh r,s.cash⟩

theorem initial (p q m r : Bool) : Valid false (beginAt p q m r) :=
  ⟨(handoff (opened p q) .invite).1,⟨r,fun _ => rfl⟩,(funded p q m).2.1⟩

theorem swapped {x : Three} {d : Bool} (h : Valid d x) : Valid d (swap x) := by
  have a := h.1.2.1
  have b := h.2.1
  cases d <;> exact ⟨⟨h.1.1,b,h.1.2.2⟩,a,h.2.2⟩

/-- True = an E agreed by both parties, false = S. The two jobs
can lock at most the available cash between them. -/
def kind (together : Bool) : VoiceReturn.Order := if together then .early else .solo
def Book (x : Three) (a c : Bool) :=
  a.toNat + c.toNat ≤ x.cash ∧ ((a || c) = true → lit x.pair = true)

theorem options {x : Three} (h : Valid false x) :
    Book x true false ∧ Book x false true ∧ Book x false false ∧ ¬ Book x true true := by
  unfold Book
  rw [h.2.2]
  have on : lit x.pair = true := signal h.1
  exact ⟨⟨by decide,fun _ => on⟩,⟨by decide,fun _ => on⟩,⟨by decide,fun _ => on⟩,
    fun both => (by decide : ¬ 2 ≤ 1) both.1⟩

/-- One S takes two ticks. E takes three. The unused line evolves too.
Cash here denotes the opening balance, including locked funds. -/
def work (x : Three) (b : Bool) : Three :=
  let z := shift x.pair (kind b)
  let y := step (step x.other)
  ⟨z.lines, if b then step y else y, x.cash⟩

private theorem waits {s : State} (h : Fits false s) : Fits false (step s) := by
  obtain ⟨p,h⟩ := h
  exact ⟨!p,idle (due := false) (m := false) h⟩

theorem worked {x : Three} {d : Bool} (h : Valid d x) (b : Bool) :
    Valid (!b) (work x b) ∧ (shift x.pair (kind b)).b = b.toNat := by
  have u := waits (waits h.2.1)
  cases b
  · have e := handoff h.1 .solo
    exact ⟨⟨e.1,u,h.2.2⟩,e.2.2⟩
  · have e := handoff h.1 .early
    exact ⟨⟨e.1,waits u,h.2.2⟩,e.2.2⟩

/-- Return to the original order of owners. Deduct the two actual
reader bills before adding either wage. -/
def finish (x : Three) (first last : Bool) : Three :=
  let y := swap (work x first)
  let z := swap (work y last)
  let spend := (shift x.pair (kind first)).b + (shift y.pair (kind last)).b
  { z with cash := x.cash - spend + (wage (kind first) + wage (kind last)) }

theorem closed {x : Three} {d : Bool} (h : Valid d x) {a c : Bool} (ok : Book x a c) :
    Valid (!c) (finish x a c) := by
  obtain ⟨first,cost⟩ := worked h a
  obtain ⟨last,fee⟩ := worked (swapped first) c
  have z := swapped last
  refine ⟨z.1,z.2.1,?_⟩
  have pay (k : Bool) : wage (kind k) = k.toNat := by cases k <;> rfl
  unfold finish
  dsimp only
  rw [cost,fee,pay,pay]
  exact (Dao.Core.Arithmetic.subAddCancel ok.1).trans h.2.2

/-- A local receipt lists the output of play, the actual two visit bills
and the lamp immediately after that task. It does not list a timestamp. -/
def log (x : Three) (b m : Bool) :=
  let z := shift x.pair (kind b)
  (play x.pair (kind b) m,z.a,z.b)

private theorem record {x : Three} {d : Bool} (h : Valid d x) (b m : Bool) :
    log x b m = (row (kind b) m,1 + b.toNat,b.toNat) := by
  have t := handoff h.1 (kind b)
  unfold log
  dsimp only
  rw [reduce h.1,t.2.1,t.2.2]
  cases b <;> rfl

/-- In both traces A works alone, C works with B. Only execution order
differs. Compare receipts by owner after swapping the second pair back. -/
def receipts (x : Three) (a c m n : Bool) :=
  (log x a m,log (swap (work x a)) c n)

def back (x : Three) := Can true ⟨x.pair,x.cash⟩ true true id

private theorem backIff {x : Three} {d : Bool} (h : Valid d x) :
    back x ↔ (!d) = true := by
  have e : ready true ⟨x.pair,x.cash⟩ = !d := by
    unfold ready
    dsimp only
    rw [h.2.2]
    exact signal h.1
  exact ⟨fun yes => e.symm.trans ((conditions ..).mp yes).1,
    fun on => (samePlace (e.trans on)).1⟩

theorem orderMatters {x : Three} (h : Valid false x) (m n : Bool) :
    receipts x false true m n = (receipts (swap x) true false n m).swap ∧
    back (finish x false true) ∧ ¬ back (swap (finish (swap x) true false)) ∧
    ¬ back (finish x false false) := by
  have second := swapped (worked h false).1
  have other := swapped (worked (swapped h) true).1
  have good := closed h (options h).2.1
  have bad := swapped (closed (swapped h) (options (swapped h)).1)
  have idleBoth := closed h (options h).2.2.1
  refine ⟨?_,(backIff good).mpr rfl,fun t => Bool.noConfusion ((backIff bad).mp t),
    fun t => Bool.noConfusion ((backIff idleBoth).mp t)⟩
  unfold receipts
  rw [record h,record second,record (swapped h),record other]
  rfl

/-- One additional ordering fact suffices. Both owners share this answer
for a fresh *single* offer, not a guarantee of both appointments. -/
theorem lastEntry {x : Three} {d : Bool} (h : Valid d x) {a c : Bool} (ok : Book x a c) :
    (back (finish x a c) ↔ c = true) ∧ (back (swap (finish x a c)) ↔ c = true) := by
  have z := closed h ok
  cases c <;> exact ⟨backIff z,backIff (swapped z)⟩

/-- A sequence of agreed choices of partner. The solo job goes first.
No rule choosing for B or requiring B to participate is inferred. -/
def pairedLast (x : Three) (withA : Bool) :=
  if withA then swap (finish (swap x) false true) else finish x false true

theorem repeatable {x : Three} (h : Valid false x) (w : List Bool) :
    Valid false (w.foldl pairedLast x) := by
  induction w generalizing x with
  | nil => exact h
  | cons b w ih =>
    apply ih
    cases b
    · exact closed h (options h).2.1
    · exact swapped (closed (swapped h) (options (swapped h)).2.1)

/-- Control. Two separate reference lines and two independent advances,
one earned locally in each F. Even if staffing allowed both, the shared
one-unit book above could not fund both. With separate ports neither
owner can change the other's next eligibility by changing its order. -/
theorem separate {x y : Place} (hx : Live x) (hy : Live y) (cx : x.cash = 1)
    (cy : y.cash = 1) (rx : ready true x = true) (ry : ready true y = true)
    (a c : Bool) (m n : Bool) :
    ready true (advance true false x ⟨a,true,m⟩) = a ∧
    ready true (advance true false y ⟨c,true,n⟩) = c := by
  have l := (transition hx cx true false ⟨a,true,m⟩).2.2
  have r := (transition hy cy true false ⟨c,true,n⟩).2.2
  unfold meet at l r
  rw [rx] at l
  rw [ry] at r
  exact ⟨l.trans (by cases a <;> rfl),r.trans (by cases c <;> rfl)⟩

/-- Time alone does not extinguish a lit reference. -/
theorem noFade {x : Three} (h : Valid false x) (n : Nat) :
    right (Nat.repeat step n x.pair.1) = true := by
  have go (s : State) (u : Fits true s) : Fits true (Nat.repeat step n s) := by
    induction n generalizing s with
    | zero => exact u
    | succ n ih =>
      obtain ⟨p,z⟩ := ih s u
      exact ⟨!p,idle (due := false) (m := true) z⟩
  have ref := go x.pair.1 h.1.1
  have both : Named false false (Nat.repeat step n x.pair.1,x.pair.2) :=
    ⟨ref,h.1.2.1,h.1.2.2⟩
  exact signal both

#print axioms noFade
#print axioms initial
#print axioms swapped
#print axioms options
#print axioms worked
#print axioms closed
#print axioms orderMatters
#print axioms lastEntry
#print axioms repeatable
#print axioms separate

end VoiceOverlap
