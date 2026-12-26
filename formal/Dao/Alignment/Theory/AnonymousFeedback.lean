/- STATUS 2026-12-21: NARROWED to a minimal worked example.
What is proved: for the flip-then-rest worker of TrayLearning, reports are queued with
integer delays in [lag, lag + spread], and ties may be ordered either way. Replaying even
one specified next pick from the public (time, score) queue is possible iff misses on
different trays have disjoint arrival windows (`finalPickIff`). `distinctTicks` and
`lastAlone` are concrete witnesses.
Mathematical kernel: because of the rest period, two adjacent misses on opposite trays
flip opposite cells (`swapped`). Exchanging them yields complementary tables.
Fragility: the order dependence comes from the rest rule itself. Flipping on every miss,
or settling in issue order, removes it. This is a scheduling fact about one update rule,
not a general bound on credit assignment under delayed feedback.
See docs/design/REDISCOVERING-CONCEPTS.zh.md#change.
-/
import Dao.Alignment.Theory.TrayLearning

set_option genInjectivity false
set_option autoImplicit false

/-!
# Which tray failed when several reports are outstanding?

**Main theorem.** `finalPickIff`: Exact condition for a reader seeing only times and scores to recover the final updated tray bit across all legal arrival orders.

Fix a batch made with one receiver table. Reports are queued, one per use,
and processed in arrival order by `Worker.after`. All integer delays from
`lag` through `lag + spread` are possible independently. Ties can be queued
either way. The public queue gives times and scores, never source indices.

Give the alternative reader even the jobs, hence every score in issue
order. This extra information is not assumed available to the usual
receiver. The problem is replaying the prescribed *receipt-order* updates.
If we instead settled in issue order the reader could just use the log.
Nothing here says which worker caused a failure or ought to change.
-/

namespace Dao.Alignment.Theory.AnonymousFeedback

open Dao.Alignment.Theory.TrayLearning

structure Use where
  issued : Nat
  job : Bool
  tray : Bool

def Use.ok (x : Use) (w : Worker) : Bool := w.pick x.tray == x.job

abbrev Report := Nat × Use

def Window (lag spread : Nat) (x : Use) (t : Nat) : Prop :=
  x.issued + lag ≤ t ∧ t ≤ x.issued + spread + lag

inductive Timed (lag spread : Nat) : Nat → List Report → Prop
  | nil {start} : Timed lag spread start []
  | cons {start t x rs} : start ≤ t → Window lag spread x t →
      Timed lag spread t rs → Timed lag spread start ((t, x) :: rs)

def Legal (lag spread : Nat) (xs : List Use) (rs : List Report) : Prop :=
  Timed lag spread 0 rs ∧ (rs.map Prod.snd).Perm xs

def seen (w : Worker) (rs : List Report) : List (Nat × Bool) :=
  rs.map fun r => (r.1, r.2.ok w)

def settle (w : Worker) (rs : List Report) (q : Worker) : Worker :=
  rs.foldl (fun p r => p.after r.2.tray (r.2.ok w)) q

/-- Only pairs retained for lookup need a gap. -/
def Gaps (skip : Use → Bool) (spread : Nat) (xs : List Use) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, skip a = false → skip b = false → a.tray ≠ b.tray →
    a.issued ≤ b.issued → a.issued + spread < b.issued

/-- If the jobs are known, hits can be excluded. For different failed
trays the minimum issue gap is the delay spread plus one. -/
def Spaced (w : Worker) := Gaps (fun x => x.ok w)

variable {w : Worker} {lag spread start t : Nat} {xs : List Use} {a b : Use}
  {rs : List Report} {skip : Use → Bool}

/-! ## One scan at a failed receipt -/

def entries (skip : Use → Bool) : List Use → List (Nat × Bool)
  | [] => []
  | x :: tail => if skip x then entries skip tail else (x.issued, x.tray) :: entries skip tail

def lookup (lag spread t : Nat) : List (Nat × Bool) → Bool
  | [] => false
  | (s, tray) :: tail =>
    if s + lag ≤ t ∧ t ≤ s + spread + lag then tray else lookup lag spread t tail

private theorem lookupOfUnique (ha : a ∈ xs) (miss : skip a = false)
    (window : Window lag spread a t)
    (unique : ∀ x ∈ xs, skip x = false → Window lag spread x t → x.tray = a.tray) :
    lookup lag spread t (entries skip xs) = a.tray := by
  induction xs with
  | nil => cases ha
  | cons x tail ih =>
    have rest := fun h => ih h (fun y hy => unique y (.tail _ hy))
    rw [entries]
    cases h : skip x with
    | true =>
      cases ha with
      | head => exact False.elim (Bool.noConfusion (miss.symm.trans h))
      | tail _ mem => exact rest mem
    | false =>
      change lookup lag spread t ((x.issued, x.tray) :: entries skip tail) = a.tray
      rw [lookup]
      split
      · next win => exact unique x (.head _) h win
      · next no =>
        cases ha with
        | head => exact False.elim (no window)
        | tail _ mem => exact rest mem

/-- The scan works even on reports for which the worker must rest.
With known jobs, skip the hits. Without jobs, keep all uses. -/
theorem locate (sep : Gaps skip spread xs) (ha : a ∈ xs) (miss : skip a = false)
    (window : Window lag spread a t) :
    lookup lag spread t (entries skip xs) = a.tray := by
  apply lookupOfUnique ha miss window
  intro x hx fail win
  have disjoint : ∀ i ∈ xs, ∀ j ∈ xs, skip i = false → skip j = false →
      i.tray ≠ j.tray → i.issued ≤ j.issued → Window lag spread i t →
      Window lag spread j t → False := by
    intro i hi j hj fi fj ne h wi wj
    exact Nat.not_lt_of_ge (Nat.le_trans wj.1 wi.2)
      (Nat.add_lt_add_right (sep i hi j hj fi fj ne h) lag)
  if e : x.tray = a.tray then exact e else
    cases Nat.le_total x.issued a.issued with
    | inl h => exact False.elim (disjoint x hx a ha fail miss e h win window)
    | inr h => exact False.elim (disjoint a ha x hx miss fail (Ne.symm e) h window win)

/-- Local alternative. Keep just issue times and trays, spacing *all*
different trays, whether or not the jobs will succeed. -/
theorem timeOnly (sep : ∀ i ∈ xs, ∀ j ∈ xs, i.tray ≠ j.tray →
    i.issued ≤ j.issued → i.issued + spread < j.issued)
    (ha : a ∈ xs) (window : Window lag spread a t) :
    lookup lag spread t (xs.map fun x => (x.issued, x.tray)) = a.tray := by
  have all : ∀ ys : List Use, ys.map (fun x => (x.issued, x.tray)) = entries (fun _ => false) ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons (x.issued, x.tray)) ih
  rw [all]
  exact locate (fun i hi j hj _ _ => sep i hi j hj) ha rfl window

def replay (w : Worker) (lag spread : Nat) (xs : List Use)
    (log : List (Nat × Bool)) (q : Worker) : Worker :=
  let index := entries (fun x => x.ok w) xs
  log.foldl (fun p r => p.after (lookup lag spread r.1 index) r.2) q

-- Direct inductions keep the list proofs independent of extensionality.
private theorem keep {ys : List Use} (p : ys.Perm xs) (h : a ∈ ys) : a ∈ xs := by
  induction p with
  | nil => exact h
  | cons _ _ ih => cases h with
    | head => exact .head _
    | tail _ m => exact .tail _ (ih m)
  | swap _ _ _ => cases h with
    | head => exact .tail _ (.head _)
    | tail _ m => cases m with
      | head => exact .head _
      | tail _ k => exact .tail _ (.tail _ k)
  | trans _ _ ih jk => exact jk (ih h)

private theorem replayWorks (sep : Spaced w spread xs) (timed : Timed lag spread start rs)
    (mem : ∀ x ∈ rs.map Prod.snd, x ∈ xs) (q : Worker) :
    replay w lag spread xs (seen w rs) q = settle w rs q := by
  induction timed generalizing q with
  | nil => rfl
  | @cons _ t x rs _ window _ ih =>
    let index := entries (fun x => x.ok w) xs
    have e : q.after (lookup lag spread t index) (x.ok w) = q.after x.tray (x.ok w) := by
      cases h : x.ok w with
      | true => rfl
      | false => rw [locate sep (mem x (.head _)) h window]
    change replay _ _ _ _ (seen w rs) (q.after (lookup lag spread t index) (x.ok w)) =
      settle w rs (q.after x.tray (x.ok w))
    rw [e]
    exact ih (fun y hy => mem y (.tail _ hy)) _

/-! ## Constructing two whole queues, with every report accounted for -/

private theorem pull (h : a ∈ xs) : ∃ ys, (a :: ys).Perm xs := by
  induction h with
  | head => exact ⟨_, .refl _⟩
  | tail x _ ih =>
    obtain ⟨ys, hy⟩ := ih
    exact ⟨x :: ys, .trans (.swap _ _ _) (.cons _ hy)⟩

private theorem insert (h : Timed lag spread start rs) (lo : start ≤ t)
    (win : Window lag spread a t) :
    ∃ qs, Timed lag spread start qs ∧ (qs.map Prod.snd).Perm (a :: rs.map Prod.snd) := by
  induction h with
  | nil => exact ⟨[(t, a)], .cons lo win .nil, .refl _⟩
  | @cons _ u x tail k wx rest ih =>
    cases Nat.le_total t u with
    | inl e =>
      exact ⟨(t, a) :: (u, x) :: tail, .cons lo win (.cons e wx rest), .refl _⟩
    | inr e =>
      obtain ⟨qs, timed, p⟩ := ih e
      exact ⟨(u, x) :: qs, .cons k wx timed, .trans (.cons x p) (.swap _ _ _)⟩

private theorem schedule (lag spread : Nat) (xs : List Use) : ∃ rs, Legal lag spread xs rs := by
  induction xs with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons x tail ih =>
    obtain ⟨rs, timed, p⟩ := ih
    have win : Window lag spread x (x.issued + lag) :=
      ⟨Nat.le_refl _, Nat.add_le_add_right (Nat.le_add_right _ _) _⟩
    obtain ⟨qs, h, perm⟩ := insert timed (Nat.zero_le _) win
    exact ⟨qs, h, .trans perm (.cons x p)⟩

private def opposite (q : Worker) : Worker := ⟨!q.zero, !q.one, q.ready⟩

private theorem persists (w : Worker) (rs : List Report) (q : Worker) :
    settle w rs (opposite q) = opposite (settle w rs q) := by
  induction rs generalizing q with
  | nil => rfl
  | cons r tail ih =>
    have e : (opposite q).after r.2.tray (r.2.ok w) =
        opposite (q.after r.2.tray (r.2.ok w)) := by
      cases q with
      | mk i j ready => cases ready <;> cases r.2.tray <;> cases r.2.ok w <;> rfl
    change settle w tail ((opposite q).after _ _) = opposite (settle w tail _)
    rw [e]
    exact ih _

/-- Of two consecutive misses, exactly one changes a cell, whichever
readiness the common prefix left us. -/
private theorem swapped (q : Worker) (i j : Bool) (ne : i ≠ j) :
    (q.after i false).after j false = opposite ((q.after j false).after i false) := by
  obtain ⟨u, v, ready⟩ := q
  cases ready <;> cases i <;> cases j <;>
    first | exact False.elim (ne rfl) | cases u <;> cases v <;> rfl

private theorem exchange (h : Timed lag spread start rs) (lo : start ≤ t)
    (wa : Window lag spread a t) (wb : Window lag spread b t)
    (fa : a.ok w = false) (fb : b.ok w = false) (ne : a.tray ≠ b.tray) :
    ∃ l r, Timed lag spread start l ∧ Timed lag spread start r ∧
      (l.map Prod.snd).Perm (a :: b :: rs.map Prod.snd) ∧
      (r.map Prod.snd).Perm (a :: b :: rs.map Prod.snd) ∧
      seen w l = seen w r ∧ ∀ q, settle w l q = opposite (settle w r q) := by
  have front : ∀ (s : Nat) (tail : List Report), s ≤ t → Timed lag spread t tail →
      Timed lag spread s ((t,a) :: (t,b) :: tail) ∧
      Timed lag spread s ((t,b) :: (t,a) :: tail) ∧
      seen w ((t,a) :: (t,b) :: tail) = seen w ((t,b) :: (t,a) :: tail) ∧
      ∀ q, settle w ((t,a) :: (t,b) :: tail) q = opposite (settle w ((t,b) :: (t,a) :: tail) q) := by
    intro s tail le late
    refine ⟨.cons le wa (.cons (Nat.le_refl _) wb late),
      .cons le wb (.cons (Nat.le_refl _) wa late), ?_, ?_⟩
    · change (t, a.ok w) :: (t, b.ok w) :: seen w tail =
        (t, b.ok w) :: (t, a.ok w) :: seen w tail
      rw [fa, fb]
    · intro q
      change settle w tail ((q.after a.tray (a.ok w)).after b.tray (b.ok w)) =
        opposite (settle w tail ((q.after b.tray (b.ok w)).after a.tray (a.ok w)))
      rw [fa, fb, swapped q _ _ ne, persists]
  induction h with
  | nil =>
    obtain ⟨l, r, rest⟩ := front _ [] lo .nil
    exact ⟨_, _, l, r, .refl _, .swap _ _ _, rest⟩
  | @cons _ u x tail k wx rest ih =>
    cases Nat.le_total t u with
    | inl e =>
      obtain ⟨l, r, same⟩ := front _ _ lo (.cons e wx rest)
      exact ⟨_, _, l, r, .refl _, .swap _ _ _, same⟩
    | inr e =>
      obtain ⟨l, r, hl, hr, pl, pr, eq, opp⟩ := ih e
      have move : (x :: a :: b :: tail.map Prod.snd).Perm (a :: b :: x :: tail.map Prod.snd) :=
        .trans (.swap _ _ _) (.cons _ (.swap _ _ _))
      exact ⟨(u,x) :: l, (u,x) :: r, .cons k wx hl, .cons k wx hr,
        .trans (.cons _ pl) move, .trans (.cons _ pr) move,
        congrArg (List.cons (u, x.ok w)) eq, fun q => opp (q.after x.tray (x.ok w))⟩

private theorem disagree (q : Worker) (tray : Bool) :
    (opposite q).pick tray ≠ q.pick tray := by
  obtain ⟨i, j, ready⟩ := q
  cases tray <;> cases i <;> cases j <;> exact fun h => Bool.noConfusion h

/-- Even waiting for all scores and requesting just *one* specified next
tool has the same threshold as locating every failed tray on arrival.
The log, table, delay bounds and next tray are all fixed before choosing
the reader. Only the order and times of the reports can vary. -/
theorem finalPickIff (w : Worker) (lag spread : Nat) (xs : List Use) (tray : Bool) :
    (∃ read : List (Nat × Bool) → Bool, ∀ rs, Legal lag spread xs rs →
      read (seen w rs) = (settle w rs w).pick tray) ↔ Spaced w spread xs := by
  constructor
  · rintro ⟨read, good⟩ a ha b hb fa fb ne le
    cases Nat.lt_or_ge (a.issued + spread) b.issued with
    | inl gap => exact gap
    | inr overlap =>
      obtain ⟨ys, p⟩ := pull ha
      have mem : b ∈ ys := by
        cases keep p.symm hb with
        | head => exact False.elim (ne rfl)
        | tail _ h => exact h
      obtain ⟨zs, q⟩ := pull mem
      obtain ⟨rs, timed, perm⟩ := schedule lag spread zs
      have win : Window lag spread a (b.issued + lag) :=
        ⟨Nat.add_le_add_right le _, Nat.add_le_add_right overlap _⟩
      obtain ⟨l, r, hl, hr, pl, pr, eq, opp⟩ := exchange timed (Nat.zero_le _) win
        ⟨Nat.le_refl _, Nat.add_le_add_right (Nat.le_add_right _ _) _⟩ fa fb ne
      have both : (a :: b :: rs.map Prod.snd).Perm xs :=
        .trans (.cons a (.trans (.cons b perm) q)) p
      have e := (good l ⟨hl, .trans pl both⟩).symm.trans
        ((congrArg read eq).trans (good r ⟨hr, .trans pr both⟩))
      rw [opp w] at e
      exact False.elim (disagree _ tray e)
  · intro sep
    refine ⟨fun log => (replay w lag spread xs log w).pick tray, ?_⟩
    rintro rs ⟨timed, perm⟩
    exact congrArg (fun q : Worker => q.pick tray) (replayWorks sep timed (fun _ h => keep perm h) w)

/-- Warm up from blank tables with ordinary jobs 1, 0. Freeze the sender
at its reached convention, as in the fixed-sender control of `trial`.
The next two ordinary jobs are done before *either* score returns. Even
the two distinct arrival times allow both orders. The next ordinary job 0
gets the same tray in both runs, and different tools. -/
theorem distinctTicks :
    let p := [true, false].foldl (step false) (blank true true)
    let a : Use := ⟨0, false, p.1.pick false⟩
    let b : Use := ⟨1, true, p.1.pick true⟩
    let l := [(3, a), (4, b)]
    let r := [(3, b), (4, a)]
    p = (⟨false, true, true⟩, ⟨true, false, true⟩) ∧
    p.2.pick a.tray = true ∧ p.2.pick b.tray = false ∧
    Legal 2 2 [a, b] l ∧ Legal 2 2 [a, b] r ∧
    seen p.2 l = [(3, false), (4, false)] ∧ seen p.2 r = seen p.2 l ∧
    (settle p.2 l p.2).pick (p.1.pick false) = false ∧
    (settle p.2 r p.2).pick (p.1.pick false) = true := by
  refine ⟨rfl, rfl, rfl, ⟨?_, .refl _⟩, ⟨?_, .swap _ _ _⟩, rfl, rfl, rfl, rfl⟩ <;>
    exact .cons (by decide) ⟨by decide, by decide⟩
      (.cons (by decide) ⟨by decide, by decide⟩ .nil)

/-- Even with disjoint windows, the last use alone and the entire
public queue can be insufficient. Here both jobs finish before time 3.
The earlier job, tray and tool vary. This does not show that a full table is
needed, nor does it charge a reader for any particular encoding. -/
theorem lastAlone :
    let p := [true, false].foldl (step false) (blank true true)
    let first := fun j => Use.mk 0 j (p.1.pick j)
    let last := Use.mk 2 false (p.1.pick false)
    let rs := fun j => [(3, first j), (5, last)]
    (∀ j, (first j).issued + 1 < last.issued ∧
      Legal 3 1 [first j, last] (rs j) ∧ seen p.2 (rs j) = [(3, false), (5, false)]) ∧
    ¬ ∃ read : Use → List (Nat × Bool) → Bool,
      ∀ j, read last (seen p.2 (rs j)) = (settle p.2 (rs j) p.2).pick (p.1.pick false) := by
  constructor
  · intro j
    cases j <;> refine ⟨by decide, ⟨?_, .refl _⟩, rfl⟩ <;>
      exact .cons (by decide) ⟨by decide, by decide⟩
        (.cons (by decide) ⟨by decide, by decide⟩ .nil)
  · rintro ⟨_, good⟩
    exact Bool.noConfusion ((good false).symm.trans (good true))

end Dao.Alignment.Theory.AnonymousFeedback
