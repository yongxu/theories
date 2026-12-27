import Dao.Core.Meta

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# What can go on for ever comes back to no less than it had

A state says how things stand; an act takes one state to the next. Of two states one may have at
least as much as the other, or neither may. Having more never hurts: what can be done from a state
can be done from a larger one, and leaves no less.

**Main theorem.** `goesOnIff`: some unending history from a given state does each of finitely many
things again and again exactly when some finite course from that state reaches a point from which a
nonempty round of acts does each of them at least once and ends with at least what it began with.

**Main theorem.** `comesWithIff`: from a given state, whatever does one thing again and again does
another again and again exactly when every such round within reach that does the first does the
second.

**Main theorem.** `hasADate`: if from each state only finitely many acts can be done, and nothing
goes on for ever from this one, some number of moments is outlasted by no course.

**Assumes.** For `hasADate`, that it is settled of each act whether it can be done. In every
unending sequence of states some later one is at least as large as an earlier one (`AlmostFull`), at
least among the states a history passes through; `amountsRise` gives this for finitely many amounts.
More never hurts, so a state that is spoiled by excess is outside this file.

**Does not show.** That a history which can go on will go on; the acts are chosen freely at each
moment. That the ways of going on must change: by `goesOnIff`, whatever can go on for ever can do so
by one round of acts done over and over, though what there is may grow all the while. Whether new
acts are ever needed has to be asked where old ones fail. Where the states and the acts come from.
How to decide whether something can go on: a finite round is enough to show that it can, but no
general test is given. How large the number in `hasADate` is. The first theorem is known for
well-structured systems (Finkel and Schnoebelen 2001; Schnoebelen 2010, Lemma 5.1; Valk and Jantzen
1985), and the proof that amounts rise is Coquand's by almost-full relations (2010; Vytiniotis,
Coquand and Wahlstedt 2012). No novelty is claimed.
-/

namespace Dao.Core.SelfKeeping.GoingOn

universe u v w

variable {X : Type u} {S : Type v} {A : Type w}

/-! ## 1. Among the states of an unending history two rise -/

/-- No unending sequence can avoid the relation. -/
inductive AlmostFull : (X → X → Prop) → Prop
  | now {R : X → X → Prop} : (∀ x y, R x y) → AlmostFull R
  | later {R : X → X → Prop} : (∀ x, AlmostFull (fun y z => R y z ∨ R x y)) → AlmostFull R

theorem AlmostFull.weaken {R T : X → X → Prop} (h : AlmostFull R) :
    (∀ x y, R x y → T x y) → AlmostFull T := by
  intro k
  induction h generalizing T with
  | now a => exact .now (fun x y => k x y (a x y))
  | later _ ih =>
      exact .later (fun x => ih x (fun y z h =>
        h.elim (fun a => Or.inl (k y z a)) (fun a => Or.inr (k x y a))))

theorem bothPlain {R : X → X → Prop} (h : AlmostFull R) :
    ∀ {R' T : X → X → Prop} {a b : Prop}, AlmostFull R' →
      (∀ x y, R x y → T x y ∨ a) → (∀ x y, R' x y → T x y ∨ b) →
      AlmostFull (fun x y => T x y ∨ (a ∧ b)) := by
  induction h with
  | now all =>
      intro R' T a b h' k l
      exact h'.weaken (fun x y s => (k x y (all x y)).elim Or.inl (fun p =>
        (l x y s).elim Or.inl (fun q => Or.inr ⟨p, q⟩)))
  | later _ ih =>
      intro R' T a b h' k l
      refine .later (fun x => ?_)
      refine (ih x (R' := R') (T := fun y z => T y z ∨ T x y) h'
        (fun y z h => h.elim (fun r => (k y z r).elim (fun t => Or.inl (Or.inl t)) Or.inr)
          (fun r => (k x y r).elim (fun t => Or.inl (Or.inr t)) Or.inr))
        (fun y z s => (l y z s).elim (fun t => Or.inl (Or.inl t)) Or.inr)).weaken ?_
      intro y z h
      exact h.elim (fun t => t.elim (fun t => Or.inl (Or.inl t)) (fun t => Or.inr (Or.inl t)))
        (fun ab => Or.inl (Or.inr ab))

/-- One step up: if two relations can be joined once their first argument is fixed, they can be
joined. -/
theorem bothStep {a b : X → X → Prop}
    (join : ∀ x {L L' T : X → X → Prop}, AlmostFull L → AlmostFull L' →
      (∀ y z, L y z → T y z ∨ a x y) → (∀ y z, L' y z → T y z ∨ b x y) →
      AlmostFull (fun y z => T y z ∨ (a x y ∧ b x y)))
    {R : X → X → Prop} (h : AlmostFull R) :
    ∀ {R' T : X → X → Prop}, AlmostFull R' →
      (∀ x y, R x y → T x y ∨ a x y) → (∀ x y, R' x y → T x y ∨ b x y) →
      AlmostFull (fun x y => T x y ∨ (a x y ∧ b x y)) := by
  induction h with
  | now all =>
      intro R' T h' k l
      exact h'.weaken (fun x y s => (k x y (all x y)).elim Or.inl (fun p =>
        (l x y s).elim Or.inl (fun q => Or.inr ⟨p, q⟩)))
  | @later R hR ihR =>
      intro R' T h'
      induction h' generalizing T with
      | now all =>
          intro k l
          exact (AlmostFull.later hR).weaken (fun x y r => (l x y (all x y)).elim Or.inl (fun q =>
            (k x y r).elim Or.inl (fun p => Or.inr ⟨p, q⟩)))
      | @later R' hR' ihR' =>
          intro k l
          refine .later (fun x => ?_)
          have left := ihR x (R' := R') (T := fun y z => (T y z ∨ T x y) ∨ a x y) (.later hR')
            (fun y z h => h.elim
              (fun r => (k y z r).elim (fun t => Or.inl (Or.inl (Or.inl t))) Or.inr)
              (fun r => (k x y r).elim (fun t => Or.inl (Or.inl (Or.inr t)))
                (fun p => Or.inl (Or.inr p))))
            (fun y z s => (l y z s).elim (fun t => Or.inl (Or.inl (Or.inl t))) Or.inr)
          have right := ihR' x (T := fun y z => (T y z ∨ T x y) ∨ b x y)
            (fun y z r => (k y z r).elim (fun t => Or.inl (Or.inl (Or.inl t))) Or.inr)
            (fun y z h => h.elim
              (fun s => (l y z s).elim (fun t => Or.inl (Or.inl (Or.inl t))) Or.inr)
              (fun s => (l x y s).elim (fun t => Or.inl (Or.inl (Or.inr t)))
                (fun p => Or.inl (Or.inr p))))
          refine (join x (T := fun y z => (T y z ∨ T x y) ∨ (a y z ∧ b y z)) left right
            (fun y z h => h.elim (fun h => h.elim (fun t => Or.inl (Or.inl t)) Or.inr)
              (fun ab => Or.inl (Or.inr ab)))
            (fun y z h => h.elim (fun h => h.elim (fun t => Or.inl (Or.inl t)) Or.inr)
              (fun ab => Or.inl (Or.inr ab)))).weaken ?_
          intro y z h
          exact h.elim
            (fun h => h.elim (fun t => t.elim (fun t => Or.inl (Or.inl t))
              (fun t => Or.inr (Or.inl t))) (fun ab => Or.inl (Or.inr ab)))
            (fun ab => Or.inr (Or.inr ab))

theorem bothFirst {a b : X → Prop} {R R' T : X → X → Prop} (h : AlmostFull R) (h' : AlmostFull R')
    (k : ∀ x y, R x y → T x y ∨ a x) (l : ∀ x y, R' x y → T x y ∨ b x) :
    AlmostFull (fun x y => T x y ∨ (a x ∧ b x)) :=
  bothStep (a := fun x _ => a x) (b := fun x _ => b x) (fun _ {_ _ _} h h' => bothPlain h h')
    h h' k l

/-- If no unending sequence avoids either relation, none avoids the two together. -/
theorem AlmostFull.both {R R' : X → X → Prop} (h : AlmostFull R) (h' : AlmostFull R') :
    AlmostFull (fun x y => R x y ∧ R' x y) :=
  (bothStep (T := fun _ _ => False) (fun _ {_ _ _} h h' => bothFirst h h') h h' (fun _ _ => Or.inr)
    (fun _ _ => Or.inr)).weaken (fun _ _ h => h.elim False.elim id)

theorem riseOrReach (f : X → Nat) : ∀ n, AlmostFull (fun x y => f x ≤ f y ∨ n ≤ f x)
  | 0 => .now (fun _ _ => Or.inr (Nat.zero_le _))
  | n + 1 => .later (fun x => by
      cases Nat.lt_or_ge n (f x) with
      | inl h => exact .now (fun _ _ => Or.inr (Or.inr h))
      | inr h =>
          exact (riseOrReach f n).weaken (fun y z k => k.elim (fun a => Or.inl (Or.inl a))
            (fun a => Or.inr (Or.inl (Nat.le_trans h a)))))

/-- Finitely many amounts: in any unending sequence some later state has at least as much of each.
-/
theorem amountsRise {C : Type w} (f : X → C → Nat) : ∀ l : List C,
    AlmostFull (fun x y => ∀ c, c ∈ l → f x c ≤ f y c)
  | [] => .now (fun _ _ _ h => nomatch h)
  | c :: l =>
      (AlmostFull.both (.later (fun x => riseOrReach (fun x => f x c) (f x c)))
        (amountsRise f l)).weaken (fun x y h d hd => by
          cases hd with
          | head => exact h.1
          | tail _ m => exact h.2 d m)

/-- Let `did i j` say that enough has been done between `i` and `j`. If it always comes to that,
then two moments with enough done between them stand in the relation. -/
theorem AlmostFull.meets {R : X → X → Prop} (h : AlmostFull R) (s : Nat → X)
    {did : Nat → Nat → Prop} (grows : ∀ {i j k}, did i j → j ≤ k → did i k)
    (comes : ∀ i, ∃ j, i < j ∧ did i j) :
    ∀ n, ∃ i j, n ≤ i ∧ i < j ∧ did i j ∧ R (s i) (s j) := by
  induction h with
  | now all =>
      intro n
      obtain ⟨j, hj, d⟩ := comes n
      exact ⟨n, j, Nat.le_refl _, hj, d, all _ _⟩
  | later _ ih =>
      intro n
      obtain ⟨k, hk, d⟩ := comes n
      obtain ⟨i, j, hi, hij, e, r⟩ := ih (s n) k
      exact r.elim (fun r => ⟨i, j, Nat.le_trans (Nat.le_of_lt hk) hi, hij, e, r⟩)
        (fun r => ⟨n, i, Nat.le_refl _, Nat.lt_of_lt_of_le hk hi, grows d hi, r⟩)

/-! ## 2. Acts and courses -/

/-- States that can be compared, and acts; from a larger state the same can be done and leaves no
less. -/
structure Doing (S : Type v) (A : Type w) where
  le : S → S → Prop
  same : ∀ s, le s s
  trans : ∀ {s t u}, le s t → le t u → le s u
  can : A → S → Prop
  after : A → S → S
  canUp : ∀ {a s t}, le s t → can a s → can a t
  afterUp : ∀ {a s t}, le s t → le (after a s) (after a t)

namespace Doing

variable (D : Doing S A)

/-- Where a finite course of acts leads. -/
def run : List A → S → S
  | [], s => s
  | a :: l, s => run l (D.after a s)

/-- Each act of the course can be done when its turn comes. -/
def Goes : List A → S → Prop
  | [], _ => True
  | a :: l, s => D.can a s ∧ Goes l (D.after a s)

/-- The state at each moment, when `does t` is what is done at moment `t`. -/
def state (s : S) (does : Nat → A) : Nat → S
  | 0 => s
  | t + 1 => D.after (does t) (state s does t)

/-- An unending history: at every moment the act can be done. -/
def Endless (s : S) (does : Nat → A) : Prop := ∀ t, D.can (does t) (D.state s does t)

/-- Something is done again and again. -/
def Again (task : A → Prop) (does : Nat → A) : Prop := ∀ n, ∃ t, n ≤ t ∧ task (does t)

/-- A round: a nonempty course that can be done and ends in a state at least as large as the one it
began in. -/
def Round (a : A) (l : List A) (s : S) : Prop := D.Goes (a :: l) s ∧ D.le s (D.run (a :: l) s)

theorem runUp : ∀ (l : List A) {s t : S}, D.le s t → D.le (D.run l s) (D.run l t)
  | [], _, _, h => h
  | _ :: l, _, _, h => runUp l (D.afterUp h)

theorem goesUp : ∀ (l : List A) {s t : S}, D.le s t → D.Goes l s → D.Goes l t
  | [], _, _, _, _ => trivial
  | _ :: l, _, _, h, k => ⟨D.canUp h k.1, goesUp l (D.afterUp h) k.2⟩

/-- What is done in the `n` moments from `i` on. -/
def stretch (does : Nat → A) (i : Nat) : Nat → List A
  | 0 => []
  | n + 1 => does i :: stretch does (i + 1) n

theorem stretchRun (s : S) (does : Nat → A) : ∀ n i,
    D.run (stretch does i n) (D.state s does i) = D.state s does (i + n)
  | 0, _ => rfl
  | n + 1, i => by
      show D.run (stretch does (i + 1) n) (D.state s does (i + 1)) = _
      rw [stretchRun s does n (i + 1), Nat.succ_add]; rfl

theorem stretchGoes {s : S} {does : Nat → A} (h : D.Endless s does) : ∀ n i,
    D.Goes (stretch does i n) (D.state s does i)
  | 0, _ => trivial
  | n + 1, i => ⟨h i, stretchGoes h n (i + 1)⟩

theorem inStretch (does : Nat → A) : ∀ {n i t}, i ≤ t → t < i + n → does t ∈ stretch does i n
  | 0, _, _, h, k => absurd (Nat.lt_of_le_of_lt h k) (Nat.lt_irrefl _)
  | n + 1, i, t, h, k => by
      cases Nat.lt_or_ge i t with
      | inl l => exact .tail _ (inStretch does l (by rw [Nat.succ_add]; exact k))
      | inr l => rw [Nat.le_antisymm l h]; exact .head _

theorem ofStretch (does : Nat → A) : ∀ {n i a}, a ∈ stretch does i n → ∃ t, i ≤ t ∧ does t = a
  | _ + 1, i, _, .head _ => ⟨i, Nat.le_refl _, rfl⟩
  | _ + 1, _, _, .tail _ h => by
      obtain ⟨t, ht, e⟩ := ofStretch does h
      exact ⟨t, Nat.le_of_succ_le ht, e⟩

/-! ## 3. A round can be done over and over -/

/-- What is still to be done before the next round begins. -/
def queue (first rest : List A) : Nat → List A
  | 0 => first
  | t + 1 => match queue first rest t with
    | [] => rest
    | _ :: q => q

/-- The next act: the first in the queue, or `a`, which opens the next round. -/
def next (a : A) : List A → A
  | [] => a
  | b :: _ => b

/-- Go there once, then do the round over and over. -/
def over (first : List A) (a : A) (rest : List A) (t : Nat) : A := next a (queue first rest t)

theorem queueStep {first rest q : List A} {b : A} {t : Nat} (h : queue first rest t = b :: q) :
    queue first rest (t + 1) = q := by
  show (match queue first rest t with | [] => rest | _ :: q => q) = q
  rw [h]

theorem queueOpens {first rest : List A} {t : Nat} (h : queue first rest t = []) :
    queue first rest (t + 1) = rest := by
  show (match queue first rest t with | [] => rest | _ :: q => q) = rest
  rw [h]

theorem overKeeps {first rest : List A} {a : A} {s : S} (go : D.Goes first s)
    (r : D.Round a rest (D.run first s)) : ∀ t,
    D.Goes (queue first rest t) (D.state s (over first a rest) t) ∧
      D.le (D.run first s) (D.run (queue first rest t) (D.state s (over first a rest) t))
  | 0 => ⟨go, D.same _⟩
  | t + 1 => by
      have ih := overKeeps go r t
      show D.Goes _ (D.after (next a (queue first rest t)) _) ∧
        D.le _ (D.run _ (D.after (next a (queue first rest t)) _))
      cases hq : queue first rest t with
      | nil =>
          rw [hq] at ih
          rw [queueOpens hq]
          exact ⟨(D.goesUp (a :: rest) ih.2 r.1).2, D.trans r.2 (D.runUp (a :: rest) ih.2)⟩
      | cons b q =>
          rw [hq] at ih
          rw [queueStep hq]
          exact ⟨ih.1.2, ih.2⟩

theorem overEndless {first rest : List A} {a : A} {s : S} (go : D.Goes first s)
    (r : D.Round a rest (D.run first s)) : D.Endless s (over first a rest) := by
  intro t
  have h := D.overKeeps go r t
  show D.can (next a (queue first rest t)) _
  cases hq : queue first rest t with
  | nil => rw [hq] at h; exact D.canUp h.2 r.1.1
  | cons b q => rw [hq] at h; exact h.1.1

theorem doneInTurn {first rest : List A} {a b : A} : ∀ (q : List A) (t : Nat),
    queue first rest t = q → b ∈ q → ∃ u, t ≤ u ∧ over first a rest u = b
  | [], _, _, m => nomatch m
  | c :: q, t, h, m => by
      cases m with
      | head => exact ⟨t, Nat.le_refl _, by show next a (queue first rest t) = _; rw [h]; rfl⟩
      | tail _ m =>
          obtain ⟨u, hu, e⟩ := doneInTurn q (t + 1) (queueStep h) m
          exact ⟨u, Nat.le_of_succ_le hu, e⟩

theorem empties {first rest : List A} : ∀ (q : List A) (t : Nat), queue first rest t = q →
    ∃ u, t ≤ u ∧ queue first rest u = []
  | [], t, h => ⟨t, Nat.le_refl _, h⟩
  | _ :: q, t, h => by
      obtain ⟨u, hu, e⟩ := empties q (t + 1) (queueStep h)
      exact ⟨u, Nat.le_of_succ_le hu, e⟩

theorem overAgain {first rest : List A} {a b : A} (h : b ∈ a :: rest) {task : A → Prop}
    (hb : task b) : Again task (over first a rest) := by
  intro n
  obtain ⟨t, ht, e⟩ := empties (first := first) (rest := rest) _ n rfl
  cases h with
  | head => exact ⟨t, ht, by show task (next a (queue first rest t)); rw [e]; exact hb⟩
  | tail _ m =>
      obtain ⟨u, hu, e'⟩ := doneInTurn (a := a) rest (t + 1) (queueOpens e) m
      exact ⟨u, Nat.le_trans ht (Nat.le_of_succ_le hu), by rw [e']; exact hb⟩

/-- Once the way there is done, only acts of the round are done. -/
theorem overOnly {first rest : List A} {a : A} : ∀ t,
    (∀ b, b ∈ queue first rest t → b ∈ a :: rest) ∨ (queue first rest t).length + t ≤ first.length
  | 0 => Or.inr (Nat.le_refl _)
  | t + 1 => by
      cases hq : queue first rest t with
      | nil => rw [queueOpens hq]; exact Or.inl (fun b h => .tail _ h)
      | cons c q =>
          rw [queueStep hq]
          cases overOnly (first := first) (rest := rest) (a := a) t with
          | inl h => rw [hq] at h; exact Or.inl (fun b m => h b (.tail _ m))
          | inr h =>
              rw [hq] at h
              refine Or.inr ?_
              show q.length + (t + 1) ≤ _
              rw [Nat.add_comm t 1, ← Nat.add_assoc]; exact h

/-! ## 4. What can go on -/

theorem allDone {does : Nat → A} (i : Nat) : ∀ tasks : List (A → Prop),
    (∀ task, task ∈ tasks → Again task does) →
      ∃ j, i < j ∧ ∀ task, task ∈ tasks → ∃ t, i ≤ t ∧ t < j ∧ task (does t)
  | [], _ => ⟨i + 1, Nat.lt_succ_self _, fun _ h => nomatch h⟩
  | task :: tasks, h => by
      obtain ⟨j, hj, d⟩ := allDone i tasks (fun q hq => h q (.tail _ hq))
      obtain ⟨t, ht, e⟩ := h task (.head _) i
      refine ⟨j + (t + 1), Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _), fun q hq => ?_⟩
      cases hq with
      | head => exact ⟨t, ht, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_add_left _ _), e⟩
      | tail _ m =>
          obtain ⟨u, hu, lu, eu⟩ := d q m
          exact ⟨u, hu, Nat.lt_of_lt_of_le lu (Nat.le_add_right _ _), eu⟩

/-- Arbitrarily late in a history that does each task again and again there is a round that does
them all. -/
theorem lateRound {s : S} {does : Nat → A} (h : D.Endless s does) {inside : S → Prop}
    (stays : ∀ t, inside (D.state s does t))
    (rises : AlmostFull (fun x y => inside x → inside y → D.le x y))
    (tasks : List (A → Prop)) (again : ∀ task, task ∈ tasks → Again task does) (n : Nat) :
    ∃ i k, n ≤ i ∧ D.Round (does i) (stretch does (i + 1) k) (D.state s does i) ∧
      ∀ task, task ∈ tasks → ∃ b, b ∈ does i :: stretch does (i + 1) k ∧ task b := by
  obtain ⟨i, j, hi, hij, d, r⟩ := rises.meets (D.state s does)
    (did := fun i j => ∀ task, task ∈ tasks → ∃ t, i ≤ t ∧ t < j ∧ task (does t))
    (fun d l task m => by
      obtain ⟨t, a, b, e⟩ := d task m
      exact ⟨t, a, Nat.lt_of_lt_of_le b l, e⟩)
    (fun i => allDone i tasks again) n
  obtain ⟨k, hk⟩ := Nat.le.dest hij
  have e : i + (k + 1) = j := by rw [← hk, Nat.succ_add]; rfl
  refine ⟨i, k, hi, ⟨D.stretchGoes h (k + 1) i, ?_⟩, fun task m => ?_⟩
  · have run := D.stretchRun s does (k + 1) i
    rw [e] at run
    show D.le _ (D.run (stretch does i (k + 1)) _)
    rw [run]
    exact r (stays i) (stays j)
  · obtain ⟨t, a, b, c⟩ := d task m
    exact ⟨does t, inStretch does (n := k + 1) a (by rw [e]; exact b), c⟩

theorem reaches (s : S) (does : Nat → A) (i : Nat) :
    D.run (stretch does 0 i) s = D.state s does i := by
  have h := D.stretchRun s does i 0
  rw [Nat.zero_add] at h
  exact h

theorem staysInside {s : S} {inside : S → Prop} (start : inside s)
    (stays : ∀ a t, inside t → D.can a t → inside (D.after a t)) {does : Nat → A}
    (h : D.Endless s does) : ∀ t, inside (D.state s does t)
  | 0 => start
  | t + 1 => stays _ _ (staysInside start stays h t) (h t)

/-- What can go on for ever, each of finitely many things done again and again, is what can reach a
round that does each of them. -/
theorem goesOnIff {s : S} {inside : S → Prop} (start : inside s)
    (stays : ∀ a t, inside t → D.can a t → inside (D.after a t))
    (rises : AlmostFull (fun x y => inside x → inside y → D.le x y)) (tasks : List (A → Prop)) :
    (∃ does, D.Endless s does ∧ ∀ task, task ∈ tasks → Again task does) ↔
      ∃ first a rest, D.Goes first s ∧ D.Round a rest (D.run first s) ∧
        ∀ task, task ∈ tasks → ∃ b, b ∈ a :: rest ∧ task b := by
  constructor
  · intro ⟨does, h, again⟩
    obtain ⟨i, k, _, r, d⟩ := D.lateRound h (D.staysInside start stays h) rises tasks again 0
    refine ⟨stretch does 0 i, does i, stretch does (i + 1) k, D.stretchGoes h i 0, ?_, d⟩
    rw [D.reaches]; exact r
  · intro ⟨first, a, rest, go, r, d⟩
    refine ⟨over first a rest, D.overEndless go r, fun task m => ?_⟩
    obtain ⟨b, hb, e⟩ := d task m
    exact overAgain hb e

/-- From this very state, one thing brings another with it: whatever does the first again and again
does the second again and again, exactly when every round within reach that does the first does the
second. -/
theorem comesWithIff {s : S} {inside : S → Prop} (start : inside s)
    (stays : ∀ a t, inside t → D.can a t → inside (D.after a t))
    (rises : AlmostFull (fun x y => inside x → inside y → D.le x y)) (one other : A → Prop) :
    (∀ does, D.Endless s does → Again one does → Again other does) ↔
      ∀ first a rest, D.Goes first s → D.Round a rest (D.run first s) →
        (∃ b, b ∈ a :: rest ∧ one b) → ∃ b, b ∈ a :: rest ∧ other b := by
  constructor
  · intro h first a rest go r ⟨c, hc, oc⟩
    obtain ⟨t, ht, e⟩ := h _ (D.overEndless go r) (overAgain hc oc) (first.length + 1)
    refine ⟨_, ?_, e⟩
    cases overOnly (first := first) (rest := rest) (a := a) t with
    | inr l =>
        exact absurd (Nat.lt_of_lt_of_le ht (Nat.le_trans (Nat.le_add_left _ _) l))
          (Nat.lt_irrefl _)
    | inl l =>
        show next a (queue first rest t) ∈ a :: rest
        cases hq : queue first rest t with
        | nil => exact .head _
        | cons c q => rw [hq] at l; exact l c (.head _)
  · intro h does e again n
    obtain ⟨i, k, hi, r, d⟩ := D.lateRound e (D.staysInside start stays e) rises [one]
      (fun _ m => by
        cases m with
        | head => exact again
        | tail _ m => exact nomatch m) n
    obtain ⟨b, hb, tb⟩ := h (stretch does 0 i) (does i) (stretch does (i + 1) k)
      (D.stretchGoes e i 0) (by rw [D.reaches]; exact r) (d one (.head _))
    obtain ⟨t, ht, eb⟩ := ofStretch does (n := k + 1) (i := i) hb
    exact ⟨t, Nat.le_trans hi ht, by rw [eb]; exact tb⟩

/-! ## 5. If it cannot go on, there is a date -/

theorem runsInside {inside : S → Prop}
    (stays : ∀ a t, inside t → D.can a t → inside (D.after a t)) :
    ∀ (l : List A) {s : S}, inside s → D.Goes l s → inside (D.run l s)
  | [], _, h, _ => h
  | _ :: l, _, h, g => runsInside stays l (stays _ _ h g.1) g.2

theorem oneDate {P : A → Nat → Prop} (up : ∀ {a n m}, n ≤ m → P a n → P a m) :
    ∀ l : List A, (∀ a, a ∈ l → ∃ n, P a n) → ∃ n, ∀ a, a ∈ l → P a n
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | a :: l, h => by
      obtain ⟨n, hn⟩ := h a (.head _)
      obtain ⟨m, hm⟩ := oneDate (P := P) up l (fun b hb => h b (.tail _ hb))
      refine ⟨n + m, fun b hb => ?_⟩
      cases hb with
      | head => exact up (Nat.le_add_right _ _) hn
      | tail _ k => exact up (Nat.le_add_left _ _) (hm b k)

/-- When all that can be done from each state is in some finite list and nothing can go on for ever
from this one, there is a number of moments that no course outlasts. -/
theorem hasADate {s : S} {inside : S → Prop} (start : inside s)
    (stays : ∀ a t, inside t → D.can a t → inside (D.after a t))
    (rises : AlmostFull (fun x y => inside x → inside y → D.le x y))
    (known : ∀ a t, inside t → D.can a t ∨ ¬ D.can a t)
    (choices : ∀ t, inside t → ∃ l : List A, ∀ a, D.can a t → a ∈ l)
    (ends : ¬ ∃ does, D.Endless s does) : ∃ n, ∀ l, D.Goes l s → l.length ≤ n := by
  have noRound : ∀ first a rest, D.Goes first s → D.Goes (a :: rest) (D.run first s) →
      ¬ D.le (D.run first s) (D.run (a :: rest) (D.run first s)) :=
    fun first a rest go g back => ends ⟨_, D.overEndless go ⟨g, back⟩⟩
  have main : ∀ {R : S → S → Prop}, AlmostFull R → ∀ s, inside s → (∀ first a rest, D.Goes first s →
      D.Goes (a :: rest) (D.run first s) →
        ¬ R (D.run first s) (D.run (a :: rest) (D.run first s))) →
      ∃ n, ∀ l, D.Goes l s → l.length ≤ n := by
    intro R h
    induction h with
    | now all =>
        intro s _ bad
        refine ⟨0, fun l g => ?_⟩
        cases l with
        | nil => exact Nat.le_refl _
        | cons a l => exact absurd (all _ _) (bad [] a l trivial g)
    | later _ ih =>
        intro s ins bad
        obtain ⟨l, hl⟩ := choices s ins
        obtain ⟨n, hn⟩ := oneDate (P := fun a n => D.can a s → ∀ k, D.Goes k (D.after a s) →
            k.length ≤ n) (fun le h can k g => Nat.le_trans (h can k g) le) l (fun a _ => by
          cases known a s ins with
          | inr no => exact ⟨0, fun can => absurd can no⟩
          | inl can =>
              obtain ⟨n, hn⟩ := ih s (D.after a s) (stays a s ins can) (fun first b rest go g r =>
                r.elim (bad (a :: first) b rest ⟨can, go⟩ g) (bad [] a first trivial ⟨can, go⟩))
              exact ⟨n, fun _ => hn⟩)
        refine ⟨n + 1, fun k g => ?_⟩
        cases k with
        | nil => exact Nat.zero_le _
        | cons a k => exact Nat.succ_le_succ (hn a (hl a g.1) g.1 k g.2)
  exact main rises s start (fun first a rest go g r => noRound first a rest go g
    (r (D.runsInside stays first start go)
      (D.runsInside stays (a :: rest) (D.runsInside stays first start go) g)))

/-! ## 6. Asking for more -/

/-- The same acts, each allowed only while something holds that more never spoils. -/
def only (keep : A → S → Prop) (up : ∀ {a s t}, D.le s t → keep a s → keep a t) : Doing S A :=
  { D with
    can := fun a s => keep a s ∧ D.can a s
    canUp := fun h k => ⟨up h k.1, D.canUp h k.2⟩ }

/-- Asking for more does not change where the acts lead: only what they do decides that. -/
theorem sameState {D D' : Doing S A} (same : D'.after = D.after) (s : S) (does : Nat → A) :
    ∀ t, D'.state s does t = D.state s does t
  | 0 => rfl
  | t + 1 => by
    show D'.after (does t) (D'.state s does t) = D.after (does t) (D.state s does t)
    rw [same, sameState same s does t]

end Doing

end Dao.Core.SelfKeeping.GoingOn
