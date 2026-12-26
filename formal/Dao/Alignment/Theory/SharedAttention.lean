import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.FiniteResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# One schedule for several concerns

**Main theorem.** `scheduleIff`: A single common schedule satisfies every concern sharing a reading if and only if the cumulative load never exceeds each due date.

A row can stand for a possible world, a concern in that world and one of
its deadlines. A reading is available before service starts. Rows with the
same reading must use one schedule, with no further feedback. At most one
channel can be served per slot. Every service can start immediately, and
its credit persists for all rows using that channel. Separate channels
consume separate slots. There is no claim here that a biological drive
has this form, or that the lower bounds, channels or readings are known.

The old seven conjuncts of `FullLivingMindLaw` have separate processes.
Here the action in `Observation.Response.Shared` is an actual sequence
of slots. A finite set of inequalities decides if such a rule exists.
-/

namespace Dao.Alignment.Theory.SharedAttention

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.FiniteResponse (findOrRefute)
open Dao.Core.Kernel.Observation.Response (Common Shared)

universe u v w
variable {S : Type u} {Q : Type v} {C : Type w}

/-- A slot may be left idle. Slot 0 counts toward deadline 1. -/
abbrev Schedule (C : Type w) := Nat → Option C

variable [DecidableEq C]

def credit : Option C → C → Nat
  | none, _ => 0
  | some i, c => if c = i then 1 else 0

def served (p : Schedule C) : Nat → C → Nat
  | 0, _ => 0
  | t + 1, c => served p t c + credit (p t) c

private theorem creditSome (i c : C) :
    credit (some i) c = if c = i then 1 else 0 := rfl

private theorem servedSucc (p : Schedule C) (t : Nat) (c : C) :
    served p (t + 1) c = served p t c + credit (p t) c := rfl

private theorem oneSlot (cs : List C) (distinct : Distinct cs) (a : Option C) :
    total cs (credit a) ≤ 1 := by
  cases a with
  | none => exact Nat.le_trans (Nat.le_of_eq (totalZero cs)) (Nat.zero_le _)
  | some i =>
    induction cs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      change credit (some i) c + total cs (credit (some i)) ≤ 1
      by_cases e : c = i
      · have zero : total cs (credit (some i)) = 0 := totalEqZero (by
          intro j mem
          exact if_neg (fun h : j = i => distinct.1 ((h.trans e.symm) ▸ mem)))
        rw [zero, creditSome, if_pos e]
        exact Nat.le_refl _
      · rw [creditSome, if_neg e, Nat.zero_add]
        exact ih distinct.2

private theorem servedBound (cs : List C) (distinct : Distinct cs) (p : Schedule C) :
    ∀ n, total cs (served p n) ≤ n
  | 0 => Nat.le_of_eq (totalZero cs)
  | n + 1 =>
    Nat.le_trans (Nat.le_of_eq (totalAdd (served p n) (credit (p n)) cs))
      (Nat.add_le_add (servedBound cs distinct p n) (oneSlot cs distinct (p n)))

private theorem servedMono (p : Schedule C) {m n : Nat} (le : m ≤ n) (c : C) :
    served p m c ≤ served p n c := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem samePast {p q : Schedule C} (n : Nat) (c : C)
    (same : ∀ i, i < n → p i = q i) : served p n c = served q n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [servedSucc, servedSucc, ih (fun i hi => same i (Nat.lt_succ_of_lt hi)), same n (Nat.lt_succ_self n)]

/-- Work backwards. If the target exceeds what was due one slot earlier,
reserve one such unit for the last slot. Otherwise leave that slot idle. -/
private theorem lastSlot (cs : List C)
    (lo hi : C → Nat) (n : Nat)
    (le : ∀ c, c ∈ cs → lo c ≤ hi c)
    (before : total cs lo ≤ n) (after : total cs hi ≤ n + 1) :
    ∃ a : Option C, ∃ prev : C → Nat, total cs prev ≤ n ∧
      ∀ c, c ∈ cs → lo c ≤ prev c ∧ prev c + credit a c = hi c := by
  match findOrRefute (fun c => lo c < hi c) cs with
  | .inr miss =>
    exact ⟨none, lo, before, fun c m =>
      ⟨Nat.le_refl _, Nat.le_antisymm (le c m) (Nat.ge_of_not_lt (miss.down c m))⟩⟩
  | .inl ⟨i, mem, lt⟩ =>
    let prev := fun c => if c = i then hi c - 1 else hi c
    have step : ∀ c, c ∈ cs → lo c ≤ prev c ∧ prev c + credit (some i) c = hi c := by
      intro c m
      by_cases e : c = i
      · subst c
        have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
        have recov := subAddCancel pos
        unfold prev
        rw [if_pos rfl, creditSome, if_pos rfl]
        exact ⟨leOfAddLeAddRight 1 (Nat.le_trans lt (Nat.le_of_eq recov.symm)), recov⟩
      · unfold prev
        rw [if_neg e, creditSome, if_neg e]
        exact ⟨le c m, rfl⟩
    refine ⟨some i, prev, ?_, step⟩
    have one : 1 ≤ total cs (credit (some i)) := by
      have h := leTotalOfMem (q := credit (some i)) mem
      rw [creditSome, if_pos rfl] at h
      exact h
    have sum : total cs prev + total cs (credit (some i)) = total cs hi :=
      (totalAdd prev (credit (some i)) cs).symm.trans
        (totalCongrOn (fun c m => (step c m).2))
    exact leOfAddLeAddRight 1 (Nat.le_trans (Nat.add_le_add_left one _)
      (Nat.le_trans (Nat.le_of_eq sum) after))

/-- Construct a schedule reaching the specified final vector while meeting
every earlier cumulative lower bound. No search through schedules. -/
private theorem realize (cs : List C) (low : Nat → C → Nat)
    (mono : ∀ t c, low t c ≤ low (t + 1) c)
    (room : ∀ t, total cs (low t) ≤ t) (n : Nat) (top : C → Nat)
    (fits : total cs top ≤ n) (enough : ∀ c, c ∈ cs → low n c ≤ top c) :
    ∃ p : Schedule C, (∀ c, c ∈ cs → served p n c = top c) ∧
      ∀ t, t ≤ n → ∀ c, c ∈ cs → low t c ≤ served p t c := by
  induction n generalizing top with
  | zero =>
    have zero : ∀ c, c ∈ cs → top c ≤ 0 := fun c m =>
      Nat.le_trans (leTotalOfMem m) fits
    refine ⟨fun _ => none, fun c m => Nat.le_antisymm (Nat.zero_le _) (zero c m), ?_⟩
    intro t ht c m
    cases ht
    exact Nat.le_trans (enough c m) (zero c m)
  | succ n ih =>
    obtain ⟨a, prev, cap, step⟩ := lastSlot cs (low n) top n
      (fun c m => Nat.le_trans (mono n c) (enough c m)) (room n) fits
    obtain ⟨p, final, prior⟩ := ih prev cap (fun c m => (step c m).1)
    let q := fun i => if i = n then a else p i
    have past : ∀ t, t ≤ n → ∀ c, served q t c = served p t c :=
      fun t ht c => samePast t c (fun _ lt => if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ht)))
    have finish : ∀ c, c ∈ cs → served q (n + 1) c = top c := by
      intro c m
      have last : q n = a := if_pos rfl
      rw [servedSucc, past n (Nat.le_refl _) c, final c m, last]
      exact (step c m).2
    refine ⟨q, finish, ?_⟩
    intro t ht c m
    cases Nat.lt_or_ge n t with
    | inl lt =>
      rw [Nat.le_antisymm ht lt, finish c m]
      exact enough c m
    | inr h => exact Nat.le_trans (prior t h c m) (Nat.le_of_eq (past t h c).symm)

variable (cs : List C) (due : S → Nat) (need : S → C → Nat)

/-- Row `s` requires these cumulative minima, all due within `due s` slots. -/
def meets (s : S) (p : Schedule C) : Prop :=
  ∀ c, c ∈ cs → need s c ≤ served p (due s) c

variable [DecidableEq Q] (see : S → Q)

/-- Maximum required credit on a channel across rows already due at the
given reading. Peaks on different channels can come from different rows. -/
def peak (z : Q) (t : Nat) (c : C) : List S → Nat
  | [] => 0
  | s :: rows =>
    if see s = z ∧ due s ≤ t then natMax (need s c) (peak z t c rows)
    else peak z t c rows

variable (rows : List S)

omit [DecidableEq C] in
private theorem peakCons (z : Q) (t : Nat) (c : C) (s : S) (ss : List S) :
    peak due need see z t c (s :: ss) =
      if see s = z ∧ due s ≤ t then natMax (need s c) (peak due need see z t c ss)
      else peak due need see z t c ss := rfl

omit [DecidableEq C] in
theorem peakLe (z : Q) (t : Nat) (c : C) (k : Nat) :
    peak due need see z t c rows ≤ k ↔
      ∀ s, s ∈ rows → see s = z → due s ≤ t → need s c ≤ k := by
  induction rows with
  | nil => exact ⟨fun _ _ m => (nomatch m), fun _ => Nat.zero_le _⟩
  | cons s rows ih =>
    by_cases hit : see s = z ∧ due s ≤ t
    · rw [peakCons, if_pos hit]
      refine ⟨?_, fun all => natMaxLe (all s (.head _) hit.1 hit.2)
        (ih.mpr (fun r m => all r (.tail s m)))⟩
      intro le r m
      cases m with
      | head => exact fun _ _ => Nat.le_trans (leNatMaxLeft _ _) le
      | tail _ rest => exact ih.mp (Nat.le_trans (leNatMaxRight _ _) le) r rest
    · rw [peakCons, if_neg hit]
      refine ⟨?_, fun all => ih.mpr (fun r m => all r (.tail s m))⟩
      intro le r m
      cases m with
      | head => exact fun eq d => (hit ⟨eq, d⟩).elim
      | tail _ rest => exact ih.mp le r rest

omit [DecidableEq C] in
private theorem reachesPeak (z : Q) (t : Nat) (c : C) (s : S) (m : s ∈ rows)
    (eq : see s = z) (le : due s ≤ t) :
    need s c ≤ peak due need see z t c rows :=
  (peakLe due need see rows z t c _).mp (Nat.le_refl _) s m eq le

/-- Distinct channels compete for slots. Service on the same channel
satisfies several lower bounds at once. -/
def load (z : Q) (t : Nat) : Nat :=
  total cs (fun c => peak due need see z t c rows)

/-- The lower bound from rows already due at `t` applies to every common schedule,
including ones that act on future needs in advance. -/
theorem loadLeServed {z : Q} {p : Schedule C}
    (ok : Common (· ∈ rows) see (meets cs due need) z p) (t : Nat) :
    load cs due need see rows z t ≤ total cs (served p t) :=
  totalLe cs fun c mc => (peakLe due need see rows z t c _).mpr
    (fun s m eq le => Nat.le_trans (ok s m eq c mc) (servedMono p le c))

omit [DecidableEq C] in
/-- Testing only listed deadlines suffices. Between two of them the
required work cannot grow. -/
private theorem allTimes
    (test : ∀ s, s ∈ rows → load cs due need see rows (see s) (due s) ≤ due s)
    (z : Q) (t : Nat) : load cs due need see rows z t ≤ t := by
  induction t with
  | zero =>
    match findOrRefute (fun s => see s = z ∧ due s = 0) rows with
    | .inl ⟨s, m, eq, d⟩ => exact eq ▸ d ▸ test s m
    | .inr miss =>
      have h : load cs due need see rows z 0 ≤ total cs (fun _ => 0) :=
        totalLe cs fun c _ => (peakLe due need see rows z 0 c _).mpr
          (fun s m eq le => (miss.down s m ⟨eq, Nat.le_antisymm le (Nat.zero_le _)⟩).elim)
      exact Nat.le_trans h (Nat.le_of_eq (totalZero cs))
  | succ t ih =>
    match findOrRefute (fun s => see s = z ∧ due s = t + 1) rows with
    | .inl ⟨s, m, eq, d⟩ => exact eq ▸ d ▸ test s m
    | .inr miss =>
      refine Nat.le_trans ?_ (Nat.le.step ih)
      apply totalLe cs
      intro c _
      apply (peakLe due need see rows z (t + 1) c _).mpr
      intro s m eq le
      cases Nat.lt_or_ge t (due s) with
      | inl lt => exact (miss.down s m ⟨eq, Nat.le_antisymm le lt⟩).elim
      | inr h => exact reachesPeak due need see rows z t c s m eq h

/-- One public rule exists iff every deadline fits the sum of channel
peaks on its reading. No a priori finite menu of schedules is needed. -/
theorem scheduleIff (distinct : Distinct cs) :
    Shared (· ∈ rows) see (meets cs due need) ↔
      ∀ s, s ∈ rows → load cs due need see rows (see s) (due s) ≤ due s := by
  constructor
  · rintro ⟨f, works⟩ s _
    have ok : Common (· ∈ rows) see (meets cs due need) (see s) (f (see s)) :=
      fun r m eq => eq ▸ works r m
    exact Nat.le_trans (loadLeServed cs due need see rows ok (due s))
      (servedBound cs distinct _ _)
  · intro test
    have localPlan : ∀ z, ∃ p, Common (· ∈ rows) see (meets cs due need) z p := by
      intro z
      let low := fun t c => peak due need see z t c rows
      have mono : ∀ t c, low t c ≤ low (t + 1) c := fun t c =>
        (peakLe due need see rows z t c _).mpr (fun s m eq le =>
          reachesPeak due need see rows z (t + 1) c s m eq (Nat.le.step le))
      have room := allTimes cs due need see rows test z
      let h := total rows due
      obtain ⟨p, _, prior⟩ := realize cs low mono room h (low h) (room h)
        (fun _ _ => Nat.le_refl _)
      exact ⟨p, fun s m eq c mc => Nat.le_trans
        (reachesPeak due need see rows z (due s) c s m eq (Nat.le_refl _))
        (prior (due s) (leTotalOfMem m) c mc)⟩
    -- Finite assembly avoids a choice principle over the reading type.
    suffices build : ∀ todo : List S, ∃ f : Q → Schedule C,
        ∀ s, s ∈ todo → s ∈ rows → meets cs due need s (f (see s)) by
      obtain ⟨f, hf⟩ := build rows
      exact ⟨f, fun s m => hf s m m⟩
    intro todo
    induction todo with
    | nil => exact ⟨fun _ _ => none, fun _ m => nomatch m⟩
    | cons s todo ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨p, hp⟩ := localPlan (see s)
      refine ⟨fun z => if z = see s then p else f z, ?_⟩
      intro r m mr
      change meets cs due need r (if see r = see s then p else f (see r))
      by_cases eq : see r = see s
      · rw [if_pos eq]
        exact hp r mr eq
      · rw [if_neg eq]
        cases m with
        | head => exact (eq rfl).elim
        | tail _ rest => exact hf r rest mr

/-- If acquiring the reading consumes the first `lag` slots, charge it
against each deadline. The load can still be computed on the original
timeline, even when several early deadlines now collapse to zero. -/
theorem waitIff (distinct : Distinct cs) (lag : Nat) :
    Shared (· ∈ rows) see (meets cs (fun s => due s - lag) need) ↔
      ∀ s, s ∈ rows → load cs due need see rows (see s) (due s) ≤ due s - lag := by
  refine (scheduleIff cs _ _ _ rows distinct).trans ⟨?_, ?_⟩
  · intro h s m
    refine Nat.le_trans ?_ (h s m)
    apply totalLe cs
    intro c _
    exact (peakLe due need see rows _ _ c _).mpr (fun r mr same le =>
      reachesPeak (fun i => due i - lag) need see rows _ _ c r mr same
        (Nat.sub_le_sub_right le lag))
  · intro h s m
    refine Nat.le_trans ?_ (h s m)
    apply totalLe cs
    intro c mc
    apply (peakLe _ need see rows _ _ c _).mpr
    intro r mr same le
    cases Nat.lt_or_ge (due s) lag with
    | inr ge =>
      exact reachesPeak due need see rows _ _ c r mr same
        (Nat.le_trans (leSubAddNat (due r) lag)
          (Nat.le_trans (Nat.add_le_add_right le lag) (Nat.le_of_eq (subAddCancel ge))))
    | inl lt =>
      -- If no time remains even in row s, any merged demand must be zero.
      have bound : need r c ≤ load cs due need see rows (see r) (due r) :=
        Nat.le_trans (reachesPeak due need see rows _ _ c r mr rfl (Nat.le_refl _))
          (leTotalOfMem (q := fun j => peak due need see (see r) (due r) j rows) mc)
      exact Nat.le_trans bound (Nat.le_trans (h r mr) (Nat.le_trans le
        (Nat.le_trans (Nat.le_of_eq (subEqZeroOfLe (Nat.le_of_lt lt))) (Nat.zero_le _))))

/-- Each possible world needs just one service on its own channel. The
remaining time must cover exactly the number of candidates still sharing
the reading, even though only one is actually required in each world. -/
theorem candidatesIff (distinct : Distinct cs) (read : C → Q) (deadline lag : Nat) :
    Shared (· ∈ cs) read (meets cs (fun _ => deadline - lag) (fun i => credit (some i))) ↔
      ∀ i, i ∈ cs → total cs (fun j => if read j = read i then 1 else 0) ≤ deadline - lag := by
  let need := fun i : C => credit (some i)
  let due := fun _ : C => deadline
  have count : ∀ i, load cs due need read cs (read i) deadline =
      total cs (fun j => if read j = read i then 1 else 0) := by
    intro i
    apply totalCongrOn
    intro j mj
    apply Nat.le_antisymm
    · apply (peakLe due need read cs _ _ j _).mpr
      intro r _ same _
      change credit (some r) j ≤ _
      by_cases e : j = r
      · subst j
        rw [creditSome, if_pos rfl, if_pos same]
        exact Nat.le_refl _
      · rw [creditSome, if_neg e]
        exact Nat.zero_le _
    · by_cases same : read j = read i
      · rw [if_pos same]
        have le := reachesPeak due need read cs (read i) deadline j j mj same (Nat.le_refl _)
        unfold need at le
        rw [creditSome, if_pos rfl] at le
        exact le
      · rw [if_neg same]
        exact Nat.zero_le _
  refine (waitIff cs due need read cs distinct lag).trans ⟨?_, ?_⟩
  · intro h i m
    rw [← count i]
    exact h i m
  · intro h i m
    rw [count i]
    exact h i m

/-- With two possibilities, free information saves the first deadline.
Paying one slot to learn the same fact misses it. With two slots one
can meet the obligation even without distinguishing the two worlds. -/
theorem firstDeadline :
    let works := fun (read : Bool → Bool) (d lag : Nat) =>
      Shared (· ∈ [false, true]) read
        (meets [false, true] (fun _ => d - lag) (fun i => credit (some i)))
    works id 1 0 ∧ ¬ works (fun _ => false) 1 0 ∧
      ¬ works id 1 1 ∧ works (fun _ => false) 2 0 := by
  have distinct : Distinct [false, true] := by
    refine ⟨?_, notMemNil, trivial⟩
    intro m
    cases m with | tail _ rest => exact notMemNil rest
  have test := candidatesIff [false, true] distinct (Q := Bool)
  refine ⟨(test id 1 0).mpr ?_, ?_, ?_, (test (fun _ => false) 2 0).mpr ?_⟩
  · intro i _
    cases i <;> exact Nat.le_refl _
  · intro h
    exact Nat.not_succ_le_self 1 ((test _ 1 0).mp h false (.head _))
  · intro h
    exact Nat.not_succ_le_zero 0 ((test _ 1 1).mp h false (.head _))
  · exact fun _ _ => Nat.le_refl _

end Dao.Alignment.Theory.SharedAttention
