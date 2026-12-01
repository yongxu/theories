import Becoming.DeadlineCore
import Becoming.IdentificationRuns
import Becoming.RenewalOpening

/-!
# When a changed law splits a kind

Two earlier classmates split exactly when some pair on their joint new orbit still shares
an earlier kind and the new reading distinguishes them or the new step sends them into
different earlier kinds. Here a kind is a class with equal future readings. The new
classes must refine the earlier ones. Locating the break from a split uses settled
earlier membership on the orbit and a finite separating reading. With decidably
comparable readings, uniform location from refuted agreement is equivalent to Markov's
principle for binary streams.

The orbit criterion uses `sameFuture_coarsest`. On numbered configurations with
decidable future equivalence and refining stage laws, naming each kind by its least
member makes recurring splits equivalent to a continually widening range of names.
`ReadingThrough.widening_with_only_zero_active` applies
`Reaching.keepsWidening_iff_kindsAriseOutside` to those names in a concrete population.
-/

namespace Becoming.Law

universe u v w

variable {S : Type u} {V : Type v} {W : Type w}
variable {before after : S → S} {old : S → V} {read : S → W}

/-- Under the stationary law, configurations have the same future exactly when
their present readings agree. -/
theorem sameFuture_id_iff (read : S → V) (x y : S) :
    SameFuture id read x y ↔ read x = read y :=
  ⟨fun h => h 0, sameFuture_coarsest.2.2 (fun a b => read a = read b)
    (fun _ _ h => h) (fun _ _ h => h) x y⟩

/-- The two courses give different readings at a supplied finite horizon. -/
def PartsAtSomeStep (next : S → S) (read : S → W) (x y : S) : Prop :=
  ∃ n, read (orbit next x n) ≠ read (orbit next y n)

/-- This pair still belongs to one earlier class, but either its readings differ
now or its successors belong to different earlier classes. -/
def ReadingOrStepPartsAt (E : S → S → Prop) (next : S → S) (read : S → W) (x y : S) : Prop :=
  E x y ∧ (read x ≠ read y ∨ ¬ E (next x) (next y))

/-- A reading or a step breaks the earlier class relation at some pair. -/
def ReadingOrStepParts (E : S → S → Prop) (next : S → S) (read : S → W) : Prop :=
  ∃ x y, ReadingOrStepPartsAt E next read x y

/-- Suppose the new futures retain all earlier distinctions. The two stages have
the same classes exactly when classmates agree on the new reading and the new step
carries earlier classmates to earlier classmates. No decisions about classes are used. -/
theorem sameKinds_iff_read_and_carry
    (retains : ∀ x y, SameFuture after read x y → SameFuture before old x y) :
    (∀ x y, SameFuture before old x y ↔ SameFuture after read x y) ↔
      (∀ x y, SameFuture before old x y → read x = read y) ∧
        KeepsRelation after (SameFuture before old) := by
  have formed := sameFuture_coarsest (next := after) (o := read)
  constructor
  · intro same
    exact ⟨fun x y h => formed.1 x y ((same x y).mp h),
      fun x y h => retains _ _ (formed.2.1 x y ((same x y).mp h))⟩
  · intro ⟨agree, carry⟩
    exact fun x y => ⟨formed.2.2 _ agree carry x y, retains x y⟩

/-- Suppose equal new futures imply E and the starts are E-related. Their new
futures agree exactly when every E-related pair along their joint orbit has
equal readings and E-related successors. No class decisions are required. -/
theorem sameFuture_iff_read_and_carry_on_orbit {E : S → S → Prop} {x y : S}
    (joined : E x y) (retains : ∀ a b, SameFuture after read a b → E a b) :
    SameFuture after read x y ↔ ∀ n, E (orbit after x n) (orbit after y n) →
      read (orbit after x n) = read (orbit after y n) ∧
      E (orbit after x (n + 1)) (orbit after y (n + 1)) := by
  have formed := sameFuture_coarsest (next := after) (o := read)
  constructor
  · exact fun same n _ => ⟨same n, retains _ _ (formed.2.1.run same (n + 1))⟩
  · intro along
    let reached := fun a b => ∃ n, a = orbit after x n ∧ b = orbit after y n ∧ E a b
    apply formed.2.2 reached _ _ x y ⟨0, rfl, rfl, joined⟩
    · rintro a b ⟨n, rfl, rfl, h⟩
      exact (along n h).1
    · rintro a b ⟨n, rfl, rfl, h⟩
      exact ⟨n + 1, rfl, rfl, (along n h).2⟩

/-- Given E-related starts, a differing reading at horizon h, and settled class
membership along their joint orbit through h, locate a break by h. Every pair through the
located position is related. Either its readings differ or its successors leave
E and a finite reading distinguishes those successors. -/
theorem break_by_separating_reading {E : S → S → Prop} {x y : S} {h : Nat}
    (joined : E x y)
    (settled : ∀ n, n ≤ h → Decided (E (orbit after x n) (orbit after y n)))
    (apart : read (orbit after x h) ≠ read (orbit after y h)) :
    ∃ n, n ≤ h ∧ (∀ j, j ≤ n → E (orbit after x j) (orbit after y j)) ∧
      (read (orbit after x n) ≠ read (orbit after y n) ∨
        ¬ E (orbit after x (n + 1)) (orbit after y (n + 1)) ∧
        PartsAtSomeStep after read (orbit after x (n + 1)) (orbit after y (n + 1))) := by
  let related n := E (orbit after x n) (orbit after y n)
  have check (n : Nat) : (n ≤ h → related n) ∨ ¬ related n := by
    cases Nat.lt_or_ge h n with
    | inl later => exact .inl (fun le => (Nat.not_lt_of_ge le later).elim)
    | inr byH => exact Or.imp (fun yes _ => yes) id (settled n byH)
  obtain all | ⟨k, byH, outside, prior⟩ := first_of_decided check h
  · exact ⟨h, Nat.le_refl _, fun j le => all j le le, .inl apart⟩
  · cases k with
    | zero => exact (outside joined).elim
    | succ k =>
      obtain ⟨d, rfl⟩ := Nat.le.dest byH
      refine ⟨k, Nat.le_trans (Nat.le_succ _) byH,
        fun j le => prior j (Nat.lt_succ_of_le le) (Nat.le_trans (Nat.le_succ_of_le le) byH),
        .inr ⟨outside, d, ?_⟩⟩
      exact fun eq => apart ((congrArg read (orbit_add after x (k + 1) d)).trans
        (eq.trans (congrArg read (orbit_add after y (k + 1) d)).symm))

/-- For any decided earlier relation, some related pair parts at a finite horizon
exactly when a related pair reads differently now, or its successors leave the
relation and a finite later reading distinguishes those successors. -/
theorem split_iff_read_or_visible_step {E : S → S → Prop}
    (settled : ∀ x y, E x y ∨ ¬ E x y) :
    (∃ x y, E x y ∧ PartsAtSomeStep after read x y) ↔
      ∃ x y, E x y ∧ (read x ≠ read y ∨
        (¬ E (after x) (after y)) ∧ PartsAtSomeStep after read (after x) (after y)) := by
  constructor
  · intro ⟨x, y, together, h, separate⟩
    obtain ⟨n, _, prior, cause⟩ := break_by_separating_reading (h := h) together
      (fun _ _ => settled _ _) separate
    exact ⟨_, _, prior n (Nat.le_refl _), cause⟩
  · rintro ⟨x, y, joined, now | ⟨_, n, later⟩⟩
    · exact ⟨x, y, joined, 0, now⟩
    · exact ⟨x, y, joined, n + 1, fun eq => later
        ((congrArg read (orbit_shift after x n)).symm.trans
          (eq.trans (congrArg read (orbit_shift after y n))))⟩

/-- Fix two earlier classmates and suppose new future equivalence refines the old.
Their new futures disagree exactly when a reading or step breaks an earlier class
at some pair on their own joint new orbit. To locate it, earlier membership along
this orbit must be settled and a refuted agreement of these starts must give a
finite separating reading. The return implication uses only refinement. -/
theorem split_iff_read_or_step_on_orbit {x y : S} (joined : SameFuture before old x y)
    (retains : ∀ a b, SameFuture after read a b → SameFuture before old a b)
    (settled : ∀ n, Decided (SameFuture before old (orbit after x n) (orbit after y n)))
    (visible : ¬ SameFuture after read x y → PartsAtSomeStep after read x y) :
    ¬ SameFuture after read x y ↔ ∃ n,
      ReadingOrStepPartsAt (SameFuture before old) after read (orbit after x n) (orbit after y n) := by
  constructor
  · intro split
    obtain ⟨h, apart⟩ := visible split
    obtain ⟨n, _, prior, now | ⟨outside, _⟩⟩ :=
      break_by_separating_reading joined (fun n _ => settled n) apart
    · exact ⟨n, prior n (Nat.le_refl _), .inl now⟩
    · exact ⟨n, prior n (Nat.le_refl _), .inr outside⟩
  · rintro ⟨n, earlier, broken⟩ same
    have kept := (sameFuture_iff_read_and_carry_on_orbit joined retains).mp same n earlier
    exact broken.elim (fun differ => differ kept.1) (fun outside => outside kept.2)

/-- Suppose later classes refine earlier ones. An earlier class splits exactly
when a new reading or a new step breaks an earlier class. To locate the break
from a split, earlier membership must be settled and a split pair must have a
finite separating reading. The reverse direction uses only refinement. -/
theorem strictRefinement_iff_read_or_step
    (retains : ∀ x y, SameFuture after read x y → SameFuture before old x y)
    (settled : ∀ x y, SameFuture before old x y ∨ ¬ SameFuture before old x y)
    (visible : ∀ x y, SameFuture before old x y → ¬ SameFuture after read x y →
      PartsAtSomeStep after read x y) :
    (∃ x y, SameFuture before old x y ∧ ¬ SameFuture after read x y) ↔
      ReadingOrStepParts (SameFuture before old) after read := by
  constructor
  · intro ⟨x, y, joined, split⟩
    obtain ⟨n, broken⟩ := (split_iff_read_or_step_on_orbit joined retains
      (fun _ => settled _ _) (visible x y joined)).mp split
    exact ⟨_, _, broken⟩
  · rintro ⟨x, y, joined, now | broken⟩
    · exact ⟨x, y, joined, fun same => now (same 0)⟩
    · exact ⟨x, y, joined, fun same =>
        broken (retains _ _ (sameFuture_coarsest.2.1 x y same))⟩

end Becoming.Law

namespace Becoming.Law

universe u v w

variable {S : Type u} {V : Type v} {W : Type w}

/-- Two members of a list of length N closed under the step have the same future
or differ at a horizon below N − 1, if reading equality is decided on the list. -/
theorem sameFuture_or_parts_before {next : S → S} {read : S → V} {l : List S}
    (closed : ∀ s, s ∈ l → next s ∈ l)
    (values : ∀ s t, s ∈ l → t ∈ l → Decided (read s = read t))
    {x y : S} (mem : x ∈ l) (mem' : y ∈ l) :
    SameFuture next read x y ∨
      ∃ n, n < l.length - 1 ∧ read (orbit next x n) ≠ read (orbit next y n) := by
  have compare (n : Nat) : Decided (read (orbit next x n) = read (orbit next y n)) :=
    values _ _ (orbit_held closed mem n) (orbit_held closed mem' n)
  cases Decided.exists_below (M := 0) (U := l.length - 1) (fun n _ _ => (compare n).not) with
  | inl found =>
    obtain ⟨n, _, early, parts⟩ := found
    exact .inr ⟨n, early, parts⟩
  | inr absent =>
    exact .inl ((sameFuture_iff_classes closed values mem mem').mpr fun n early =>
      (compare n).of_not_not fun parts => absent ⟨n, Nat.zero_le _, early, parts⟩)

/-- If one list holds all configurations, both readings have decided equality on
configurations, and new futures retain earlier distinctions, an earlier kind splits
exactly when the new reading or the new step breaks an earlier class. -/
theorem listed_strictRefinement_iff_read_or_step
    {before after : S → S} {old : S → V} {read : S → W}
    {l : List S} (world : ∀ s, s ∈ l)
    (oldValues : ∀ x y, Decided (old x = old y))
    (newValues : ∀ x y, Decided (read x = read y))
    (retains : ∀ x y, SameFuture after read x y → SameFuture before old x y) :
    (∃ x y, SameFuture before old x y ∧ ¬ SameFuture after read x y) ↔
      ReadingOrStepParts (SameFuture before old) after read := by
  apply strictRefinement_iff_read_or_step retains
  · intro x y
    obtain same | ⟨n, _, parts⟩ := sameFuture_or_parts_before
      (fun s _ => world (before s)) (fun s t _ _ => oldValues s t) (world x) (world y)
    · exact .inl same
    · exact .inr fun agree => parts (agree n)
  · intro x y _ split
    obtain same | ⟨n, _, parts⟩ := sameFuture_or_parts_before
      (fun s _ => world (after s)) (fun s t _ _ => newValues s t) (world x) (world y)
    · exact (split same).elim
    · exact ⟨n, parts⟩

end Becoming.Law

/-! For configurations indexed by natural numbers, name each class by its least
member. A refinement preserves every existing name and introduces one exactly
when it splits an old class. The index fixes a convention for names throughout
the course. The law and reading at each stage determine which names occur. -/

namespace Becoming.Law

variable {R R' : Type} {step step' : Nat → Nat} {read : Nat → R} {read' : Nat → R'}

/-- The least numbered configuration in a class of equal future readings. -/
def FirstOfKind (step : Nat → Nat) (read : Nat → R) (k : Nat) : Prop :=
  ∀ j, j < k → ¬ SameFuture step read j k

/-- With decidable equality of futures, each configuration has a representative
with the same future whose index is at most that of every class member. -/
theorem firstOfKind_exists [∀ x y, Decidable (SameFuture step read x y)] (x : Nat) :
    ∃ k, SameFuture step read k x ∧ FirstOfKind step read k := by
  let sees := fun j => decide (SameFuture step read j x)
  have yes : sees x = true := decide_eq_true (fun _ => rfl)
  obtain ⟨k, clear, hit⟩ := Clear.first_of_true sees yes
  have same : SameFuture step read k x := of_decide_eq_true hit
  have least (j : Nat) (member : SameFuture step read j x) : k ≤ j :=
    Nat.le_of_not_gt fun lt => Clear.not_both (Clear.false_before sees clear lt) (decide_eq_true member)
  exact ⟨k, same, fun j lt joined =>
    Nat.not_lt_of_ge (least j fun t => (joined t).trans (same t)) lt⟩

/-- With a stationary law, read x at zero and y at every positive index.
The class of one has a least member exactly when equality of x and y is settled. -/
theorem firstOfKind_at_one_iff_equality_decision {X : Type} (x y : X) :
    let reading : Nat → X := fun | 0 => x | _ + 1 => y
    (∃ k, SameFuture id reading k 1 ∧ FirstOfKind id reading k) ↔ (x = y ∨ x ≠ y) := by
  intro reading
  constructor
  · intro ⟨k, same, first⟩
    cases k with
    | zero => exact .inl (same 0)
    | succ k => exact .inr (fun eq => first 0 (Nat.zero_lt_succ _) ((sameFuture_id_iff reading _ _).mpr eq))
  · intro decision
    cases decision with
    | inl eq => exact ⟨0, (sameFuture_id_iff reading _ _).mpr eq, fun j lt => (Nat.not_lt_zero j lt).elim⟩
    | inr ne =>
      refine ⟨1, fun _ => rfl, fun j lt same => ?_⟩
      have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      subst j
      exact ne (same 0)

/-- Suppose each later class is contained in an earlier one, and the classes at
both stages have least members. A new least member appears exactly when an old
class contains a pair with unequal later futures. -/
theorem newFirstOfKind_iff_split
    (refines : ∀ x y, SameFuture step' read' x y → SameFuture step read x y)
    (earlier : ∀ x, ∃ k, SameFuture step read k x ∧ FirstOfKind step read k)
    (later : ∀ x, ∃ k, SameFuture step' read' k x ∧ FirstOfKind step' read' k) :
    (∃ k, FirstOfKind step' read' k ∧ ¬ FirstOfKind step read k) ↔
      ∃ x y, SameFuture step read x y ∧ ¬ SameFuture step' read' x y := by
  constructor
  · intro ⟨k, first, fresh⟩
    obtain ⟨j, same, oldFirst⟩ := earlier k
    have le : j ≤ k := Nat.le_of_not_gt fun lt => oldFirst k lt (fun t => (same t).symm)
    have lt := Nat.lt_of_le_of_ne le (fun h => fresh (h ▸ oldFirst))
    exact ⟨j, k, same, first j lt⟩
  · intro ⟨x, y, same, split⟩
    obtain ⟨i, ix, firstI⟩ := later x
    obtain ⟨j, jy, firstJ⟩ := later y
    have apart : i ≠ j := by
      intro eq
      subst j
      exact split fun t => (ix t).symm.trans (jy t)
    have old : SameFuture step read i j :=
      fun t => (refines i x ix t).trans ((same t).trans (refines j y jy t).symm)
    cases Nat.lt_or_ge i j with
    | inl lt => exact ⟨j, firstJ, fun first => first i lt old⟩
    | inr ge => exact ⟨i, firstI, fun first =>
        first j (Nat.lt_of_le_of_ne ge apart.symm) (fun t => (old t).symm)⟩

end Becoming.Law

namespace Becoming.Reaching

/-- For a retained family with decidable admissions and decidable kind equality,
the admissions keep widening exactly when an admission arises arbitrarily late
outside each finite list. Activity here means admission at that same stage. -/
theorem keepsWidening_iff_admissions_arise_outside {K : Type} [DecidableEq K]
    {Q : Nat → K → Prop} [∀ k n, Decidable (Q n k)]
    (retain : ∀ n d k, Q n k → Q (n + d) k) :
    KeepsWidening Q ↔ KindsAriseOutside (fun k n => Q n k) id := by
  constructor
  · intro widened ks N
    obtain ⟨d, k, yes, no, outside⟩ := widened.opens_outside ks N
    obtain ⟨t, late, _, arose⟩ := arises_within (p := fun n => Q n k)
      (Nat.le_add_right N d) no yes
    exact ⟨t, k, late, outside, arose⟩
  · intro fresh
    refine ⟨retain, fun n => ?_⟩
    obtain ⟨t, k, late, _, before, after⟩ := fresh [] n
    obtain ⟨d, rfl⟩ := Nat.le.dest late
    exact ⟨d + 1, k, after, fun was => before (retain n d k was)⟩

end Becoming.Reaching

namespace Becoming.Law

/-- For a family of decidable future equivalences on numbered configurations,
suppose every later class refines the earlier classes. The least members keep
widening exactly when some old class splits after every stage, and exactly when
least members arise arbitrarily late outside every finite list of indices. -/
theorem firstOfKind_opening {V : Nat → Type} {next : Nat → Nat → Nat} {reading : (n : Nat) → Nat → V n}
    [∀ n x y, Decidable (SameFuture (next n) (reading n) x y)]
    (refines : ∀ n d x y, SameFuture (next (n + d)) (reading (n + d)) x y →
      SameFuture (next n) (reading n) x y) :
    let named := fun n => FirstOfKind (next n) (reading n)
    (Reaching.KeepsWidening named ↔ ∀ n, ∃ d x y, SameFuture (next n) (reading n) x y ∧
      ¬ SameFuture (next (n + d)) (reading (n + d)) x y) ∧
    (Reaching.KeepsWidening named ↔ KindsAriseOutside (fun k n => named n k) id) := by
  intro named
  have retain (n d k : Nat) (first : named n k) : named (n + d) k :=
    fun j lt h => first j lt (refines n d j k h)
  letI (k n : Nat) : Decidable (named n k) := by
    change Decidable (∀ j, j < k → ¬ SameFuture (next n) (reading n) j k)
    infer_instance
  have bridge (n d : Nat) := newFirstOfKind_iff_split (refines n d) firstOfKind_exists firstOfKind_exists
  constructor
  · constructor
    · intro widened n
      obtain ⟨d, k, yes, no⟩ := widened.2 n
      exact ⟨d, (bridge n d).mp ⟨k, yes, no⟩⟩
    · intro splits
      refine ⟨retain, fun n => ?_⟩
      obtain ⟨d, witness⟩ := splits n
      exact ⟨d, (bridge n d).mpr witness⟩
  · exact Reaching.keepsWidening_iff_admissions_arise_outside retain

namespace MovedClass

/-- Zero and one have fixed readings. Every larger number reads the stage's bit. -/
def stageReading (stage : Bool) : Nat → Bool
  | 0 => false
  | 1 => true
  | _ + 2 => stage

/-- With a stationary law at both stages, future equivalence is decided by a
Boolean comparison. Changing the reading of the tail splits 0 from 2 and merges
1 with 2, while the least members at both stages are exactly 0 and 1. -/
theorem split_with_same_first_members :
    (∀ b x, ∃ k, SameFuture id (stageReading b) k x ∧ FirstOfKind id (stageReading b) k) ∧
    SameFuture id (stageReading false) 0 2 ∧ ¬ SameFuture id (stageReading true) 0 2 ∧
    SameFuture id (stageReading true) 1 2 ∧ ¬ SameFuture id (stageReading false) 1 2 ∧
    ∀ b k, FirstOfKind id (stageReading b) k ↔ k ≤ 1 := by
  letI (b : Bool) (x y : Nat) : Decidable (SameFuture id (stageReading b) x y) :=
    decidable_of_iff _ (sameFuture_id_iff (stageReading b) x y).symm
  refine ⟨fun _ => firstOfKind_exists, (sameFuture_id_iff _ _ _).mpr rfl, fun h => Bool.noConfusion (h 0),
    (sameFuture_id_iff _ _ _).mpr rfl, fun h => Bool.noConfusion (h 0), ?_⟩
  intro b k
  cases k with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ j lt => (Nat.not_lt_zero j lt).elim⟩
  | succ k =>
    cases k with
    | zero =>
      refine ⟨fun _ => Nat.le_refl _, fun _ j lt same => ?_⟩
      have eq := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      subst j
      exact Bool.noConfusion (same 0)
    | succ k =>
      refine ⟨fun first => ?_, fun le =>
        (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) le)).elim⟩
      cases b with
      | false => exact (first 0 (Nat.zero_lt_succ _) ((sameFuture_id_iff _ _ _).mpr rfl)).elim
      | true => exact (first 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) ((sameFuture_id_iff _ _ _).mpr rfl)).elim

end MovedClass

end Becoming.Law

namespace Becoming.Law

/-- On numbered configurations with decidable future equivalence at each stage,
suppose each step of the stage sequence retains earlier distinctions. Suppose two
classmates that split at the next stage give different readings at some finite
horizon there. Least members arise arbitrarily late outside each finite list
exactly when arbitrarily late changes to the reading or step break a class of
the immediately preceding stage. -/
theorem firstOfKind_arises_iff_read_or_step {V : Nat → Type} {next : Nat → Nat → Nat}
    {read : (n : Nat) → Nat → V n} [∀ n x y, Decidable (SameFuture (next n) (read n) x y)]
    (retains : ∀ t x y, SameFuture (next (t + 1)) (read (t + 1)) x y →
      SameFuture (next t) (read t) x y)
    (visible : ∀ t x y, SameFuture (next t) (read t) x y →
      ¬ SameFuture (next (t + 1)) (read (t + 1)) x y →
      PartsAtSomeStep (next (t + 1)) (read (t + 1)) x y) :
    KindsAriseOutside (fun k n => FirstOfKind (next n) (read n) k) id ↔
      ∀ N, ∃ t, N ≤ t ∧ ReadingOrStepParts (SameFuture (next t) (read t))
        (next (t + 1)) (read (t + 1)) := by
  have across (n d x y : Nat) : SameFuture (next (n + d)) (read (n + d)) x y →
      SameFuture (next n) (read n) x y := by
    induction d with
    | zero => exact fun h => h
    | succ d ih => exact fun h => ih (retains (n + d) x y h)
  have atStep (t : Nat) := strictRefinement_iff_read_or_step (retains t)
    (fun x y => Decidable.em (SameFuture (next t) (read t) x y)) (visible t)
  constructor
  · intro fresh N
    obtain ⟨t, k, late, _, absent, present⟩ := fresh [] N
    have split := (newFirstOfKind_iff_split (retains t) firstOfKind_exists firstOfKind_exists).mp
      ⟨k, present, absent⟩
    exact ⟨t, late, (atStep t).mp split⟩
  · intro changes
    obtain ⟨bySplit, byArising⟩ := firstOfKind_opening across
    apply byArising.mp ∘ bySplit.mpr
    intro n
    obtain ⟨t, late, broken⟩ := changes n
    obtain ⟨d, rfl⟩ := Nat.le.dest late
    obtain ⟨x, y, together, split⟩ := (atStep (n + d)).mpr broken
    exact ⟨d + 1, x, y, across n d x y together, split⟩

end Becoming.Law

namespace Becoming.LocatingKindChange

inductive Place where
  | stay | leave | arrive

/-- Only arrival reads true. -/
def reading : Place → Bool
  | .stay | .leave => false
  | .arrive => true

/-- One place changes to arrival while the other two keep their reading. -/
def step : Place → Place
  | .stay => .stay
  | .leave | .arrive => .arrive

/-- The earlier law was stationary and read the two supplied values. -/
abbrev Earlier {X : Type u} (x y : X) : Place → Place → Prop :=
  Law.SameFuture id (fun s => if reading s then y else x)

/-- For any two values, the new futures retain earlier distinctions and expose
every difference by a finite reading. Two earlier classmates part after one step.
Locating a pair where the new reading or step breaks the earlier class is equivalent
to settling whether the supplied values agree. -/
theorem locating_split_iff_equality_decision {X : Type u} (x y : X) :
    (∀ a b, Law.SameFuture step reading a b → Earlier x y a b) ∧
    (∀ a b, ¬ Law.SameFuture step reading a b → Law.PartsAtSomeStep step reading a b) ∧
    Earlier x y .stay .leave ∧
    reading (Law.orbit step .stay 1) ≠ reading (Law.orbit step .leave 1) ∧
    (Law.ReadingOrStepParts (Earlier x y) step reading ↔ (x = y ∨ x ≠ y)) := by
  let value := fun bit : Bool => if bit then y else x
  have stationary (a b : Place) := (Law.sameFuture_id_iff (fun s => value (reading s)) a b).mpr
  have exposed (a b : Place) (apart : ¬ Law.SameFuture step reading a b) :
      Law.PartsAtSomeStep step reading a b := by
    cases a <;> cases b <;>
      first | exact (apart (fun _ => rfl)).elim | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  refine ⟨fun a b same => stationary a b (congrArg value (same 0)), exposed,
    stationary _ _ rfl, by decide, ?_⟩
  constructor
  · rintro ⟨a, b, same, different | broken⟩
    · left
      cases a <;> cases b <;>
        first | exact (different rfl).elim | exact same 0 | exact (same 0).symm
    · right
      intro eq
      apply broken
      apply stationary
      cases a <;> cases b <;> first | rfl | exact eq | exact eq.symm
  · intro decision
    cases decision with
    | inl eq => exact ⟨.stay, .arrive, stationary _ _ eq, .inl (by decide)⟩
    | inr ne => exact ⟨.stay, .leave, stationary _ _ rfl, .inr (fun same => ne (same 0))⟩

/-- Advance the reading position while retaining which course reads the stream. -/
def advance (s : Nat × Bool) : Nat × Bool := (s.1 + 1, s.2)

/-- One course reads the stream and the other always reads false. -/
def streamReading (b : Nat → Bool) (s : Nat × Bool) : Bool :=
  if s.2 then b s.1 else false

/-- The earlier reading is constant on all configurations. -/
abbrev Unread := Law.SameFuture id (fun _ : Nat × Bool => ())

/-- Given a binary stream whose being everywhere false is refuted, the two starts
have different new futures. All configurations were earlier classmates. Locating
a reading or step that breaks the class is equivalent to finding a true entry. -/
theorem locating_stream_split_iff_true {b : Nat → Bool} (refuted : ¬ ∀ n, b n = false) :
    (∀ s t, Unread s t) ∧
    ¬ Law.SameFuture advance (streamReading b) (0, true) (0, false) ∧
    (Law.ReadingOrStepParts Unread advance (streamReading b) ↔ ∃ n, b n = true) := by
  have orbit (on : Bool) (n : Nat) : Law.orbit advance (0, on) n = (n, on) := by
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg advance ih
  have seen (s : Nat × Bool) (h : streamReading b s = true) : b s.1 = true := by
    cases s with
    | mk n on => cases on <;> first | exact Bool.noConfusion h | exact h
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro same
    apply refuted
    intro n
    have h := same n
    rw [orbit true n, orbit false n] at h
    exact h
  · constructor
    · rintro ⟨s, t, _, differ | broken⟩
      · cases hs : streamReading b s with
        | true => exact ⟨_, seen s hs⟩
        | false =>
          cases ht : streamReading b t with
          | true => exact ⟨_, seen t ht⟩
          | false => exact (differ (hs.trans ht.symm)).elim
      · exact (broken (fun _ => rfl)).elim
    · rintro ⟨n, hit⟩
      exact ⟨(n, true), (n, false), fun _ => rfl, .inl (fun eq => Bool.noConfusion (hit.symm.trans eq))⟩

/-- Uniformly locating a local break on the joint orbit of two earlier classmates
from refuted future agreement is equivalent to Markov's principle for binary
streams. Earlier membership is settled along that orbit, and each comparison
of the two readings there is decidable. Finding a break requires no refinement. -/
theorem locating_splits_iff_markov :
    (∀ {S V W : Type} (before after : S → S) (old : S → V) (read : S → W) (x y : S),
      Law.SameFuture before old x y →
      (∀ n, Decided (Law.SameFuture before old (Law.orbit after x n) (Law.orbit after y n))) →
      (∀ n, Decidable (read (Law.orbit after x n) = read (Law.orbit after y n))) →
      ¬ Law.SameFuture after read x y → ∃ n, Law.ReadingOrStepPartsAt
        (Law.SameFuture before old) after read (Law.orbit after x n) (Law.orbit after y n)) ↔ Markov := by
  constructor
  · intro locate b refuted
    obtain ⟨unread, separate, found⟩ := locating_stream_split_iff_true refuted
    obtain ⟨n, broken⟩ := locate id advance (fun _ => ()) (streamReading b) (0, true) (0, false)
      (unread _ _) (fun _ => .inl (unread _ _)) (fun _ => inferInstance) separate
    exact found.mp ⟨_, _, broken⟩
  · intro markov S V W before after old read x y joined settled compare separate
    let value (s : S) (n : Nat) := read (Law.orbit after s n)
    letI (n : Nat) : Decidable (value x n = value y n) := compare n
    let differs (n : Nat) := decide (value x n ≠ value y n)
    have refuted : ¬ ∀ n, differs n = false := by
      intro none
      apply separate
      intro n
      cases compare n with
      | isTrue equal => exact equal
      | isFalse apart => exact (of_decide_eq_false (none n) apart).elim
    obtain ⟨n, hit⟩ := markov differs refuted
    obtain ⟨k, _, prior, now | ⟨outside, _⟩⟩ :=
      Law.break_by_separating_reading (h := n) (read := read) joined (fun j _ => settled j)
        (of_decide_eq_true hit)
    · exact ⟨k, prior k (Nat.le_refl _), .inl now⟩
    · exact ⟨k, prior k (Nat.le_refl _), .inr outside⟩

end Becoming.LocatingKindChange

/-! # Changing what a pair carries or what is read

The old law leaves both bits fixed and reads the first. Its replacements
distinguish retaining the old classes, splitting one, and losing a distinction.
-/

namespace Becoming.ChangedKindCases

open Law

abbrev Bits := Bool × Bool
abbrev Old := SameFuture (id : Bits → Bits) Prod.fst
abbrev low : Bits := (false, false)
abbrev hidden : Bits := (false, true)
abbrev seen : Bits := (true, false)

/-- Reading both bits with the stationary law retains the old distinctions and
carries every old class. The second bit splits an old class at step zero. -/
theorem reading_separates_now :
    (∀ x y : Bits, SameFuture id id x y → Old x y) ∧
    KeepsRelation id Old ∧ Old low hidden ∧ orbit id low 0 ≠ orbit id hidden 0 :=
  ⟨fun _ _ h => (sameFuture_id_iff Prod.fst _ _).mpr (congrArg Prod.fst (h 0)),
   fun _ _ h => h, (sameFuture_id_iff Prod.fst _ _).mpr rfl, by decide⟩

/-- Still reading the first bit, swapping the bits retains the old distinctions
and agrees now on each old class. The swap splits one class at step one. -/
theorem exchanged_bits_separate_later :
    (∀ x y : Bits, SameFuture Prod.swap Prod.fst x y → Old x y) ∧
    (∀ x y : Bits, Old x y → x.1 = y.1) ∧ Old low hidden ∧
    (orbit Prod.swap low 1).1 ≠ (orbit Prod.swap hidden 1).1 :=
  ⟨fun _ _ h => (sameFuture_id_iff Prod.fst _ _).mpr (h 0), fun _ _ h => h 0,
   (sameFuture_id_iff Prod.fst _ _).mpr rfl, by decide⟩

/-- On Boolean pairs, swap the bits and read a constant. Membership in the old
classes is settled, and every split pair would have a finite witness since all
new futures agree. The swap separates two successors in the old classification
while losing an old distinction and producing no new one. -/
theorem exchange_without_reading :
    let read := fun _ : Bits => ()
    (∀ x y, Old x y ∨ ¬ Old x y) ∧
    (∀ x y, Old x y → ¬ SameFuture Prod.swap read x y → PartsAtSomeStep Prod.swap read x y) ∧
    ReadingOrStepParts Old Prod.swap read ∧ (∀ x y, SameFuture Prod.swap read x y) ∧
    ¬ Old low seen := by
  intro read
  have allSame (x y : Bits) : SameFuture Prod.swap read x y := fun _ => rfl
  refine ⟨fun x y => ?_, fun x y _ broken => (broken (allSame x y)).elim,
    ⟨low, hidden, (sameFuture_id_iff _ _ _).mpr rfl,
      .inr (fun h => Bool.noConfusion (h 0))⟩, allSame, fun h => Bool.noConfusion (h 0)⟩
  exact if eq : x.1 = y.1 then .inl ((sameFuture_id_iff _ _ _).mpr eq)
    else .inr (fun h => eq (h 0))

def turnHidden (x : Bits) : Bits := (x.1, !x.2)
def readOpposite (x : Bits) : Bool := !x.1

/-- Turning the hidden bit and reversing the first-bit reading changes both
the step and its reading at the displayed configuration. Every class stays intact. -/
theorem change_keeps_classes :
    turnHidden low ≠ low ∧ readOpposite low ≠ low.1 ∧
    ∀ x y : Bits, Old x y ↔ SameFuture turnHidden readOpposite x y := by
  refine ⟨by decide, by decide, fun x y => ⟨?_, ?_⟩⟩
  · exact fun h => (sameFuture_coarsest (next := turnHidden) (o := readOpposite)).2.2
      (fun a b => a.1 = b.1) (fun _ _ eq => congrArg Bool.not eq) (fun _ _ eq => eq)
      x y (h 0)
  · exact fun h => (sameFuture_id_iff Prod.fst _ _).mpr
      ((Bool.not_not x.1).symm.trans ((congrArg Bool.not (h 0)).trans (Bool.not_not y.1)))

/-- The old stationary reading is constant. Advancing and reading the predecessor
separates 0 and 1 at step one. Neither local defect holds at their start, and
their own first successors exhibit the reading defect. Old membership is settled,
refinement holds, and every pair of different new futures separates at step one. -/
theorem split_first_appears_later :
    let E := SameFuture (id : Nat → Nat) (fun _ => ())
    (∀ x y, SameFuture Nat.succ Nat.pred x y → E x y) ∧
    (∀ x y, E x y ∨ ¬ E x y) ∧
    (∀ x y, ¬ SameFuture Nat.succ Nat.pred x y →
      Nat.pred (orbit Nat.succ x 1) ≠ Nat.pred (orbit Nat.succ y 1)) ∧
    E 0 1 ∧ PartsAtSomeStep Nat.succ Nat.pred 0 1 ∧
    ¬ ReadingOrStepPartsAt E Nat.succ Nat.pred 0 1 ∧
    ReadingOrStepPartsAt E Nat.succ Nat.pred (orbit Nat.succ 0 1) (orbit Nat.succ 1 1) := by
  intro E
  have joined (x y : Nat) : E x y := fun _ => rfl
  have later : Nat.pred (orbit Nat.succ 0 1) ≠ Nat.pred (orbit Nat.succ 1 1) := by decide
  refine ⟨fun x y _ => joined x y, fun x y => .inl (joined x y), ?_,
    joined 0 1, ⟨1, later⟩, ?_, ⟨joined _ _, .inl later⟩⟩
  · intro x y split h
    have eq : x = y := h
    cases eq
    exact split (fun _ => rfl)
  · rintro ⟨_, now | leaves⟩
    · exact now rfl
    · exact leaves (joined _ _)

end Becoming.ChangedKindCases

namespace Becoming.Law.ReadingThrough

/-- At stage n the reading distinguishes each configuration below n and groups the tail. -/
def read (n x : Nat) : Option Nat := if x < n then some x else none

/-- At stage n the least members of the classes are exactly the configurations through n. -/
theorem first_iff (n k : Nat) : FirstOfKind id (read n) k ↔ k ≤ n := by
  constructor
  · intro first
    apply Nat.le_of_not_gt
    intro lt
    apply first n lt
    exact (sameFuture_id_iff (read n) n k).mpr ((if_neg (Nat.lt_irrefl n)).trans
      (if_neg (Nat.not_lt_of_ge (Nat.le_of_lt lt))).symm)
  · intro le j lt same
    have atJ : read n j = some j := if_pos (Nat.lt_of_lt_of_le lt le)
    have equal := atJ.symm.trans ((sameFuture_id_iff (read n) j k).mp same)
    cases Nat.decLt k n with
    | isTrue below =>
      exact Nat.ne_of_lt lt (Option.some.inj (equal.trans (if_pos below)))
    | isFalse above =>
      have impossible : some j = (none : Option Nat) := equal.trans (if_neg above)
      nomatch impossible

/-- Each stage retains earlier distinctions and separates n from n+1 across its next step.
Its least names keep widening and arise outside every finite list. A population holding
only zero is decidable with finite activity and possible-name covers, and admits every
arising. It misses the class named one, and none of its names arises. -/
theorem widening_with_only_zero_active :
    let Q := fun n => FirstOfKind id (read n)
    let active := fun a (_ : Nat) => a = (0 : Nat)
    (∀ n d x y, SameFuture id (read (n + d)) x y → SameFuture id (read n) x y) ∧
    (∀ n, SameFuture id (read n) n (n+1) ∧ ¬ SameFuture id (read (n+1)) n (n+1)) ∧
    Reaching.KeepsWidening Q ∧ KindsAriseOutside (fun a t => Q t a) id ∧
    (∀ t a, active a t → a ∈ [0]) ∧
    (∀ n, ∃ ks : List Nat, ∀ k, Q n k → k ∈ ks) ∧ AdmitsArisings Q active id ∧
    ¬ RealizesKinds Q active id ∧ ¬ KindsAriseOutside active id := by
  dsimp only
  have earlier (n d z : Nat) : (read (n + d) z).bind (read n) = read n z := by
    cases Nat.decLt z (n + d) with
    | isTrue h => rw [show read (n + d) z = some z from if_pos h] <;> rfl
    | isFalse h =>
      rw [show read (n + d) z = none from if_neg h,
        show read n z = none from if_neg (fun lt => h (Nat.lt_of_lt_of_le lt (Nat.le_add_right n d)))] <;> rfl
  have finite (n : Nat) := fun k (h : FirstOfKind id (read n) k) =>
    mem_downFrom ((first_iff n k).mp h)
  have widens : Reaching.KeepsWidening (fun n => FirstOfKind id (read n)) :=
    ⟨fun n d k h => (first_iff _ k).mpr (Nat.le_trans ((first_iff n k).mp h) (Nat.le_add_right n d)),
     fun n => ⟨1, n + 1, (first_iff _ _).mpr (Nat.le_refl _),
       fun h => Nat.not_succ_le_self n ((first_iff _ _).mp h)⟩⟩
  letI : ∀ a t, Decidable (FirstOfKind id (read t) a) :=
    fun a t => decidable_of_iff _ (first_iff t a).symm
  have fresh := (Reaching.keepsWidening_iff_kindsAriseOutside (Q := fun n => FirstOfKind id (read n))
    (p := fun a t => FirstOfKind id (read t) a) (kind := id) (l := downFrom)
    finite (fun n => ⟨downFrom n, finite n⟩)
    (fun n k q => ⟨n, k, q, rfl⟩)
    (fun t _ arose => ⟨t + 1, arose.2⟩)).mp widens
  refine ⟨?_, ?_, widens, fresh.2, fun _ _ eq => ListTests.mem_singleton_iff.mpr eq,
    fun n => ⟨downFrom n, finite n⟩, fun _ _ h => (h.1 h.2).elim, ?_, ?_⟩
  · intro n d x y same
    exact (sameFuture_id_iff (read _) _ _).mpr ((earlier n d x).symm.trans
      ((congrArg (fun r : Option Nat => r.bind (read n)) (same 0)).trans (earlier n d y)))
  · intro n
    refine ⟨(sameFuture_id_iff (read _) _ _).mpr ((if_neg (Nat.lt_irrefl n)).trans
      (if_neg (Nat.not_lt_of_ge (Nat.le_succ n))).symm), ?_⟩
    intro h
    have separated : some n = (none : Option Nat) :=
      (show read (n+1) n = some n from if_pos (Nat.lt_succ_self n)).symm.trans
        (((sameFuture_id_iff (read _) _ _).mp h).trans (if_neg (Nat.lt_irrefl _)))
    nomatch separated
  · intro realizes
    obtain ⟨_, a, zero, one⟩ := realizes 1 1 ((first_iff _ _).mpr (Nat.le_refl 1))
    exact Nat.noConfusion (zero.symm.trans one)
  · intro freshAt
    obtain ⟨_, _, _, _, arose⟩ := freshAt [] 0
    exact arose.1 arose.2

end Becoming.Law.ReadingThrough
