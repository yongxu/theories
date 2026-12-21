import Init

/-!
# When a small table can expose every disagreement

Columns are individuals. Two identical bit vectors can still be two different
columns. A branch tests positive entries at its chosen columns and forbids
specified groups of variables from all choosing the same column. In particular
a single forbidden triple need not forbid any of its pairs.

The bound is on variables per disjunct. Neither the row type nor the number of
disjuncts needs a bound. Applying the result to a program requires checking its
semantics and coverage of the small tables separately.
-/

namespace Wen.SmallWitness

set_option autoImplicit false

abbrev Table (Row Col : Type) := Row → Col → Bool

structure Branch (Row : Type) (k : Nat) where
  arity : Nat
  positive : 0 < arity
  bound : arity ≤ k
  need : Fin arity → Row → Prop
  forbid : (Fin arity → Prop) → Prop

/-- A rule specifies which branches occur in the disjunction. -/
abbrev Rule (Row : Type) (k : Nat) := Branch Row k → Prop

variable {Row Col : Type} {k l m n : Nat}

def Branch.Matches (b : Branch Row k) (t : Table Row Col) (w : Fin b.arity → Col) : Prop :=
  (∀ i r, b.need i r → t r (w i) = true) ∧
  ∀ group, b.forbid group → ¬ (∀ i j, group i → group j → w i = w j)

def Accepts (p : Rule Row k) (t : Table Row Col) : Prop :=
  ∃ b, p b ∧ ∃ w, b.Matches t w

def restrict (t : Table Row Col) (e : Fin n → Col) : Table Row (Fin n) :=
  fun r j => t r (e j)

/-- Adding qualifications or separating formerly coincident choices preserves
a match. This is where positivity and the direction of the collision bans matter. -/
theorem Branch.transfer {Src : Type} {b : Branch Row k} {s : Table Row Src} {t : Table Row Col}
    {u : Fin b.arity → Src} {w : Fin b.arity → Col}
    (bits : ∀ i r, s r (u i) = true → t r (w i) = true)
    (reflects : ∀ i j, w i = w j → u i = u j) :
    b.Matches s u → b.Matches t w :=
  fun ⟨ok, sep⟩ => ⟨fun i r need => bits i r (ok i r need),
    fun g ban all => sep g ban fun i j hi hj => reflects i j (all i j hi hj)⟩

/-- In particular, two permutations of the same columns give the same
answer by applying this to the permutation and its inverse. -/
theorem injectiveImage {Src : Type} {p : Rule Row k} {s : Table Row Src} {t : Table Row Col}
    {e : Src → Col} (inj : Function.Injective e)
    (bits : ∀ r j, s r j = true → t r (e j) = true) : Accepts p s → Accepts p t := by
  rintro ⟨b, hb, u, ok⟩
  exact ⟨b, hb, fun i => e (u i),
    Branch.transfer (fun i r => bits r (u i)) (fun _ _ h => inj h) ok⟩

/-- Reindex the same witnesses. Injectivity prevents a newly created collision. -/
theorem matchesIff {b : Branch Row k} {t : Table Row Col} {e : Fin n → Col}
    (inj : Function.Injective e) {u : Fin b.arity → Fin n} {w : Fin b.arity → Col}
    (same : ∀ i, e (u i) = w i) :
    b.Matches (restrict t e) u ↔ b.Matches t w :=
  ⟨Branch.transfer
      (fun i r h => (congrArg (t r) (same i)).symm.trans h)
      (fun i j h => inj ((same i).trans (h.trans (same j).symm))),
   Branch.transfer
      (fun i r h => (congrArg (t r) (same i)).trans h)
      (fun i j h => (same i).symm.trans ((congrArg e h).trans (same j)))⟩

-- Direct elimination avoids the propositional extensionality dependency of
-- the library eliminator for Fin in this toolchain.
private def first : Fin (n+1) := ⟨0, Nat.zero_lt_succ _⟩

@[elab_as_elim] private def splitFin {p : Fin (n+1) → Sort _}
    (zero : p first) (succ : ∀ i : Fin n, p i.succ) : ∀ i, p i
  | ⟨0, _⟩ => zero
  | ⟨i+1, h⟩ => succ ⟨i, Nat.lt_of_succ_lt_succ h⟩

private def cons (x : Col) (xs : Fin n → Col) : Fin (n+1) → Col :=
  splitFin (p := fun _ => Col) x xs

private theorem lookup [DecidableEq Col] (x : Col) (xs : Fin n → Col) :
    (∃ j, xs j = x) ∨ ∀ j, xs j ≠ x := by
  induction n with
  | zero => exact .inr fun j => Fin.elim0 j
  | succ n ih =>
    by_cases h : xs first = x
    · exact .inl ⟨first, h⟩
    rcases ih (fun j => xs j.succ) with ⟨j, hit⟩ | miss
    · exact .inl ⟨j.succ, hit⟩
    · exact .inr (splitFin h miss)

/-- Number exactly the distinct columns used by the assignment, reusing a
number when the next witness is already present. No choice of representatives
from an infinite domain is needed. -/
theorem numberImage [DecidableEq Col] (w : Fin m → Col) :
    ∃ n, n ≤ m ∧ ∃ (e : Fin n → Col) (u : Fin m → Fin n),
      Function.Injective e ∧ Function.Surjective u ∧ ∀ i, e (u i) = w i := by
  induction m with
  | zero =>
    exact ⟨0, Nat.le_refl _, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨n, le, e, u, inj, onto, same⟩ := ih (fun i => w i.succ)
    rcases lookup (w first) e with ⟨j, hit⟩ | miss
    · refine ⟨n, Nat.le.step le, e, cons j u, inj, ?_, splitFin hit same⟩
      intro a
      obtain ⟨i, hi⟩ := onto a
      exact ⟨i.succ, hi⟩
    · refine ⟨n+1, Nat.succ_le_succ le, cons (w first) e, cons first (fun i => (u i).succ),
        ?_, ?_, splitFin rfl same⟩
      · intro a b
        cases a using splitFin <;> cases b using splitFin
        · exact fun _ => rfl
        · exact fun h => False.elim (miss _ h.symm)
        · exact fun h => False.elim (miss _ h)
        · exact fun h => congrArg Fin.succ (inj h)
      · intro a
        cases a using splitFin with
        | zero => exact ⟨first, rfl⟩
        | succ j =>
          obtain ⟨i, hi⟩ := onto j
          exact ⟨i.succ, congrArg Fin.succ hi⟩

theorem shrink [DecidableEq Col] {p : Rule Row k} {t : Table Row Col}
    (yes : Accepts p t) :
    ∃ n, 0 < n ∧ n ≤ k ∧ ∃ e : Fin n → Col,
      Function.Injective e ∧ Accepts p (restrict t e) := by
  obtain ⟨b, hb, w, ok⟩ := yes
  obtain ⟨n, le, e, u, inj, _, same⟩ := numberImage w
  exact ⟨n, (u ⟨0, b.positive⟩).pos, Nat.le_trans le b.bound, e, inj, b, hb, u,
    (matchesIff inj same).mpr ok⟩

/-- Only the antecedent determines the required test width. -/
theorem liftImplication [DecidableEq Col] {p : Rule Row k} {q : Rule Row l}
    (small : ∀ n, 0 < n → n ≤ k → ∀ t : Table Row (Fin n), Accepts p t → Accepts q t)
    (t : Table Row Col) : Accepts p t → Accepts q t := by
  intro yes
  obtain ⟨n, pos, le, e, inj, sub⟩ := shrink yes
  exact injectiveImage inj (fun _ _ h => h) (small n pos le (restrict t e) sub)

/-- All bit tables of widths 1 through k suffice, including repeated columns
and zero rows. The conclusion also covers infinite column types with decidable
equality and the empty table (every branch requires at least one variable). -/
theorem liftAgreement [DecidableEq Col] {p q : Rule Row k}
    (small : ∀ n, 0 < n → n ≤ k → ∀ t : Table Row (Fin n), Accepts p t ↔ Accepts q t)
    (t : Table Row Col) : Accepts p t ↔ Accepts q t :=
  ⟨liftImplication (fun n pos le s => (small n pos le s).mp) t,
   liftImplication (fun n pos le s => (small n pos le s).mpr) t⟩

/- Sharpness. Removing one column renumbers the remaining ones. If the removed
column is not the first, the first takes its vacant place. -/
private def omitCol (p x : Fin (n+1)) (ne : x ≠ p) : Fin n :=
  match p, x, ne with
  | _, ⟨i+1, h⟩, _ => ⟨i, Nat.lt_of_succ_lt_succ h⟩
  | ⟨i+1, h⟩, ⟨0, _⟩, _ => ⟨i, Nat.lt_of_succ_lt_succ h⟩
  | ⟨0, _⟩, ⟨0, _⟩, h => False.elim (h rfl)

private theorem omitInj {p x y : Fin (n+1)} (hx : x ≠ p) (hy : y ≠ p) :
    omitCol p x hx = omitCol p y hy → x = y := by
  cases x using splitFin <;> cases y using splitFin
  · exact fun _ => rfl
  · cases p using splitFin
    · exact False.elim (hx rfl)
    · exact fun h => False.elim (hy (congrArg Fin.succ h.symm))
  · cases p using splitFin
    · exact False.elim (hy rfl)
    · exact fun h => False.elim (hx (congrArg Fin.succ h))
  · exact fun h => congrArg Fin.succ h

private theorem sizeOfInjection {f : Fin m → Fin n} (inj : Function.Injective f) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f first)
    | succ n =>
      have ne (i : Fin m) : f i.succ ≠ f first :=
        fun h => Nat.noConfusion (congrArg Fin.val (inj h))
      apply Nat.succ_le_succ
      apply ih (f := fun i => omitCol (f first) (f i.succ) (ne i))
      exact fun i j h => Fin.succ_inj.mp (inj (omitInj (ne i) (ne j) h))

/-- A single disjunct asks for k+1 distinct columns qualified at row r. -/
def distinctAt (k : Nat) (r : Row) : Rule Row (k+1) :=
  fun b => b = ⟨k+1, Nat.zero_lt_succ _, Nat.le_refl _, fun _ s => s = r,
    fun g => ∃ i j, i ≠ j ∧ g i ∧ g j⟩

theorem distinctAtIff {t : Table Row Col} {r : Row} :
    Accepts (distinctAt k r) t ↔
      ∃ w : Fin (k+1) → Col, Function.Injective w ∧ ∀ i, t r (w i) = true := by
  constructor
  · rintro ⟨b, hb, w, bits, sep⟩
    unfold distinctAt at hb
    subst b
    refine ⟨w, ?_, fun i => bits i r rfl⟩
    intro i j eq
    by_cases same : i = j
    · exact same
    apply False.elim
    apply sep (fun x => x = i ∨ x = j) ⟨i, j, same, .inl rfl, .inr rfl⟩
    rintro a b (rfl | rfl) (rfl | rfl)
    · rfl
    · exact eq
    · exact eq.symm
    · rfl
  · rintro ⟨w, inj, bits⟩
    refine ⟨_, rfl, w, ?_, ?_⟩
    · intro i s eq
      exact (congrArg (fun row => t row (w i)) eq).trans (bits i)
    · rintro g ⟨i, j, ne, hi, hj⟩ all
      exact ne (inj (all i j hi hj))

/-- At every positive bound two satisfiable rules agree on all narrower tables
but disagree at the bound, even on a table of identical columns. -/
theorem widthSharp (k : Nat) :
    (∀ n, n ≤ k → ∀ t : Table Bool (Fin n),
      Accepts (distinctAt k true) t ↔ Accepts (distinctAt k false) t) ∧
    ∃ t : Table Bool (Fin (k+1)),
      Accepts (distinctAt k true) t ∧ ¬ Accepts (distinctAt k false) t := by
  constructor
  · intro n le t
    have no (r : Bool) : ¬ Accepts (distinctAt k r) t := by
      intro yes
      obtain ⟨_, inj, _⟩ := distinctAtIff.mp yes
      exact Nat.not_lt_of_ge le (sizeOfInjection inj)
    exact ⟨fun h => False.elim (no true h), fun h => False.elim (no false h)⟩
  · refine ⟨fun r _ => r, distinctAtIff.mpr ⟨id, fun _ _ h => h, fun _ => rfl⟩, ?_⟩
    intro yes
    obtain ⟨_, _, bits⟩ := distinctAtIff.mp yes
    exact Bool.noConfusion (bits first)

#print axioms injectiveImage
#print axioms matchesIff
#print axioms numberImage
#print axioms liftImplication
#print axioms liftAgreement
#print axioms distinctAtIff
#print axioms widthSharp

end Wen.SmallWitness
