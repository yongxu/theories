import OneSharedHistory

/-! If all later votes are already folded into the initial shares,
more rounds cannot repair a collision. Compare mere preservation of
the exit with explicit abstention. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision Division.Return.CommonField Division.Demo WhoActs
open Composite JointDecision.Attempts
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {strict same : Bool} {c : ℤ} {n : ℕ}

/-- An earlier private refusal reaches the old receiver. k counts
later objections by the other two places. -/
def tag (c : ℤ) (way e : Bool) (k : ℕ) :=
  baseline way e + arriving way c + 3 * (k : ℤ)

/-- In strict mode every collision with a no-refusal total is fatal.
Otherwise only a command for the same past has to be ruled out. -/
def separates (strict : Bool) (c : ℤ) :=
  ∀ way e k, k ≤ 2 → ∀ route other,
    tag c way e k = baseline route other → strict = false ∧ e ≠ other

theorem exactStrict (c : ℤ) : separates true c ↔ 9 ≤ |c| := by
  have boundAbs : 9 ≤ |c| ↔ 9 ≤ c ∨ c ≤ -9 := by
    by_cases p : 0 ≤ c
    · rw [abs_of_nonneg p];omega
    rw [abs_of_neg (lt_of_not_ge p)];omega
  rw [boundAbs]
  constructor
  · intro ok
    have forward (e route other : Bool) (k : ℕ) (h : k ≤ 2) :
        tag c true e k ≠ baseline route other :=
      fun eq => Bool.noConfusion (ok _ _ _ h _ _ eq).1
    have backward (e route other : Bool) (k : ℕ) (h : k ≤ 2) :
        tag c false e k ≠ baseline route other :=
      fun eq => Bool.noConfusion (ok _ _ _ h _ _ eq).1
    have bound (k : ℕ) (h : k ≤ 2) :
        (c ≤ 3*(k:ℤ)-3 ∨ 3*(k:ℤ)+3 ≤ c) ∧
        (c ≤ -3*(k:ℤ)-3 ∨ -3*(k:ℤ)+2 ≤ c) := by
      have a := forward true true false k h
      have b := forward true false true k h
      have d := forward true true true k h
      have e := forward false false true k h
      have f := forward false true true k h
      have g := backward false true true k h
      have i := backward true true true k h
      have j := backward true false true k h
      have l := backward true true false k h
      simp [tag,arriving,baseline] at a b d e f g i j l
      omega
    have x := bound 0 (by decide)
    have y := bound 1 (by decide)
    have z := bound 2 (by decide)
    omega
  intro big way e k h route other eq
  unfold tag arriving baseline at eq
  split_ifs at eq <;> omega

theorem exactOutcome (c : ℤ) :
    separates false c ↔
      c ≠ -7 ∧ c ≠ -6 ∧ c ≠ -4 ∧ c ≠ -3 ∧ c ≠ -1 ∧
      c ≠ 0 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 6 := by
  constructor
  · intro ok
    have bound (k : ℕ) (h : k ≤ 2) :
        c ≠ -3*(k:ℤ)-1 ∧ c ≠ -3*(k:ℤ) ∧ c ≠ 3*(k:ℤ)-1 ∧ c ≠ 3*(k:ℤ) := by
      have a := (ok false true k h true true)
      have b := (ok false true k h false true)
      have d := (ok true true k h false true)
      have e := (ok true true k h true true)
      simp [tag,baseline,arriving] at a b d e
      omega
    have x := bound 0 (by decide)
    have y := bound 1 (by decide)
    have z := bound 2 (by decide)
    omega
  rintro ok way e k h route other eq
  refine ⟨rfl,?_⟩
  rintro rfl
  unfold tag arriving baseline at eq
  split_ifs at eq <;> omega

theorem otherVotes {i : Places} {v : Places → Bool} (silent : v i ≠ true) :
    ∃ k : ℕ, k ≤ 2 ∧ ∑ j, notes v j = 3 * (k : ℤ) := by
  have either (j : Places) : notes v j = 0 ∨ notes v j = 3 := by
    simp [notes,request]
  have small : (∑ j, notes v j) = 0 ∨ (∑ j, notes v j) = 3 ∨ (∑ j, notes v j) = 6 := by
    have a := either Division.Demo.a
    have b := either Division.Demo.b
    have m := either Division.Demo.m
    have one : notes v i = 0 := by simp [notes,request,silent]
    simp only [Fintype.sum_option,Fintype.sum_unique,show (default : Unit) = () by rfl]
    unfold Division.Demo.a at a
    unfold Division.Demo.b at b
    unfold Division.Demo.m at m
    rcases a with a|a <;> rcases b with b|b <;> rcases m with m|m <;>
      rw [a,b,m] <;> first | decide | (rcases i with _|(_|⟨⟨⟩⟩) <;> simp_all)
  rcases small with a|a|a
  · exact ⟨0,by omega⟩
  · exact ⟨1,by omega⟩
  exact ⟨2,by omega⟩

theorem immediate (strict same : Bool) (c : ℤ) :
    clear strict same c (fun _ => 0) ↔ separates strict c := by
  constructor
  · intro clean way e k small route other eq
    let votes : Places → Bool := fun i =>
      if i = m then decide (1 ≤ k) else if i = b then decide (2 ≤ k) else false
    have start : firstFor same a = 2 := by cases same <;> rfl
    have reached : reaches (fun _ => 0) a votes (firstFor same a) := by
      intro j _
      rw [start]
      simp only [zero_add,distance];split_ifs <;> decide
    have sum : (∑ i, notes votes i) = 3*(k:ℤ) := by
      have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases cases with rfl|rfl|rfl <;> simp [Fintype.sum_option,votes,m,b,notes,request]
    apply clean a votes (by simp [a,b,m,votes]) reached way e true (.inl rfl) route other
    rw [totalWith,sum]
    exact eq
  intro sep i votes quiet _ way e old stop route other eq
  cases old
  · have low := atLeastThree votes (stop.resolve_left (by decide))
    have bd (x y : Bool) : -1 ≤ baseline x y ∧ baseline x y ≤ 1 := by
      cases x <;> cases y <;> decide
    have lowBase := (bd way e).1
    have upper := (bd route other).2
    have z : arriving way (if false then c else 0) = 0 := by simp [arriving]
    unfold totalWith at eq
    rw [z] at eq
    omega
  obtain ⟨k,le,sum⟩ := otherVotes quiet
  rw [totalWith,sum] at eq
  exact sep way e k le route other eq

theorem atOnce (fr : d.Free) (ne : p ≠ q) :
    (∃ f : Rule Places G n, (same = true → anonymous f) ∧
      answers strict d p q c (fun _ => 0) f) ↔ 2 ≤ n ∧ separates strict c := by
  rw [whenPossible fr ne,immediate]
  refine and_congr ⟨length,?_⟩ Iff.rfl
  intro two i j
  simp only [zero_add,distance]
  split_ifs <;> omega

end InTime.LastCrossing
