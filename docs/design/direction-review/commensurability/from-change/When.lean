import Lean

/-!
An unknown history w fixes the readings seen while continuing. At each
tick there is one decision: continue or stop. A clock is available.
No limit on histories or readings, no probability or value primitive.
-/
set_option autoImplicit false
namespace When

universe u v
variable {W : Type u} {O : Type v} (read : W → Nat → O)

def Recall := ∀ x y n, read x n = read y n → ∀ k, k ≤ n → read x k = read y k

/-- The Boolean convention agrees with LandedCatch: true means continue. -/
def First (rule : Nat → O → Bool) (x : W) (n : Nat) :=
  rule n (read x n) = false ∧ ∀ k, k < n → rule k (read x k) = true

def Serves (ok : W → Nat → Prop) :=
  ∃ rule, ∀ x, ∃ n, First read rule x n ∧ ok x n

theorem sameStop (mem : Recall read) {rule : Nat → O → Bool} {x y : W} {n m : Nat}
    (left : First read rule x n) (right : First read rule y m)
    (eq : read x n = read y n) : n = m := by
  rcases Nat.lt_trichotomy n m with lt | same | gt
  · have h := right.2 n lt
    rw [← eq, left.1] at h
    contradiction
  · exact same
  · have h := left.2 m gt
    rw [mem x y n eq m (Nat.le_of_lt gt), right.1] at h
    contradiction

private theorem firstTrue (p : Nat → Prop) (n : Nat) (h : p n) :
    ∃ m, p m ∧ ∀ k, k < m → ¬ p k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ k, k < n ∧ p k
    · obtain ⟨k,lt,hk⟩ := smaller
      exact ih k lt hk
    · exact ⟨n,h,fun k lt hk => smaller ⟨k,lt,hk⟩⟩

/-- Arbitrary sets of acceptable times. Only the forward direction
needs recall: a successful decision cannot be charged twice. -/
theorem anyTimes (mem : Recall read) (ok : W → Nat → Prop) :
    Serves read ok ↔ ∀ x, ∃ n, ∀ y, read x n = read y n → ok y n := by
  constructor
  · rintro ⟨rule,h⟩ x
    obtain ⟨n,left,_⟩ := h x
    refine ⟨n,?_⟩
    intro y eq
    obtain ⟨m,right,good⟩ := h y
    exact (sameStop read mem left right eq).symm ▸ good
  · intro clear
    classical
    let ready := fun n o => ∀ y, o = read y n → ok y n
    refine ⟨fun n o => if ready n o then false else true,?_⟩
    intro x
    obtain ⟨n,works⟩ := clear x
    obtain ⟨m,yes,prev⟩ := firstTrue (fun k => ready k (read x k)) n works
    exact ⟨m,⟨if_pos yes,fun k lt => if_neg (prev k lt)⟩,yes x rfl⟩

variable (lo hi : W → Nat)

/-- The decision fails exactly when an earlier last chance cannot
be distinguished from a still premature history at that instant.
No requirement that the given intervals be nonempty. -/
theorem interval (mem : Recall read) :
    Serves read (fun x n => lo x ≤ n ∧ n ≤ hi x) ↔
    ∀ x y, read x (hi x) = read y (hi x) → lo y ≤ hi x := by
  rw [anyTimes read mem]
  constructor
  · intro h x y eq
    obtain ⟨n,ready⟩ := h x
    have early := (ready x rfl).2
    exact Nat.le_trans (ready y (mem x y _ eq n early)).1 early
  · intro test x
    let due := fun n => ∃ z, hi z = n ∧ read x n = read z n
    obtain ⟨m,⟨z,hz,same⟩,before⟩ := firstTrue due (hi x) ⟨x,rfl,rfl⟩
    refine ⟨m,?_⟩
    intro y agree
    have low := test z y (by rw [hz]; exact same.symm.trans agree)
    rw [hz] at low
    exact ⟨low,Nat.le_of_not_gt fun lt =>
      before (hi y) lt ⟨y,rfl,mem x y m agree _ (Nat.le_of_lt lt)⟩⟩

/-- Against the latest admissible times, a uniform shortfall bound
needs exactly the separations exceeding it. -/
theorem shortfall (mem : Recall read) (d : Nat) :
    Serves read (fun x n => hi x ≤ n+d ∧ n ≤ hi x) ↔
    ∀ x y, read x (hi x) = read y (hi x) → hi y ≤ hi x+d := by
  have convert : (fun x n => hi x ≤ n+d ∧ n ≤ hi x) =
      (fun x n => hi x - d ≤ n ∧ n ≤ hi x) := by
    funext x n
    apply propext
    omega
  rw [convert, interval read (fun x => hi x - d) hi mem]
  exact ⟨fun h x y eq => by have := h x y eq; omega,
    fun h x y eq => by have := h x y eq; omega⟩

end When
