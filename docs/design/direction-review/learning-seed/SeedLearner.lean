import SeedDepth

/-!
The learner's memory is just finite data. Reading a missing row returns the
initial answer. Correctness proves the fallback unnecessary for complete data.
The depth bound is on each experiment, not on total samples or computation.
-/
namespace Seed

variable {A O : Type} {x y : List A} {f g : List A → O}
  {abc : Alphabet A} {k : Nat}

structure Book (A O : Type) where
  initial : O
  rows : List (List A × O)

/-- Only this routine calls the source. Repeated trials start afresh. -/
def record (abc : Alphabet A) (k : Nat) (f : List A → O) : Book A O :=
  ⟨f [], (words abc (k+k)).map fun w => (w, f w)⟩

variable [DecidableEq A] {b : Book A O}

def Book.read (b : Book A O) (w : List A) : O :=
  match search (fun p => p.1 = w) b.rows with
  | some row => row.2
  | none => b.initial

def Fits (k : Nat) (f : List A → O) (b : Book A O) : Prop :=
  ∀ w, w.length ≤ k+k → b.read w = f w

theorem recorded (abc : Alphabet A) (k : Nat) (f : List A → O) :
    Fits k f (record abc k f) := by
  intro w small
  unfold Book.read
  cases e : search (fun p : List A × O => p.1 = w) (record abc k f).rows with
  | none =>
    have m : (w, f w) ∈ (record abc k f).rows :=
      memMap.mpr ⟨w, (listed abc (k+k) w).mpr small, rfl⟩
    exact False.elim (missed e _ m rfl)
  | some row =>
    obtain ⟨m, eq⟩ := found e
    obtain ⟨v, _, h⟩ := memMap.mp m
    cases h
    exact congrArg f eq

variable [DecidableEq O]

/-- The implementation uses this with the *book* only. -/
def pick (abc : Alphabet A) (k : Nat) (read : List A → O) (x : List A) : List A :=
  (search (Agree abc read k x) (words abc k)).getD []

def Book.advance (b : Book A O) (abc : Alphabet A) (k : Nat) (p : List A) (a : A) :=
  pick abc k b.read (p ++ [a])

def Book.name (b : Book A O) (abc : Alphabet A) (k : Nat) (x : List A) :=
  x.foldl (b.advance abc k) (pick abc k b.read [])

def Book.predict (b : Book A O) (abc : Alphabet A) (k : Nat) (x : List A) :=
  b.read (b.name abc k x)

omit [DecidableEq A] in
theorem pickSpec (abc : Alphabet A) (cap : Cap f (k+1)) (x : List A) :
    (pick abc k f x).length ≤ k ∧ Same f x (pick abc k f x) := by
  unfold pick
  cases e : search (Agree abc f k x) (words abc k) with
  | none =>
    obtain ⟨r, bound, same⟩ := reaches abc cap x
    exact False.elim (missed e _ ((listed abc k r).mpr bound) (same.agree abc k))
  | some r =>
    obtain ⟨m, same⟩ := found e
    exact ⟨(listed abc k r).mp m, (exactTests cap).mp same⟩

omit [DecidableEq A] in
private theorem pickEq (abc : Alphabet A) (k : Nat) (eq : Same f x y) :
    pick abc k f x = pick abc k f y := by
  unfold pick
  have a := eq.agree abc k
  rw [searchEq (Agree abc f k x) (Agree abc f k y) (words abc k)
    (fun _ _ => ⟨a.symm.trans, a.trans⟩)]

omit [DecidableEq O] in
private theorem enough (fit : Fits k f b) (h : x.length ≤ k+1)
    {u : List A} (hu : u.length < k) : b.read (x ++ u) = f (x ++ u) := by
  apply fit
  rw [len]
  have bound := Nat.add_le_add_right h u.length
  rw [Nat.succ_add] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left hu k)

private theorem pickFromBook (abc : Alphabet A) (fit : Fits k f b) (h : x.length ≤ k+1) :
    pick abc k b.read x = pick abc k f x := by
  unfold pick
  suffices s : search (Agree abc b.read k x) (words abc k) =
      search (Agree abc f k x) (words abc k) by rw [s]
  apply searchEq
  intro y m
  have hy := Nat.le_succ_of_le ((listed abc k y).mp m)
  constructor
  · intro same u r
    have hu := (tested abc k u).mp r
    rw [← enough fit h hu, ← enough fit hy hu]
    exact same u r
  · intro same u r
    have hu := (tested abc k u).mp r
    rw [enough fit h hu, enough fit hy hu]
    exact same u r

/-- The offline fold gives the first representative the source would give,
even when the input itself is much longer than every recorded experiment. -/
theorem computed (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (x : List A) : b.name abc k x = pick abc k f x := by
  induction x using snocInduct with
  | start => exact pickFromBook abc fit (Nat.zero_le _)
  | step x a ih =>
    have p := pickSpec abc cap x
    have h : (pick abc k f x ++ [a]).length ≤ k+1 := by
      rw [len]
      exact Nat.succ_le_succ p.1
    unfold Book.name at *
    rw [fold]
    change pick abc k b.read (_ ++ [a]) = _
    rw [ih, pickFromBook abc fit h]
    exact pickEq abc k (p.2.symm.after [a])

theorem nameSpec (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b) (x : List A) :
    (b.name abc k x).length ≤ k ∧ Same f x (b.name abc k x) := by
  rw [computed abc cap fit]
  exact pickSpec abc cap x

/-- Exact behavioural fibres. There are no gratuitous distinctions either. -/
theorem names (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b) :
    b.name abc k x = b.name abc k y ↔ Same f x y := by
  refine ⟨fun e => ?_, fun eq => ?_⟩
  · have left := (nameSpec abc cap fit x).2
    rw [e] at left
    exact left.trans (nameSpec abc cap fit y).2.symm
  · rw [computed abc cap fit, computed abc cap fit]
    exact pickEq abc k eq

theorem predict (abc : Alphabet A) (cap : Cap f (k+1)) (fit : Fits k f b)
    (x : List A) : b.predict abc k x = f x := by
  have p := nameSpec abc cap fit x
  exact (fit _ (Nat.le_trans p.1 (Nat.le_add_right k k))).trans p.2.now.symm

/-- Exact identification inside the class. -/
theorem determined (abc : Alphabet A) (cf : Cap f (k+1)) (cg : Cap g (k+1))
    (same : ∀ w, w.length ≤ k+k → f w = g w) (x : List A) : f x = g x := by
  have bf := recorded abc k f
  have bg : Fits k g (record abc k f) := fun w h => (bf w h).trans (same w h)
  exact (predict abc cf bf x).symm.trans (predict abc cg bg x)

end Seed
