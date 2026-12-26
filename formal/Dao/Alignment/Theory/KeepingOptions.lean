import Init

set_option autoImplicit false
set_option genInjectivity false

/-!
# Which other questions does keeping my own options open protect?

**Main theorem.** `keepsIff`: With finite witnesses and optional resources, a retained set keeps all future options open if and only if dropping any single omitted resource can cause a loss.

A task is feasible with a given set of optional resources. A single task can
already require one policy to work under several hidden conditions. A cut is
chosen before other, independently varying resources become unavailable.
For each remaining situation the task may be solved afresh. No costs of
retention, compelled cooperation, or common policy across situations follow.

The individual test quantifies over the same range of situations as the
joint test. Availability of all subsets and finite witnesses are substantive.
-/

namespace Dao.Alignment.Theory.KeepingOptions

universe u v w

variable {X : Type u} {Q : Type v} {R : Type w}

abbrev Tasks (X : Type u) (Q : Type v) := Q → (X → Prop) → Prop

def Optional (F : Tasks X Q) : Prop :=
  ∀ q s t, (∀ x, s x → t x) → F q s → F q t

/-- Each success can use a finite part of the supply. Neither the possible
questions nor the collection of finite ways to answer need be finite. -/
def Witnessed (F : Tasks X Q) : Prop :=
  ∀ q s, F q s → ∃ xs : List X, (∀ x, x ∈ xs → s x) ∧ F q (fun x => x ∈ xs)

def Keeps (F : Tasks X Q) (retain : X → Prop) : Prop :=
  ∀ q s, F q s → F q (fun x => s x ∧ retain x)

def CanLose (F : Tasks X Q) (x : X) : Prop :=
  Keeps F (fun y => y ≠ x)

variable {F : Tasks X Q} {G : Tasks X R} {retain : X → Prop}

/-- No finiteness needed in this direction. -/
theorem individually (grow : Optional F) (h : Keeps F retain)
    {x : X} (out : ¬ retain x) : CanLose F x := by
  intro q s ok
  apply grow q _ _ _ (h q s ok)
  exact fun y hy => ⟨hy.1, fun eq => out (eq ▸ hy.2)⟩

private theorem trim [∀ x, Decidable (retain x)] (grow : Optional F)
    (each : ∀ x, ¬ retain x → CanLose F x) (q : Q) (xs : List X) :
    ∀ s : X → Prop, F q s → F q (fun y => s y ∧ (y ∈ xs → retain y)) := by
  induction xs with
  | nil =>
    intro s ok
    exact grow q s _ (fun y hy => ⟨hy, fun hx => by cases hx⟩) ok
  | cons x xs ih =>
    intro s ok
    by_cases hx : retain x
    · refine grow q _ _ ?_ (ih s ok)
      intro y hy
      refine ⟨hy.1, fun mem => ?_⟩
      cases mem with
      | head => exact hx
      | tail _ t => exact hy.2 t
    · refine grow q _ _ ?_ (each x hx q _ (ih s ok))
      intro y hy
      refine ⟨hy.1.1, fun mem => ?_⟩
      cases mem with
      | head => exact (hy.2 rfl).elim
      | tail _ t => exact hy.1.2 t

theorem keepsIff [∀ x, Decidable (retain x)] (grow : Optional F) (fin : Witnessed F) :
    Keeps F retain ↔ ∀ x, ¬ retain x → CanLose F x := by
  refine ⟨fun h _ => individually grow h, ?_⟩
  intro each q s ok
  obtain ⟨xs, sub, ready⟩ := fin q s ok
  exact grow q _ _ (fun y hy => ⟨sub y hy.1, hy.2 hy.1⟩)
    (trim grow each q xs _ ready)

/-- When individual tests can be decided, keeping exactly what fails
them is a least supply by inclusion, among proposals with decidable membership.
It does not assert that the resulting supply can be afforded. -/
theorem least [∀ x, Decidable (CanLose F x)] (grow : Optional F) (fin : Witnessed F) :
    Keeps F (fun x => ¬ CanLose F x) ∧
    ∀ k : X → Prop, Keeps F k → ∀ x, Decidable (k x) → ¬ CanLose F x → k x := by
  constructor
  · apply (keepsIff grow fin).mpr
    intro x h
    by_cases ok : CanLose F x
    · exact ok
    · exact (h ok).elim
  · intro k ok x dec essential
    cases dec with
    | isTrue h => exact h
    | isFalse h => exact (essential (individually grow ok h)).elim

/-- All proposals that preserve F also preserve G exactly when every single
loss tolerable by F is tolerable by G. Only G needs finite witnesses. -/
theorem transferIff [DecidableEq X] (left : Optional F)
    (right : Optional G) (fin : Witnessed G) :
    (∀ k : X → Prop, (∀ x, Decidable (k x)) → Keeps F k → Keeps G k) ↔
    ∀ x, CanLose F x → CanLose G x := by
  constructor
  · exact fun h x => h (fun y => y ≠ x) (fun _ => inferInstance)
  · intro h k dec ok
    letI := dec
    exact (keepsIff right fin).mpr (fun x out => h x (individually left ok out))

/-- A single task and context can force retention, even if the resource
is redundant when everything is available. -/
theorem forced (grow : Optional F) (h : Keeps F retain) (q : Q)
    (s : X → Prop) (x : X) [Decidable (retain x)]
    (before : F q s) (after : ¬ F q (fun y => s y ∧ y ≠ x)) : retain x := by
  by_cases hx : retain x
  · exact hx
  · exact (after (individually grow h hx q s before)).elim

/-- Even testing every context one resource at a time fails without the
finite-witness premise. Every unbounded supply survives a single loss. -/
def unbounded : Tasks Nat Unit :=
  fun _ s => ∀ n, ∃ m, n < m ∧ s m

theorem infiniteLoss :
    Optional unbounded ∧ (∀ x, CanLose unbounded x) ∧
    ¬ Keeps unbounded (fun _ => False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q s t sub ok n
    obtain ⟨m, lt, used⟩ := ok n
    exact ⟨m, lt, sub m used⟩
  · intro x q s ok n
    obtain ⟨m, lt, used⟩ := ok (n + x)
    exact ⟨m, Nat.lt_of_le_of_lt (Nat.le_add_right n x) lt, used,
      Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_left x n) lt)⟩
  · intro h
    obtain ⟨_, _, absurd⟩ := h () (fun _ => True)
      (fun n => ⟨n+1, Nat.lt_succ_self n, trivial⟩) 0
    exact absurd.2

/-! Two people can need different facts from the same originals. Fix n saves.
The event of interest occurs after x of them (0 ≤ x ≤ n). Snapshot j,
for 1 ≤ j ≤ n, says whether save j preceded the event. The extra message
is a recoding of x. The recipient knows which snapshots are present. -/
namespace Snapshots

/-- No run of more than k consecutive snapshots is missing. -/
def Gaps (n k : Nat) (seen : Nat → Prop) : Prop :=
  ∀ a b, a < b → b ≤ n → (∀ j, a < j → j ≤ b → ¬ seen j) → b ≤ a + k

def Answers {V : Type v} {Z : Type w} (n k : Nat) (ask : Nat → V) (code : Nat → Z) : Prop :=
  ∀ seen, Gaps n k seen → ∀ a b, a ≤ n → b ≤ n →
    (∀ j, 0 < j → j ≤ n → seen j → (j ≤ a ↔ j ≤ b)) →
    code a = code b → ask a = ask b

def Nearby {V : Type v} {Z : Type w} (n k : Nat) (ask : Nat → V) (code : Nat → Z) : Prop :=
  ∀ a b, a < b → b ≤ n → b ≤ a + k → code a = code b → ask a = ask b

/-- Erasing just the intervening block suffices to witness a bad code.
Thus the same criterion works if only k erasures in total are allowed. -/
theorem answersIff {V : Type v} {Z : Type w} {n k : Nat} {ask : Nat → V} {code : Nat → Z} :
    Answers n k ask code ↔ Nearby n k ask code := by
  constructor
  · intro ok a b lt bn close eq
    refine ok (fun j => j ≤ a ∨ b < j) ?_ a b (Nat.le_trans (Nat.le_of_lt lt) bn) bn ?_ eq
    · intro s t st _ gone
      have lower : a ≤ s := Nat.le_of_not_lt (fun bad =>
        gone (s+1) (Nat.lt_succ_self _) st (.inl bad))
      have upper : t ≤ b := Nat.le_of_not_lt (fun bad => gone t st (Nat.le_refl _) (.inr bad))
      exact Nat.le_trans upper (Nat.le_trans close (Nat.add_le_add_right lower k))
    · intro j _ _ hj
      exact ⟨fun h => Nat.le_trans h (Nat.le_of_lt lt), fun h =>
        hj.elim id (fun contra => (Nat.not_lt_of_ge h contra).elim)⟩
  · intro localTest seen gaps a b an bn same eq
    have ordered : ∀ x y, x < y → y ≤ n →
        (∀ j, 0 < j → j ≤ n → seen j → (j ≤ x ↔ j ≤ y)) →
        code x = code y → ask x = ask y := by
      intro x y lt yn agree e
      refine localTest x y lt yn (gaps x y lt yn ?_) e
      intro j lo hi present
      exact Nat.not_le_of_lt lo ((agree j (Nat.lt_of_le_of_lt (Nat.zero_le _) lo)
        (Nat.le_trans hi yn) present).mpr hi)
    rcases Nat.lt_trichotomy a b with lt | e | gt
    · exact ordered a b lt bn same eq
    · exact congrArg ask e
    · exact (ordered b a gt an (fun j lo hi h => (same j lo hi h).symm) eq.symm).symm

/-- Every recoding sufficient for one question serves another exactly when
the first question itself distinguishes all locally relevant contrasts.
Neither consumer has to be uncertain about their own identity. -/
theorem everyCodeIff {V : Type v} {W : Type w} (n k : Nat)
    (mine : Nat → V) (other : Nat → W) :
    (∀ (Z : Type v) (code : Nat → Z), Answers n k mine code → Answers n k other code) ↔
      Nearby n k other mine := by
  constructor
  · intro h
    exact answersIff.mp (h V mine (answersIff.mpr (fun _ _ _ _ _ e => e)))
  · intro h Z code ok
    exact answersIff.mpr fun a b lt bn close eq =>
      h a b lt bn close (answersIff.mp ok a b lt bn close eq)

end Snapshots

end Dao.Alignment.Theory.KeepingOptions
