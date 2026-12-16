import Init

/-!
PRC5: exact universe-level algebra for Daoli-μCIC.

The executable comparison follows PRC4's `level.rs`: split the parameters
of imax right operands into zero/positive cases, then compare affine maxima.
Natural numbers are unbounded here; resource budgets and overflow handling
belong to the implementation correspondence, not to these semantics.
-/
-- Generated constructor injEq lemmas equate propositions and use propext.
set_option genInjectivity false

namespace DaoliUCIC

-- Small structural lemmas avoid the extensional axioms in some Init lemmas.
private theorem and_true (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  all_goals first | exact ⟨rfl, rfl⟩ | rfl | exact False.elim (Bool.noConfusion h) | exact False.elim (Bool.noConfusion h.1) | exact False.elim (Bool.noConfusion h.2)

private theorem beq_true (a b : Nat) : (a == b) = true ↔ a = b :=
  ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

private theorem ble_true (a b : Nat) : (a ≤ b : Bool) = true ↔ a ≤ b :=
  ⟨of_decide_eq_true, fun h => decide_eq_true h⟩

private theorem congr₂ {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by
  cases ha; cases hb; rfl

private theorem all_true {α : Type} (xs : List α) (f : α → Bool) :
    xs.all f = true ↔ ∀ x, x ∈ xs → f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons x xs ih =>
    constructor
    · intro h y hy
      have hh := (and_true _ _).mp h
      cases hy with
      | head => exact hh.1
      | tail _ hy => exact ih.mp hh.2 y hy
    · intro h
      exact (and_true _ _).mpr ⟨h x (.head _), ih.mpr (fun y hy => h y (.tail _ hy))⟩

private theorem any_true {α : Type} (xs : List α) (f : α → Bool) :
    xs.any f = true ↔ ∃ x, x ∈ xs ∧ f x = true := by
  induction xs with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => nomatch h⟩
  | cons x xs ih =>
    change (f x || xs.any f) = true ↔ _
    constructor
    · intro h
      cases hx : f x with
      | true => exact ⟨x, .head _, hx⟩
      | false =>
        rw [hx] at h
        obtain ⟨y, hy, hf⟩ := ih.mp h
        exact ⟨y, .tail _ hy, hf⟩
    · intro ⟨y, hy, hf⟩
      cases hy with
      | head => rw [hf]; rfl
      | tail _ hy =>
        have ht := ih.mpr ⟨y, hy, hf⟩
        rw [ht]; cases f x <;> rfl

private theorem mem_append_iff {α : Type} (x : α) (as bs : List α) :
    x ∈ as ++ bs ↔ x ∈ as ∨ x ∈ bs := by
  induction as with
  | nil => exact ⟨Or.inr, fun h => h.elim (fun hn => nomatch hn) id⟩
  | cons a as ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ h => exact (ih.mp h).elim (fun h => .inl (.tail _ h)) Or.inr
    · intro h
      cases h with
      | inl h =>
        cases h with
        | head => exact .head _
        | tail _ h => exact .tail _ (ih.mpr (.inl h))
      | inr h => exact .tail _ (ih.mpr (.inr h))

private theorem max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Nat.le_refl _

private theorem max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  split
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (Nat.lt_of_not_ge ‹¬ a ≤ b›)

private theorem max_bound {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    Nat.max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  split <;> assumption

private theorem max_eq_l {a b : Nat} (h : b ≤ a) : Nat.max a b = a :=
  Nat.le_antisymm (max_bound (Nat.le_refl _) h) (max_left _ _)

private theorem max_succ (a b : Nat) :
    Nat.max (a + 1) (b + 1) = Nat.max a b + 1 := by
  cases Nat.le_total a b with
  | inl h =>
    have e : Nat.max a b = b := Nat.max_eq_right h
    have es : Nat.max (a+1) (b+1) = b+1 := Nat.max_eq_right (Nat.succ_le_succ h)
    rw [e, es]
  | inr h => rw [max_eq_l h, max_eq_l (Nat.succ_le_succ h)]

private theorem add_cancel_le (a : Nat) {b c : Nat} (h : a + b ≤ a + c) : b ≤ c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

inductive Level : Type where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (p : Nat)
  deriving DecidableEq, Repr

namespace Level

def eval (v : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => l.eval v + 1
  | .max a b => Nat.max (a.eval v) (b.eval v)
  | .imax a b => match b.eval v with
    | 0 => 0
    | n + 1 => Nat.max (a.eval v) (n + 1)
  | .param p => v p

def inScope (n : Nat) : Level → Bool
  | .zero => true
  | .succ l => l.inScope n
  | .max a b | .imax a b => a.inScope n && b.inScope n
  | .param p => p < n

/-- Structural optional indexing of universe arguments, including out-of-range indices. -/
def lookup : List Level → Nat → Option Level
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => lookup xs n

end Level

/-- In the DaoliUCIC scope, optional indexing of level lists uses the structural
lookup. This keeps the substitution signature independent of propext in Init's
generic List.get?Internal matcher on the pinned toolchain. -/
scoped instance levelListIndex : GetElem? (List Level) Nat Level (fun xs i => i < xs.length) where
  getElem? := Level.lookup

namespace Level

def subst (args : List Level) : Level → Level
  | .zero => .zero
  | .succ l => .succ (l.subst args)
  | .max a b => .max (a.subst args) (b.subst args)
  | .imax a b => .imax (a.subst args) (b.subst args)
  | .param p => (args[p]?).getD .zero

theorem eval_subst (l : Level) (args : List Level) (v : Nat → Nat) :
    (l.subst args).eval v = l.eval (fun p => ((args[p]?).getD .zero).eval v) := by
  induction l with
  | zero => rfl
  | param => rfl
  | succ l ih => exact congrArg (· + 1) ih
  | max a b ha hb => exact congr₂ Nat.max ha hb
  | imax a b ha hb =>
    change (match (b.subst args).eval v with | 0 => 0 | n+1 => Nat.max _ (n+1)) = _
    rw [ha, hb]; rfl

def params : Level → List Nat
  | .zero => []
  | .succ l => l.params
  | .max a b | .imax a b => a.params ++ b.params
  | .param p => [p]

theorem eval_congr (l : Level) {v w : Nat → Nat}
    (h : ∀ p, p ∈ l.params → v p = w p) : l.eval v = l.eval w := by
  induction l with
  | zero => rfl
  | param p => exact h p (.head _)
  | succ l ih => exact congrArg (· + 1) (ih h)
  | max a b ha hb =>
    exact congr₂ Nat.max (ha (fun p hp => h p ((mem_append_iff _ _ _).mpr (.inl hp))))
      (hb (fun p hp => h p ((mem_append_iff _ _ _).mpr (.inr hp))))
  | imax a b ha hb =>
    have ea := ha (fun p hp => h p ((mem_append_iff _ _ _).mpr (.inl hp)))
    have eb := hb (fun p hp => h p ((mem_append_iff _ _ _).mpr (.inr hp)))
    change (match b.eval v with | 0 => 0 | n+1 => Nat.max _ (n+1)) = _
    rw [ea, eb]; rfl

end Level

structure NormLevel where
  constOffset : Nat
  params : List (Nat × Nat)

namespace NormLevel

def zero : NormLevel := ⟨0, []⟩
def param (p k : Nat) : NormLevel := ⟨0, [(p, k)]⟩
def succ (a : NormLevel) : NormLevel :=
  ⟨a.constOffset + 1, a.params.map (fun (p, k) => (p, k + 1))⟩
def max (a b : NormLevel) : NormLevel :=
  ⟨Nat.max a.constOffset b.constOffset, a.params ++ b.params⟩

def evalTerms (v : Nat → Nat) (c : Nat) : List (Nat × Nat) → Nat
  | [] => c
  | (p, k) :: xs => Nat.max (v p + k) (evalTerms v c xs)

def eval (a : NormLevel) (v : Nat → Nat) : Nat := evalTerms v a.constOffset a.params
def minValue (a : NormLevel) : Nat := a.eval (fun _ => 0)
def isAlwaysZero (a : NormLevel) : Bool := a.constOffset == 0 && a.params.isEmpty
def leq (a b : NormLevel) : Bool :=
  (a.constOffset ≤ b.minValue) &&
    a.params.all (fun (p, k) => b.params.any (fun (q, m) => p == q && k ≤ m))

private theorem terms_const (v : Nat → Nat) (c : Nat) (xs : List (Nat × Nat)) :
    c ≤ evalTerms v c xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans ih (max_right _ _)

private theorem terms_member (v : Nat → Nat) (c : Nat) {xs : List (Nat × Nat)}
    {x : Nat × Nat} (h : x ∈ xs) : v x.1 + x.2 ≤ evalTerms v c xs := by
  induction h with
  | head => exact max_left _ _
  | tail _ _ ih => exact Nat.le_trans ih (max_right _ _)

private theorem terms_bound (v : Nat → Nat) (c n : Nat) (xs : List (Nat × Nat))
    (hc : c ≤ n) (ht : ∀ x, x ∈ xs → v x.1 + x.2 ≤ n) : evalTerms v c xs ≤ n := by
  induction xs with
  | nil => exact hc
  | cons x xs ih => exact max_bound (ht x (.head _)) (ih (fun y hy => ht y (.tail _ hy)))

theorem const_le_eval (a : NormLevel) (v : Nat → Nat) : a.constOffset ≤ a.eval v :=
  terms_const _ _ _

theorem member_le_eval (a : NormLevel) (v : Nat → Nat) {x : Nat × Nat}
    (h : x ∈ a.params) : v x.1 + x.2 ≤ a.eval v := terms_member _ _ h

theorem eval_bound (a : NormLevel) (v : Nat → Nat) (n : Nat)
    (hc : a.constOffset ≤ n) (ht : ∀ x, x ∈ a.params → v x.1 + x.2 ≤ n) :
    a.eval v ≤ n := terms_bound _ _ _ _ hc ht

theorem minValue_le_eval (a : NormLevel) (v : Nat → Nat) : a.minValue ≤ a.eval v := by
  apply eval_bound
  · exact const_le_eval _ _
  · intro x hx
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_add_left _ _) (member_le_eval _ _ hx)

theorem eval_zero (v : Nat → Nat) : zero.eval v = 0 := rfl

theorem eval_param (p k : Nat) (v : Nat → Nat) : (param p k).eval v = v p + k := by
  apply Nat.le_antisymm
  · exact max_bound (Nat.le_refl _) (Nat.zero_le _)
  · exact max_left _ _

theorem eval_succ (a : NormLevel) (v : Nat → Nat) : a.succ.eval v = a.eval v + 1 := by
  obtain ⟨c, xs⟩ := a
  change evalTerms v (c+1) (xs.map _) = evalTerms v c xs + 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Nat.max (v x.1 + (x.2 + 1)) _ = _
    rw [ih, ← Nat.add_assoc, max_succ]; rfl

theorem eval_max (a b : NormLevel) (v : Nat → Nat) :
    (a.max b).eval v = Nat.max (a.eval v) (b.eval v) := by
  apply Nat.le_antisymm
  · apply eval_bound
    · exact max_bound (Nat.le_trans (const_le_eval a v) (max_left _ _))
        (Nat.le_trans (const_le_eval b v) (max_right _ _))
    · intro x hx
      cases (mem_append_iff x a.params b.params).mp hx with
      | inl ha => exact Nat.le_trans (member_le_eval a v ha) (max_left _ _)
      | inr hb => exact Nat.le_trans (member_le_eval b v hb) (max_right _ _)
  · apply max_bound
    · exact eval_bound a v _ (Nat.le_trans (max_left _ _) (const_le_eval (a.max b) v))
        (fun _ hx => member_le_eval _ _ ((mem_append_iff _ _ _).mpr (.inl hx)))
    · exact eval_bound b v _ (Nat.le_trans (max_right _ _) (const_le_eval (a.max b) v))
        (fun _ hx => member_le_eval _ _ ((mem_append_iff _ _ _).mpr (.inr hx)))

private theorem terms_large (v : Nat → Nat) (c n : Nat) (xs : List (Nat × Nat))
    (hc : c < n) (h : n ≤ evalTerms v c xs) : ∃ x, x ∈ xs ∧ n ≤ v x.1 + x.2 := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_of_ge h hc)
  | cons x xs ih =>
    by_cases hx : n ≤ v x.1 + x.2
    · exact ⟨x, .head _, hx⟩
    · have ht : n ≤ evalTerms v c xs := by
        change n ≤ (if v x.1 + x.2 ≤ evalTerms v c xs then evalTerms v c xs else v x.1 + x.2) at h
        split at h
        · exact h
        · exact False.elim (hx h)
      obtain ⟨y, hy, hn⟩ := ih ht
      exact ⟨y, .tail _ hy, hn⟩

theorem leq_iff (a b : NormLevel) :
    a.leq b = true ↔ ∀ v : Nat → Nat, a.eval v ≤ b.eval v := by
  constructor
  · intro h v
    have hh := (and_true _ _).mp h
    apply eval_bound
    · exact Nat.le_trans ((ble_true _ _).mp hh.1) (minValue_le_eval b v)
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := (any_true _ _).mp ((all_true _ _).mp hh.2 x hx)
      have he := (and_true _ _).mp hxy
      have hp := (beq_true _ _).mp he.1
      have hk := (ble_true _ _).mp he.2
      rw [hp]
      exact Nat.le_trans (Nat.add_le_add_left hk _) (member_le_eval b v hy)
  · intro h
    apply (and_true _ _).mpr
    constructor
    · exact (ble_true _ _).mpr (Nat.le_trans (const_le_eval a _) (h (fun _ => 0)))
    · apply (all_true _ _).mpr
      intro x hx
      let m := b.minValue + 1
      let v := fun q => if q == x.1 then m else 0
      have vx : v x.1 = m := by
        unfold v; rw [(beq_true _ _).mpr rfl]; rfl
      have hn : m + x.2 ≤ b.eval v := by
        have hh := Nat.le_trans (member_le_eval a v hx) (h v)
        rw [vx] at hh; exact hh
      have hc : b.constOffset < m + x.2 :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (const_le_eval b (fun _ => 0)))
          (Nat.le_add_right _ _)
      obtain ⟨y, hy, hxy⟩ := terms_large v b.constOffset (m+x.2) b.params hc hn
      have hp : y.1 = x.1 := by
        by_cases he : y.1 == x.1
        · exact (beq_true _ _).mp he
        · have hv : v y.1 = 0 := by
            unfold v; cases hb : (y.1 == x.1) with
            | false => rfl
            | true => exact False.elim (he hb)
          rw [hv, Nat.zero_add] at hxy
          have hyb := member_le_eval b (fun _ => 0) hy
          rw [Nat.zero_add] at hyb
          exact False.elim (Nat.not_succ_le_self b.minValue
            (Nat.le_trans (Nat.le_add_right m x.2) (Nat.le_trans hxy hyb)))
      have hk : x.2 ≤ y.2 := by
        have vy : v y.1 = m := by rw [hp]; exact vx
        rw [vy] at hxy
        exact add_cancel_le m hxy
      exact (any_true _ _).mpr ⟨y, hy, (and_true _ _).mpr
        ⟨(beq_true _ _).mpr hp.symm, (ble_true _ _).mpr hk⟩⟩

end NormLevel

/-- Parameters occurring in any imax right operand (duplicates are harmless). -/
def collectIMaxRhsParams : Level → List Nat
  | .zero | .param _ => []
  | .succ l => collectIMaxRhsParams l
  | .max a b => collectIMaxRhsParams a ++ collectIMaxRhsParams b
  | .imax a b => collectIMaxRhsParams a ++ b.params

private theorem rhs_subset (l : Level) :
    ∀ p, p ∈ collectIMaxRhsParams l → p ∈ l.params := by
  induction l with
  | zero => intro _ h; cases h
  | param => intro _ h; cases h
  | succ l ih => exact ih
  | max a b ha hb =>
    intro p hp
    exact (mem_append_iff _ _ _).mpr ((mem_append_iff _ _ _).mp hp |>.elim
      (fun h => .inl (ha p h)) (fun h => .inr (hb p h)))
  | imax a b ha _ =>
    intro p hp
    exact (mem_append_iff _ _ _).mpr ((mem_append_iff _ _ _).mp hp |>.elim
      (fun h => .inl (ha p h)) Or.inr)

abbrev BranchAssign := Nat → Option Bool

def branchVal (s : BranchAssign) (v : Nat → Nat) (p : Nat) : Nat :=
  match s p with
  | none => v p
  | some false => 0
  | some true => v p + 1

def setBranch (s : BranchAssign) (p : Nat) (b : Bool) : BranchAssign :=
  fun q => if q == p then some b else s q

private theorem set_same (s : BranchAssign) (p : Nat) (b : Bool) :
    setBranch s p b p = some b := by
  unfold setBranch; rw [(beq_true _ _).mpr rfl]; rfl

private theorem set_other (s : BranchAssign) (p q : Nat) (b : Bool) (h : q ≠ p) :
    setBranch s p b q = s q := by
  unfold setBranch
  cases he : (q == p) with
  | false => rfl
  | true => exact False.elim (h ((beq_true _ _).mp he))

def Assigned (s : BranchAssign) (ps : List Nat) : Prop :=
  ∀ p, p ∈ ps → s p ≠ none

private theorem assigned_append {s : BranchAssign} {as bs : List Nat}
    (h : Assigned s (as ++ bs)) : Assigned s as ∧ Assigned s bs :=
  ⟨fun p hp => h p ((mem_append_iff _ _ _).mpr (.inl hp)),
   fun p hp => h p ((mem_append_iff _ _ _).mpr (.inr hp))⟩

/-- A zero test is exact once all parameters of this expression are assigned. -/
def branchZero (s : BranchAssign) : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max a b => branchZero s a && branchZero s b
  | .imax _ b => branchZero s b
  | .param p => match s p with | none => false | some b => !b

private theorem max_zero (a b : Nat) : Nat.max a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨Nat.eq_zero_of_le_zero (h ▸ max_left a b),
      Nat.eq_zero_of_le_zero (h ▸ max_right a b)⟩
  · intro ⟨ha, hb⟩; rw [ha, hb]; rfl

private theorem imax_zero (a b : Nat) :
    (match b with | 0 => 0 | n+1 => Nat.max a (n+1)) = 0 ↔ b = 0 := by
  cases b with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n =>
    constructor
    · intro h; exact (max_zero _ _).mp h |>.2
    · intro h; cases h

private theorem branchZero_iff (l : Level) (s : BranchAssign)
    (ha : Assigned s l.params) (v : Nat → Nat) :
    branchZero s l = true ↔ l.eval (branchVal s v) = 0 := by
  induction l with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | param p =>
    have h := ha p (.head _)
    cases hs : s p with
    | none => exact False.elim (h hs)
    | some b =>
      cases b with
      | false =>
        change (match s p with | none => false | some b => !b) = true ↔ branchVal s v p = 0
        unfold branchVal; rw [hs]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      | true =>
        change (match s p with | none => false | some b => !b) = true ↔ branchVal s v p = 0
        unfold branchVal; rw [hs]
        exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | succ l _ => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | max a b ha' hb' =>
    have hh := assigned_append ha
    exact ⟨fun h => (max_zero _ _).mpr
      ⟨(ha' hh.1).mp ((and_true _ _).mp h).1, (hb' hh.2).mp ((and_true _ _).mp h).2⟩,
      fun h => (and_true _ _).mpr
      ⟨(ha' hh.1).mpr ((max_zero _ _).mp h).1, (hb' hh.2).mpr ((max_zero _ _).mp h).2⟩⟩
  | imax a b _ hb =>
    have hh := assigned_append ha
    exact ⟨fun h => (imax_zero _ _).mpr ((hb hh.2).mp h),
      fun h => (hb hh.2).mpr ((imax_zero _ _).mp h)⟩

/-- Symbolic evaluation of one zero/positive branch. -/
def evalBranch (s : BranchAssign) : Level → NormLevel
  | .zero => .zero
  | .succ l => (evalBranch s l).succ
  | .max a b => (evalBranch s a).max (evalBranch s b)
  | .imax a b => if branchZero s b then .zero else (evalBranch s a).max (evalBranch s b)
  | .param p => match s p with
    | none => .param p 0
    | some false => .zero
    | some true => .param p 1

theorem evalBranch_correct (l : Level) (s : BranchAssign)
    (ha : Assigned s (collectIMaxRhsParams l)) (v : Nat → Nat) :
    (evalBranch s l).eval v = l.eval (branchVal s v) := by
  induction l with
  | zero => rfl
  | param p =>
    unfold evalBranch Level.eval branchVal
    cases s p with
    | none => exact NormLevel.eval_param _ _ _
    | some b => cases b with
      | false => rfl
      | true => exact NormLevel.eval_param _ _ _
  | succ l ih => exact (NormLevel.eval_succ _ _).trans (congrArg (· + 1) (ih ha))
  | max a b ha' hb' =>
    have hh := assigned_append ha
    exact (NormLevel.eval_max _ _ _).trans (congr₂ Nat.max (ha' hh.1) (hb' hh.2))
  | imax a b ha' hb' =>
    have hh := assigned_append ha
    have ea := ha' hh.1
    have eb := hb' (fun p hp => hh.2 p (rhs_subset b p hp))
    change (if branchZero s b then NormLevel.zero else (evalBranch s a).max (evalBranch s b)).eval v = _
    cases hz : branchZero s b with
    | true =>
      rw [if_pos rfl]
      have hb := (branchZero_iff b s hh.2 v).mp hz
      change 0 = (match b.eval (branchVal s v) with | 0 => 0 | n+1 => Nat.max _ (n+1))
      rw [hb]
    | false =>
      rw [if_neg Bool.false_ne_true, NormLevel.eval_max, ea, eb]
      have hn : b.eval (branchVal s v) ≠ 0 := fun h =>
        Bool.noConfusion (hz.symm.trans ((branchZero_iff b s hh.2 v).mpr h))
      change Nat.max _ _ = (match b.eval (branchVal s v) with | 0 => 0 | n+1 => Nat.max _ (n+1))
      cases he : b.eval (branchVal s v) with
      | zero => exact False.elim (hn he)
      | succ n => rfl

/-- Repeated parameters are skipped after their first split. -/
def allBranches (ps : List Nat) (s : BranchAssign) (test : BranchAssign → Bool) : Bool :=
  match ps with
  | [] => test s
  | p :: ps => match s p with
    | some _ => allBranches ps s test
    | none => allBranches ps (setBranch s p false) test &&
        allBranches ps (setBranch s p true) test

private theorem cover_skip {need ps : List Nat} {s : BranchAssign} {p : Nat}
    (cover : ∀ q, q ∈ need → s q ≠ none ∨ q ∈ p :: ps) (hs : s p ≠ none) :
    ∀ q, q ∈ need → s q ≠ none ∨ q ∈ ps := by
  intro q hq
  cases cover q hq with
  | inl h => exact .inl h
  | inr h => cases h with
    | head => exact .inl hs
    | tail _ ht => exact .inr ht

private theorem cover_set {need ps : List Nat} {s : BranchAssign} {p : Nat}
    (cover : ∀ q, q ∈ need → s q ≠ none ∨ q ∈ p :: ps) (bit : Bool) :
    ∀ q, q ∈ need → setBranch s p bit q ≠ none ∨ q ∈ ps := by
  intro q hq
  by_cases he : q = p
  · cases he
    exact .inl (by intro hn; have he := (set_same s p bit).symm.trans hn; cases he)
  · cases cover q hq with
    | inl hn => exact .inl (fun hh => hn ((set_other s p q bit he).symm.trans hh))
    | inr hm => cases hm with
      | head => exact False.elim (he rfl)
      | tail _ ht => exact .inr ht

def Compatible (s : BranchAssign) (v : Nat → Nat) : Prop :=
  ∀ p, match s p with | none => True | some false => v p = 0 | some true => v p ≠ 0

private theorem compatible_set (s : BranchAssign) (v : Nat → Nat) (p : Nat) (b : Bool)
    (h : Compatible s v) (hp : if b then v p ≠ 0 else v p = 0) :
    Compatible (setBranch s p b) v := by
  intro q
  by_cases he : q = p
  · cases he; rw [set_same]; cases b <;> exact hp
  · rw [set_other s p q b he]; exact h q

private theorem recover_branch (s : BranchAssign) (v : Nat → Nat) (h : Compatible s v) :
    ∃ w : Nat → Nat, ∀ p, branchVal s w p = v p := by
  refine ⟨fun p => match s p with | none => v p | some b => if b then (v p).pred else v p, ?_⟩
  intro p
  have hp := h p
  unfold branchVal
  cases hs : s p with
  | none => change (match s p with | none => v p | some b => if b then (v p).pred else v p) = v p; rw [hs]
  | some b =>
    cases b with
    | false => rw [hs] at hp; exact hp.symm
    | true =>
      rw [hs] at hp
      cases he : v p with
      | zero => exact False.elim (hp he)
      | succ n =>
        change (match s p with | none => v p | some b => if b then (v p).pred else v p) + 1 = n+1
        rw [hs, he]; rfl

private theorem allBranches_sound (need ps : List Nat) (s : BranchAssign)
    (test : BranchAssign → Bool) (v : Nat → Nat) (P : Prop)
    (cover : ∀ p, p ∈ need → s p ≠ none ∨ p ∈ ps)
    (compat : Compatible s v)
    (leaf : ∀ s, Assigned s need → Compatible s v → test s = true → P)
    (h : allBranches ps s test = true) : P := by
  induction ps generalizing s with
  | nil => exact leaf s (fun p hp => (cover p hp).elim id (fun hn => nomatch hn)) compat h
  | cons p ps ih =>
    cases hs : s p with
    | some b =>
      have cv := cover_skip cover (by intro hn; have he := hs.symm.trans hn; cases he)
      change (match s p with | some _ => _ | none => _) = true at h
      rw [hs] at h
      exact ih s cv compat h
    | none =>
      change (match s p with | some _ => _ | none => _) = true at h
      rw [hs] at h
      have hh := (and_true _ _).mp h
      cases hv : v p with
      | zero => exact ih _ (cover_set cover false) (compatible_set s v p false compat hv) hh.1
      | succ n => exact ih _ (cover_set cover true) (compatible_set s v p true compat
          (fun he => Nat.noConfusion (hv.symm.trans he))) hh.2

private def compareLevels (a b : Level) (test : NormLevel → NormLevel → Bool) : Bool :=
  allBranches (collectIMaxRhsParams a ++ collectIMaxRhsParams b) (fun _ => none)
    (fun s => test (evalBranch s a) (evalBranch s b))

private theorem compareLevels_iff (a b : Level) (test : NormLevel → NormLevel → Bool)
    (rel : Nat → Nat → Prop)
    (spec : ∀ x y : NormLevel, test x y = true ↔ ∀ v, rel (x.eval v) (y.eval v)) :
    compareLevels a b test = true ↔ ∀ v : Nat → Nat, rel (a.eval v) (b.eval v) := by
  constructor
  · intro h v
    apply allBranches_sound (collectIMaxRhsParams a ++ collectIMaxRhsParams b)
      (collectIMaxRhsParams a ++ collectIMaxRhsParams b) (fun _ => none)
      (fun s => test (evalBranch s a) (evalBranch s b)) v _
      (fun _ hp => .inr hp) (fun _ => True.intro) _ h
    intro s ha hc ht
    have hh := assigned_append ha
    obtain ⟨w, hw⟩ := recover_branch s v hc
    have hn := (spec _ _).mp ht w
    rw [evalBranch_correct a s hh.1 w, evalBranch_correct b s hh.2 w] at hn
    rw [a.eval_congr (fun p _ => hw p), b.eval_congr (fun p _ => hw p)] at hn
    exact hn
  · intro h
    -- Completeness needs only leaves reachable after all required parameters
    -- have been assigned; establish that invariant by recursion below.
    have go (ps : List Nat) (s : BranchAssign)
        (cover : ∀ p, p ∈ collectIMaxRhsParams a ++ collectIMaxRhsParams b →
          s p ≠ none ∨ p ∈ ps) :
        allBranches ps s (fun s => test (evalBranch s a) (evalBranch s b)) = true := by
      induction ps generalizing s with
      | nil =>
        have ha : Assigned s (collectIMaxRhsParams a ++ collectIMaxRhsParams b) :=
          fun p hp => (cover p hp).elim id (fun hn => nomatch hn)
        have hh := assigned_append ha
        apply (spec _ _).mpr
        intro v
        rw [evalBranch_correct a s hh.1 v, evalBranch_correct b s hh.2 v]
        exact h _
      | cons p ps ih =>
        change (match s p with | some _ => _ | none => _) = true
        cases hs : s p with
        | some b => exact ih s (cover_skip cover (by intro hn; have he := hs.symm.trans hn; cases he))
        | none => exact (and_true _ _).mpr ⟨ih _ (cover_set cover false), ih _ (cover_set cover true)⟩
    exact go _ _ (fun _ hp => .inr hp)

def levelLeq (a b : Level) : Bool := compareLevels a b NormLevel.leq

/-- Normalize each operand once per joint branch, then test both inequalities. -/
def levelEq (a b : Level) : Bool :=
  compareLevels a b (fun x y => x.leq y && y.leq x)

def levelAlwaysZero (l : Level) : Bool := levelEq l .zero

theorem levelLeq_iff (a b : Level) :
    levelLeq a b = true ↔ ∀ v : Nat → Nat, a.eval v ≤ b.eval v :=
  compareLevels_iff a b NormLevel.leq (· ≤ ·) NormLevel.leq_iff

theorem levelEq_iff (a b : Level) :
    levelEq a b = true ↔ ∀ v : Nat → Nat, a.eval v = b.eval v := by
  apply compareLevels_iff a b _ Eq
  intro x y
  constructor
  · intro h v
    have hh := (and_true _ _).mp h
    exact Nat.le_antisymm ((NormLevel.leq_iff x y).mp hh.1 v) ((NormLevel.leq_iff y x).mp hh.2 v)
  · intro h
    exact (and_true _ _).mpr ⟨(NormLevel.leq_iff x y).mpr (fun v => Nat.le_of_eq (h v)),
      (NormLevel.leq_iff y x).mpr (fun v => Nat.le_of_eq (h v).symm)⟩

theorem levelAlwaysZero_iff (l : Level) :
    levelAlwaysZero l = true ↔ ∀ v : Nat → Nat, l.eval v = 0 := levelEq_iff l .zero

private theorem or_true (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | rfl |
    exact Bool.noConfusion h | exact h.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

/-- Existential enumeration of the same branches used for comparison. -/
def anyBranches (ps : List Nat) (s : BranchAssign) (test : BranchAssign → Bool) : Bool :=
  match ps with
  | [] => test s
  | p :: ps => match s p with
    | some _ => anyBranches ps s test
    | none => anyBranches ps (setBranch s p false) test ||
        anyBranches ps (setBranch s p true) test

private theorem anyBranches_witness (need ps : List Nat) (s : BranchAssign)
    (test : BranchAssign → Bool)
    (cover : ∀ p, p ∈ need → s p ≠ none ∨ p ∈ ps)
    (h : anyBranches ps s test = true) : ∃ t, Assigned t need ∧ test t = true := by
  induction ps generalizing s with
  | nil => exact ⟨s, fun p hp => (cover p hp).elim id (fun hn => nomatch hn), h⟩
  | cons p ps ih =>
    change (match s p with | some _ => _ | none => _) = true at h
    cases hs : s p with
    | some b =>
      rw [hs] at h
      exact ih s (cover_skip cover (by intro hn; have he := hs.symm.trans hn; cases he)) h
    | none =>
      rw [hs] at h
      exact ((or_true _ _).mp h).elim
        (fun h => ih _ (cover_set cover false) h)
        (fun h => ih _ (cover_set cover true) h)

private theorem not_anyBranches (ps : List Nat) (s : BranchAssign)
    (test : BranchAssign → Bool) :
    (!(anyBranches ps s test)) = allBranches ps s (fun t => !(test t)) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change (!(match s p with | some _ => _ | none => _)) = (match s p with | some _ => _ | none => _)
    cases s p with
    | some _ => exact ih s
    | none =>
      rw [← ih (setBranch s p false), ← ih (setBranch s p true)]
      cases anyBranches ps (setBranch s p false) test <;>
        cases anyBranches ps (setBranch s p true) test <;> rfl

def levelCanBeZero (l : Level) : Bool :=
  anyBranches (collectIMaxRhsParams l) (fun _ => none)
    (fun s => (evalBranch s l).minValue == 0)

theorem levelCanBeZero_iff (l : Level) :
    levelCanBeZero l = true ↔ ∃ v : Nat → Nat, l.eval v = 0 := by
  constructor
  · intro h
    obtain ⟨s, ha, ht⟩ := anyBranches_witness (collectIMaxRhsParams l)
      (collectIMaxRhsParams l) (fun _ => none) (fun s => (evalBranch s l).minValue == 0)
      (fun _ hp => .inr hp) h
    refine ⟨branchVal s (fun _ => 0), ?_⟩
    rw [← evalBranch_correct l s ha (fun _ => 0)]
    exact (beq_true _ _).mp ht
  · intro ⟨v, hv⟩
    cases hb : levelCanBeZero l with
    | true => rfl
    | false =>
      have hn : allBranches (collectIMaxRhsParams l) (fun _ => none)
          (fun s => !((evalBranch s l).minValue == 0)) = true := by
        rw [← not_anyBranches]
        change (!(levelCanBeZero l)) = true
        rw [hb]; rfl
      apply False.elim
      apply allBranches_sound (collectIMaxRhsParams l) (collectIMaxRhsParams l)
        (fun _ => none) (fun s => !((evalBranch s l).minValue == 0)) v False
        (fun _ hp => .inr hp) (fun _ => True.intro) _ hn
      intro s ha hc ht
      obtain ⟨w, hw⟩ := recover_branch s v hc
      have he : (evalBranch s l).eval w = 0 :=
        (evalBranch_correct l s ha w).trans ((l.eval_congr (fun p _ => hw p)).trans hv)
      have hm : (evalBranch s l).minValue = 0 :=
        Nat.eq_zero_of_le_zero (he ▸ NormLevel.minValue_le_eval _ w)
      have hz := (beq_true _ _).mpr hm
      change (!((evalBranch s l).minValue == 0)) = true at ht
      rw [hz] at ht
      exact Bool.noConfusion ht

abbrev Constraint := Nat × Level

def SatisfiesConstraints (cs : List Constraint) (v : Nat → Nat) : Prop :=
  ∀ c ∈ cs, v c.1 = c.2.eval v

/-- A lower bound carried by a parameter through a level expression.
The left operand of imax contributes only with a positive right operand. -/
inductive Level.Dependency (p : Nat) : Level → Nat → Prop where
  | param : Dependency p (.param p) 0
  | succ : Dependency p a k → Dependency p (.succ a) (k + 1)
  | maxLeft : Dependency p a k → Dependency p (.max a b) k
  | maxRight : Dependency p b k → Dependency p (.max a b) k
  | imaxLeft : Dependency p a k → (∀ v, 0 < b.eval v) → Dependency p (.imax a b) k
  | imaxRight : Dependency p b k → Dependency p (.imax a b) k

theorem Level.Dependency.bound {p l k} (h : Level.Dependency p l k) (v : Nat → Nat) :
    v p + k ≤ l.eval v := by
  induction h with
  | param => exact Nat.le_refl _
  | succ _ ih => exact Nat.succ_le_succ ih
  | maxLeft _ ih => exact Nat.le_trans ih (max_left _ _)
  | maxRight _ ih => exact Nat.le_trans ih (max_right _ _)
  | @imaxLeft a k b _ pos ih =>
    apply Nat.le_trans ih
    change a.eval v ≤ (match b.eval v with | 0 => 0 | n+1 => Nat.max (a.eval v) (n+1))
    cases he : b.eval v with
    | zero => have hz := pos v; rw [he] at hz; exact False.elim (Nat.lt_irrefl _ hz)
    | succ => exact max_left _ _
  | @imaxRight b k a _ ih =>
    apply Nat.le_trans ih
    change b.eval v ≤ (match b.eval v with | 0 => 0 | n+1 => Nat.max (a.eval v) (n+1))
    cases b.eval v with
    | zero => exact Nat.le_refl _
    | succ => exact max_right _ _

/-- Along a chain from p to q, the labels count guaranteed successor steps. -/
inductive DependencyChain (cs : List Constraint) (p : Nat) : Nat → Nat → Prop where
  | refl : DependencyChain cs p p 0
  | step : DependencyChain cs p q k → (r, l) ∈ cs → Level.Dependency q l d →
      DependencyChain cs p r (k + d)

theorem DependencyChain.bound {cs p q k} (path : DependencyChain cs p q k)
    {v} (hv : SatisfiesConstraints cs v) : v p + k ≤ v q := by
  induction path with
  | refl => exact Nat.le_refl _
  | @step q k r l d _ member dep ih =>
    have he : v r = l.eval v := hv _ member
    rw [he, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right ih d) (dep.bound v)

theorem strict_cycle_unsat {cs p k} (cycle : DependencyChain cs p p (k+1)) :
    ¬ ∃ v, SatisfiesConstraints cs v := by
  intro ⟨v, hv⟩
  exact Nat.not_succ_le_self (v p)
    (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right (v p) k)) (cycle.bound hv))

theorem cyclic_succ_unsat (p : Nat) :
    ¬ ∃ v, SatisfiesConstraints [(p, .succ (.param p))] v :=
  strict_cycle_unsat (k := 0)
    (DependencyChain.step .refl (.head _) (Level.Dependency.succ .param))

theorem mutual_cyclic_succ_unsat :
    ¬ ∃ v, SatisfiesConstraints [(0, .param 1), (1, .succ (.param 0))] v :=
  strict_cycle_unsat (k := 0)
    (DependencyChain.step (DependencyChain.step .refl (.head _) .param)
      (.tail _ (.head _)) (Level.Dependency.succ .param))

/-- A duplicate left-hand side stays unresolved even when both equations agree. -/
private inductive Binding where
  | free
  | bound (rhs : Level)
  | duplicate

private def binding (p : Nat) : List Constraint → Binding
  | [] => .free
  | c :: cs =>
    let tail := binding p cs
    if p = c.1 then
      match tail with
      | .free => .bound c.2
      | .bound _ => .duplicate
      | .duplicate => .duplicate
    else tail

private theorem binding_member {cs : List Constraint} {c : Constraint} (h : c ∈ cs) :
    binding c.1 cs = .bound c.2 ∨ binding c.1 cs = .duplicate := by
  induction h with
  | head tail =>
    unfold binding
    rw [if_pos rfl]
    cases binding c.1 tail <;> first | exact .inl rfl | exact .inr rfl
  | tail a h ih =>
    unfold binding
    split
    · cases ih with
      | inl he => rw [he]; exact .inr rfl
      | inr he => rw [he]; exact .inr rfl
    · exact ih

private abbrev PartialVal := Nat → Option Nat

private def resolved (g : PartialVal) (l : Level) : Bool :=
  l.params.all (fun q => (g q).isSome)

private def totalVal (g : PartialVal) (p : Nat) : Nat := (g p).getD 0

/-- Each round resolves precisely the bindings whose dependencies are available
in the previous round. Free parameters receive the value zero in round one. -/
private def advance (cs : List Constraint) (g : PartialVal) (p : Nat) : Option Nat :=
  match binding p cs with
  | .free => some 0
  | .duplicate => none
  | .bound l => if resolved g l then some (l.eval (totalVal g)) else none

private def approximation (cs : List Constraint) : Nat → PartialVal
  | 0 => fun _ => none
  | n+1 => advance cs (approximation cs n)

private theorem some_of_ready {o : Option Nat} (h : o.isSome = true) :
    ∃ n, o = some n := by
  cases o with
  | none => exact Bool.noConfusion h
  | some n => exact ⟨n, rfl⟩

private theorem advance_extends (cs : List Constraint) {g g' : PartialVal}
    (ext : ∀ p n, g p = some n → g' p = some n) (p n : Nat)
    (h : advance cs g p = some n) : advance cs g' p = some n := by
  unfold advance at h ⊢
  cases hb : binding p cs with
  | free => rw [hb] at h; exact h
  | duplicate => rw [hb] at h; exact h
  | bound l =>
    rw [hb] at h
    change (if resolved g l then some (l.eval (totalVal g)) else none) = some n at h
    change (if resolved g' l then some (l.eval (totalVal g')) else none) = some n
    cases hr : resolved g l with
    | false => rw [hr] at h; cases h
    | true =>
      have agree (q : Nat) (mem : q ∈ l.params) : g q = g' q := by
        obtain ⟨m, hm⟩ := some_of_ready ((all_true _ _).mp hr q mem)
        exact hm.trans (ext q m hm).symm
      have hr' : resolved g' l = true := (all_true _ _).mpr (by
        intro q mem
        rw [← agree q mem]
        exact (all_true _ _).mp hr q mem)
      have he : l.eval (totalVal g') = l.eval (totalVal g) :=
        l.eval_congr (fun q mem => congrArg (fun o : Option Nat => o.getD 0) (agree q mem).symm)
      rw [hr] at h
      rw [hr', he]
      exact h

private theorem approximation_extends (cs : List Constraint) (round : Nat) :
    ∀ p n, approximation cs round p = some n → approximation cs (round+1) p = some n := by
  induction round with
  | zero => intro p n h; cases h
  | succ r ih => exact advance_extends cs ih

/-- One round for free parameters and one per possible bound dependency.
Acceptance requires every left-hand side to resolve within this bound. -/
def constraintsAcyclic (cs : List Constraint) : Bool :=
  cs.all (fun c => (approximation cs (cs.length+1) c.1).isSome)

theorem constraintsAcyclic_satisfiable (cs : List Constraint) (h : constraintsAcyclic cs = true) :
    ∃ v : Nat → Nat, SatisfiesConstraints cs v := by
  let round := cs.length + 1
  let g := approximation cs round
  refine ⟨totalVal g, ?_⟩
  intro c mem
  obtain ⟨n, hn⟩ := some_of_ready ((all_true _ _).mp h c mem)
  have hg : g c.1 = some n := hn
  have next : advance cs g c.1 = some n := approximation_extends cs round _ _ hn
  unfold advance at next
  rcases binding_member mem with hb | hb
  · rw [hb] at next
    change (if resolved g c.2 then some (c.2.eval (totalVal g)) else none) = some n at next
    split at next
    · change (g c.1).getD 0 = _
      rw [hg]
      exact (Option.some.inj next).symm
    · cases next
  · rw [hb] at next
    cases next

theorem katk1_max_u_1_ne_1 :
    ¬ (∀ v, (Level.max (.param 0) (.succ .zero)).eval v = (Level.succ .zero).eval v) := by
  intro h
  have bad : (2 : Nat) = 1 := h (fun _ => 2)
  exact Nat.noConfusion (Nat.succ.inj bad)

theorem katk1_max_u_1_eq_false :
    levelEq (.max (.param 0) (.succ .zero)) (.succ .zero) = false := rfl

theorem katk1_max_succ_u_1_eq :
    levelEq (.max (.succ (.param 0)) (.succ .zero)) (.succ (.param 0)) = true := rfl

theorem katk1_imax_u_succ_v_eq :
    levelEq (.imax (.param 0) (.succ (.param 1))) (.max (.param 0) (.succ (.param 1))) = true := rfl

theorem katk1_u_ne_succ_u : levelEq (.param 0) (.succ (.param 0)) = false := rfl

theorem katk1_can_be_zero_imax : levelCanBeZero (.imax (.succ .zero) (.param 0)) = true := rfl

theorem katk1_cannot_be_zero_succ : levelCanBeZero (.succ (.param 0)) = false := rfl

end DaoliUCIC
