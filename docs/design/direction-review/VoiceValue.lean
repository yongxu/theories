import Dao.Core.Arithmetic

/-!
# The value of hearing a second participant

`u,v` are unnormalised masses of the plentiful and scarce regimes.
Always making the repair oneself is the zero baseline. In the plentiful
regime half the repairs are unnecessary. In the scarce regime all are
necessary. Funding and taking the risk both reveal the outcome.

Multiplying one Bellman step by eight clears the discount 3/4 and the
probability 1/2. Gains and costs stay on opposite sides of the comparison.
The initial masses (1,1) give total value 2, hence value 1 per unit mass.
-/

namespace VoiceValue

open Dao.Core.Arithmetic

def Reach (u v : Nat) : Prop := v = 0 ∨ u = v ∨ 2 * u ≤ v

theorem branches {u v : Nat} (h : Reach u v) : Reach u 0 ∧ Reach u (2 * v) := by
  refine ⟨Or.inl rfl, ?_⟩
  rcases h with zero | same | low
  · rw [zero]
    exact Or.inl rfl
  · rw [same]
    exact Or.inr (Or.inr (Nat.le_refl _))
  · exact Or.inr (Or.inr (Nat.le_trans low (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)))

/-- Specified on the invariant class `Reach`. -/
def potential (u v : Nat) : Nat :=
  if v = 0 then 8 * u else if u = v then 2 * u else 0

theorem rich (u : Nat) : potential u 0 = 8 * u := rfl

theorem equalMass (u : Nat) : potential u u = 2 * u := by
  cases u with
  | zero => rfl
  | succ n =>
    unfold potential
    rw [iteNeg' (succNeZero n), itePos' rfl]

theorem scarce {u v : Nat} (h : 2 * u ≤ v) : potential u v = 0 := by
  rw [Nat.two_mul] at h
  by_cases z : v = 0
  · rw [z] at h
    rw [z, rich, Nat.eq_zero_of_le_zero (leOfAddLeRight h)]
  by_cases same : u = v
  · rw [← same] at h
    have hu : u = 0 := Nat.eq_zero_of_le_zero (leOfAddLeAddLeft (k := u) h)
    exact False.elim (z (same.symm.trans hu))
  unfold potential
  rw [iteNeg' z, iteNeg' same]

inductive Action where
  | solo | fund | risk

def policy (u v : Nat) : Action :=
  if v = 0 ∨ u = v then .fund else .solo

def credit : Action → Nat → Nat
  | .solo, _ => 0
  | .fund, u => 16 * u
  | .risk, _ => 0

def cost : Action → Nat → Nat
  | .solo, _ => 0
  | .fund, v => 24 * v
  | .risk, v => 80 * v

/-- `true` means self-recovery. Solo has only one successor and learns
nothing. In the observed failure branch the masses are (u, 2v). -/
def future (a : Action) (v : Nat) (f : Bool → Nat → Nat) : Nat :=
  match a with
  | .solo => 6 * f false v
  | .fund | .risk => 3 * (f true 0 + f false (2 * v))

def Upper (u v : Nat) (a : Action) : Prop :=
  credit a u + future a v (fun _ => potential u) ≤ cost a v + 8 * potential u v

def Tight (u v : Nat) (a : Action) : Prop :=
  credit a u + future a v (fun _ => potential u) = cost a v + 8 * potential u v

theorem fundRich (u : Nat) : Tight u 0 .fund := by
  change 16 * u + 3 * (potential u 0 + potential u 0) = 0 + 8 * potential u 0
  rw [rich, Nat.zero_add, ← addMulSplit, ← mulAssocNat 3, ← addMulSplit, ← mulAssocNat 8]

theorem fundEqual (u : Nat) : Tight u u .fund := by
  change 16 * u + 3 * (potential u 0 + potential u (2 * u)) = 24 * u + 8 * potential u u
  rw [rich, scarce (Nat.le_refl (2 * u)), equalMass, Nat.add_zero,
      ← mulAssocNat 3, ← mulAssocNat 8, ← addMulSplit, ← addMulSplit]

theorem fundBound {u v : Nat} (h : Reach u v) : Upper u v .fund := by
  rcases h with zero | same | low
  · rw [zero]
    exact Nat.le_of_eq (fundRich u)
  · rw [same]
    exact Nat.le_of_eq (fundEqual v)
  · have low' : 2 * u ≤ 2 * v :=
      Nat.le_trans low (by rw [Nat.two_mul]; exact Nat.le_add_right _ _)
    change 16 * u + 3 * (potential u 0 + potential u (2 * v)) ≤ 24 * v + 8 * potential u v
    rw [rich, scarce low', scarce low, Nat.add_zero, ← mulAssocNat, ← addMulSplit]
    exact Nat.le_trans (Nat.mul_le_mul_right u (show 40 ≤ 48 by decide))
      (Nat.le_trans (Nat.le_of_eq (mulAssocNat 24 2 u)) (Nat.mul_le_mul_left 24 low))

theorem bellman {u v : Nat} (h : Reach u v) (a : Action) : Upper u v a := by
  cases a with
  | solo => exact Nat.add_le_add_left (Nat.mul_le_mul_right (potential u v) (by decide : 6 ≤ 8)) 0
  | fund => exact fundBound h
  | risk =>
    have hf : 16 * u + 3 * (potential u 0 + potential u (2 * v)) ≤
        24 * v + 8 * potential u v := fundBound h
    change 0 + 3 * (potential u 0 + potential u (2 * v)) ≤ 80 * v + 8 * potential u v
    exact Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (16 * u)) _)
      (Nat.le_trans hf (Nat.add_le_add_right (Nat.mul_le_mul_right v (by decide : 24 ≤ 80)) _))

theorem attains {u v : Nat} (h : Reach u v) : Tight u v (policy u v) := by
  unfold policy
  by_cases yes : v = 0 ∨ u = v
  · rw [itePos' yes]
    rcases yes with zero | same
    · rw [zero]; exact fundRich u
    · rw [same]; exact fundEqual v
  · have low : 2 * u ≤ v := h.elim (fun hz => False.elim (yes (Or.inl hz)))
      (fun h' => h'.elim (fun he => False.elim (yes (Or.inr he))) id)
    rw [iteNeg' yes]
    change 0 + 6 * potential u v = 0 + 8 * potential u v
    rw [scarce low]

/-! ## Arbitrary finite decision trees with the stated terminal value -/

inductive Tree : Nat → Type where
  | leaf : Tree 0
  | node {n : Nat} (a : Action) (child : Bool → Tree n) : Tree (n+1)

/-- One numerator with denominator 8^n. Only the false child of solo is used. -/
def total (flow : Action → Nat → Nat → Nat) (terminal : Nat → Nat → Nat) (u : Nat) :
    {n : Nat} → Tree n → Nat → Nat
  | _, .leaf, v => terminal u v
  | n+1, .node a child, v =>
    8^n * flow a u v + future a v (fun b => total flow terminal u (child b))

def gains := total (fun a u _ => credit a u) potential
def costs := total (fun a _ v => cost a v) (fun _ _ => 0)

def strategy (u : Nat) : (n v : Nat) → Tree n
  | 0, _ => .leaf
  | n+1, v =>
    let a := policy u v
    .node a fun b => strategy u n (match a with
      | .solo => v
      | .fund | .risk => if b then 0 else 2 * v)

private theorem futureMono {u v : Nat} {f g : Bool → Nat → Nat} (a : Action)
    (h : Reach u v) (le : ∀ b w, Reach u w → f b w ≤ g b w) :
    future a v f ≤ future a v g := by
  cases a with
  | solo => exact Nat.mul_le_mul_left 6 (le false v h)
  | fund | risk =>
    exact Nat.mul_le_mul_left 3
      (Nat.add_le_add (le true _ (branches h).1) (le false _ (branches h).2))

private theorem distribute (a : Action) (u v k : Nat) (f : Bool → Nat → Nat) :
    future a v (fun b w => f b w + k * potential u w) =
    k * future a v (fun _ => potential u) + future a v f := by
  cases a <;> unfold future
  · rw [Nat.mul_add, mulTurn 6 k, Nat.add_comm]
  all_goals rw [Nat.add_add_add_comm, ← Nat.mul_add k, Nat.mul_add 3, mulTurn 3 k, Nat.add_comm]

private theorem regroup (a : Action) (u v n : Nat) (f : Bool → Nat → Nat) :
    8^n * credit a u + future a v (fun b w => f b w + 8^n * potential u w) =
    8^n * (credit a u + future a v (fun _ => potential u)) + future a v f := by
  rw [distribute, ← Nat.add_assoc, ← Nat.mul_add]

private theorem budget (a : Action) (u v n : Nat) (f : Bool → Nat → Nat) :
    8^n * (cost a v + 8 * potential u v) + future a v f =
    (8^n * cost a v + future a v f) + 8^(n+1) * potential u v := by
  rw [Nat.mul_add, ← mulAssocNat, Nat.add_right_comm, Nat.pow_succ]

theorem treeBound {u v n : Nat} (h : Reach u v) (t : Tree n) :
    gains u t v ≤ costs u t v + 8^n * potential u v := by
  induction t generalizing v with
  | leaf =>
    change potential u v ≤ 0 + 1 * potential u v
    rw [Nat.zero_add, Nat.one_mul]
    exact Nat.le_refl _
  | @node n a child ih =>
    let f := fun b => costs u (child b)
    apply Nat.le_trans _ (Nat.le_of_eq (budget a u v n f))
    apply Nat.le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left (8^n) (bellman h a)) _)
    apply Nat.le_trans _ (Nat.le_of_eq (regroup a u v n f))
    exact Nat.add_le_add_left (futureMono (f := fun b => gains u (child b))
      (g := fun b w => f b w + 8^n * potential u w) a h (fun b _ hw => ih b hw)) _

theorem strategyTight {u v : Nat} (h : Reach u v) (n : Nat) :
    gains u (strategy u n v) v = costs u (strategy u n v) v + 8^n * potential u v := by
  induction n generalizing v with
  | zero =>
    change potential u v = 0 + 1 * potential u v
    rw [Nat.zero_add, Nat.one_mul]
  | succ n ih =>
    let a := policy u v
    let child := fun b : Bool => strategy u n (match a with
      | .solo => v
      | .fund | .risk => if b then 0 else 2 * v)
    let f := fun b => costs u (child b)
    have eq : future a v (fun b => gains u (child b)) =
        future a v (fun b w => f b w + 8^n * potential u w) := by
      unfold f child
      cases a with
      | solo => exact congrArg (6 * ·) (ih h)
      | fund | risk =>
        exact congrArg (3 * ·) (addCongr (ih (branches h).1) (ih (branches h).2))
    change 8^n * credit a u + future a v (fun b => gains u (child b)) =
      (8^n * cost a v + future a v f) + 8^(n+1) * potential u v
    rw [eq, regroup, show credit a u + future a v (fun _ => potential u) =
      cost a v + 8 * potential u v from attains h, budget]

#print axioms branches
#print axioms bellman
#print axioms attains
#print axioms treeBound
#print axioms strategyTight

end VoiceValue
