import Init

/-!
# Characteristic-Free `ℤ` Exterior CAR Algebra on Finite Fock Space (`CrossScaleUnification.ExteriorCAR`)

Row `CS3` (Third Mother Pillar, L1 `[]` zero-axiom `Init`-only core, 6 December 2026).
Imports NOTHING beyond Lean core `Init` (zero Mathlib, zero `propext`, zero `Classical.choice`,
zero `Quot.sound`, zero `sorry`, zero `private`/`lemma`/`class`/unnamed `instance`).

Every algebraic helper over `Nat`, `Bool`, and `Int` is proved constructively without invoking core
`simp`-backed `Int` lemmas (so `#print axioms` stays strictly `[]`).

Formalizes the Jordan–Wigner creation (`createOp`) and annihilation (`annihOp`) operators on the
`2^n`-dimensional `ℤ`-valued finite Fock space `FockState n := FockBasis n → Int` for arbitrary
`n : Nat`:
1. **`car_LL_anticomm`:** `{L_i, L_j} = 0` (`createOp i (createOp j ψ) s + createOp j (createOp i ψ) s = 0`).
2. **`car_DD_anticomm`:** `{D_i, D_j} = 0` (`annihOp i (annihOp j ψ) s + annihOp j (annihOp i ψ) s = 0`).
3. **`car_DL_anticomm`:** `{D_j, L_i} = δ_{ij} I` (`annihOp j (createOp i ψ) s + createOp i (annihOp j ψ) s = carDelta i j (ψ s)`).
4. **`unsigned_create_breaks_anticomm`:** Rule-2 sharpness witness showing that dropping the
   Jordan–Wigner parity sign makes `{L_0, L_1}` nonzero at `n = 2`.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace CrossScaleUnification

/-! ## 1. Finite Binary Fock Basis & Jordan–Wigner Parity Sign -/

/-- Exact `2^n`-element occupation-number basis for `n` fermionic modes. -/
inductive FockBasis : Nat → Type where
  | nil : FockBasis 0
  | cons : Bool → FockBasis n → FockBasis (n + 1)

/-- `ℤ`-valued Fock state vector on `n` modes (characteristic-free). -/
abbrev FockState (n : Nat) : Type := FockBasis n → Int

/-- Occupation bit of mode `i` in basis vector `s`. -/
def getBit : {n : Nat} → FockBasis n → Fin n → Bool
  | _, .nil, i => nomatch i
  | _, .cons b _, ⟨0, _⟩ => b
  | _, .cons _ rest, ⟨k + 1, hk⟩ => getBit rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Flip or overwrite mode `i` in basis vector `s` with Boolean `v`. -/
def setBit : {n : Nat} → FockBasis n → Fin n → Bool → FockBasis n
  | _, .nil, i, _ => nomatch i
  | _, .cons _ rest, ⟨0, _⟩, v => .cons v rest
  | _, .cons b rest, ⟨k + 1, hk⟩, v =>
    .cons b (setBit rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v)

/-- Jordan–Wigner parity `(# of occupied modes strictly below i) mod 2`. -/
def parityBelow : {n : Nat} → FockBasis n → Fin n → Bool
  | _, .nil, i => nomatch i
  | _, .cons _ _, ⟨0, _⟩ => false
  | _, .cons b rest, ⟨k + 1, hk⟩ =>
    Bool.xor b (parityBelow rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Apply a Boolean sign (`false ↦ +x`, `true ↦ -x`). -/
def applySign : Bool → Int → Int
  | false, x => x
  | true, x => -x

/-- Fermionic creation operator `(L_i ψ)(s)` on `FockState n`. -/
def createOp {n : Nat} (i : Fin n) (ψ : FockState n) (s : FockBasis n) : Int :=
  match getBit s i with
  | true => applySign (parityBelow s i) (ψ (setBit s i false))
  | false => 0

/-- Fermionic annihilation operator `(D_i ψ)(s)` on `FockState n`. -/
def annihOp {n : Nat} (i : Fin n) (ψ : FockState n) (s : FockBasis n) : Int :=
  match getBit s i with
  | false => applySign (parityBelow s i) (ψ (setBit s i true))
  | true => 0

/-- Unsigned creation operator `(U_i ψ)(s)` without the Jordan–Wigner parity factor. -/
def unsignedCreateOp {n : Nat} (i : Fin n) (ψ : FockState n) (s : FockBasis n) : Int :=
  match getBit s i with
  | true => ψ (setBit s i false)
  | false => 0

/-- Kronecker delta multiplier `δ_{ij} * x`. -/
def carDelta {n : Nat} (i j : Fin n) (x : Int) : Int :=
  match Nat.beq i.val j.val with
  | true => x
  | false => 0

/-! ## 2. Constructive `Init`-Only Arithmetic, Basis, and Parity Helpers (`[]` Axioms) -/

theorem natBeqSelf : ∀ k : Nat, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => natBeqSelf k

theorem natBeqFalseOfNe : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natBeqFalseOfNe a b (fun hEq => h (congrArg Nat.succ hEq))

theorem finExtVal {n : Nat} : {i j : Fin n} → i.val = j.val → i = j
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

theorem nat_sub_succ_succ (m : Nat) : ∀ n : Nat, (m + 1) - (n + 1) = m - n
  | 0 => rfl
  | n + 1 => congrArg Nat.pred (nat_sub_succ_succ m n)

theorem nat_sub_self : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (nat_sub_succ_succ n n).trans (nat_sub_self n)

theorem nat_zero_add : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

theorem int_subNatNat_self (n : Nat) : Int.subNatNat n n = 0 := by
  unfold Int.subNatNat
  rw [nat_sub_self n]
  all_goals rfl

theorem int_add_zero : ∀ x : Int, x + 0 = x
  | .ofNat _ => rfl
  | .negSucc _ => rfl

theorem int_zero_add : ∀ x : Int, 0 + x = x
  | .ofNat m => congrArg Int.ofNat (nat_zero_add m)
  | .negSucc _ => rfl

theorem int_neg_neg : ∀ x : Int, -(-x) = x
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => rfl

theorem int_add_right_neg : ∀ x : Int, x + (-x) = 0
  | .ofNat 0 => rfl
  | .ofNat (m + 1) => int_subNatNat_self (m + 1)
  | .negSucc m => int_subNatNat_self (m + 1)

theorem int_add_left_neg : ∀ x : Int, (-x) + x = 0
  | .ofNat 0 => rfl
  | .ofNat (m + 1) => int_subNatNat_self (m + 1)
  | .negSucc m => int_subNatNat_self (m + 1)

theorem bool_xor_not_left : ∀ b c : Bool, Bool.xor (!b) c = !(Bool.xor b c)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem bool_xor_not_right : ∀ b c : Bool, Bool.xor b (!c) = !(Bool.xor b c)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem applySign_zero : ∀ p : Bool, applySign p 0 = 0
  | false => rfl
  | true => rfl

theorem applySign_xor_self : ∀ (p : Bool) (x : Int), applySign p (applySign p x) = x
  | false, _ => rfl
  | true, x => int_neg_neg x

theorem applySign_not_add_zero : ∀ (p q : Bool) (x : Int),
    applySign p (applySign (!q) x) + applySign q (applySign p x) = 0
  | false, false, x => int_add_left_neg x
  | false, true, x => int_add_right_neg x
  | true, false, x => by
    change -(-x) + (-x) = 0
    rw [int_neg_neg x]
    exact int_add_right_neg x
  | true, true, x => by
    change (-x) + (-(-x)) = 0
    rw [int_neg_neg x]
    exact int_add_left_neg x

theorem applySign_add_not_zero : ∀ (p q : Bool) (x : Int),
    applySign p (applySign q x) + applySign q (applySign (!p) x) = 0
  | false, false, x => int_add_right_neg x
  | false, true, x => by
    change (-x) + (-(-x)) = 0
    rw [int_neg_neg x]
    exact int_add_left_neg x
  | true, false, x => int_add_left_neg x
  | true, true, x => by
    change -(-x) + (-x) = 0
    rw [int_neg_neg x]
    exact int_add_right_neg x

theorem getBit_setBit_same : ∀ {n : Nat} (s : FockBasis n) (i : Fin n) (v : Bool),
    getBit (setBit s i v) i = v
  | _, .nil, i, _ => nomatch i
  | _, .cons _ _, ⟨0, _⟩, _ => rfl
  | _, .cons _ rest, ⟨k + 1, hk⟩, v =>
    getBit_setBit_same rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v

theorem getBit_setBit_ne : ∀ {n : Nat} (s : FockBasis n) (i j : Fin n) (v : Bool),
    i.val ≠ j.val → getBit (setBit s i v) j = getBit s j
  | _, .nil, i, _, _, _ => nomatch i
  | _, .cons _ _, ⟨0, _⟩, ⟨0, _⟩, _, hne => False.elim (hne rfl)
  | _, .cons _ _, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _ => rfl
  | _, .cons _ _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _ => rfl
  | _, .cons _ rest, ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩, v, hne =>
    getBit_setBit_ne rest ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ v
      (fun hEq => hne (congrArg Nat.succ hEq))

theorem setBit_same : ∀ {n : Nat} (s : FockBasis n) (i : Fin n) (u v : Bool),
    setBit (setBit s i u) i v = setBit s i v
  | _, .nil, i, _, _ => nomatch i
  | _, .cons _ _, ⟨0, _⟩, _, _ => rfl
  | _, .cons b rest, ⟨k + 1, hk⟩, u, v =>
    congrArg (FockBasis.cons b) (setBit_same rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ u v)

theorem setBit_getBit : ∀ {n : Nat} (s : FockBasis n) (i : Fin n) (v : Bool),
    getBit s i = v → setBit s i v = s
  | _, .nil, i, _, _ => nomatch i
  | _, .cons _ _, ⟨0, _⟩, _, h =>
    match h with
    | rfl => rfl
  | _, .cons b rest, ⟨k + 1, hk⟩, v, h =>
    congrArg (FockBasis.cons b) (setBit_getBit rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v h)

theorem setBit_comm : ∀ {n : Nat} (s : FockBasis n) (i j : Fin n) (u v : Bool),
    i.val ≠ j.val → setBit (setBit s i u) j v = setBit (setBit s j v) i u
  | _, .nil, i, _, _, _, _ => nomatch i
  | _, .cons _ _, ⟨0, _⟩, ⟨0, _⟩, _, _, hne => False.elim (hne rfl)
  | _, .cons _ _, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _, _ => rfl
  | _, .cons _ _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _, _ => rfl
  | _, .cons b rest, ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩, u, v, hne =>
    congrArg (FockBasis.cons b)
      (setBit_comm rest ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ u v
        (fun hEq => hne (congrArg Nat.succ hEq)))

theorem parityBelow_setBit_same : ∀ {n : Nat} (s : FockBasis n) (i : Fin n) (v : Bool),
    parityBelow (setBit s i v) i = parityBelow s i
  | _, .nil, i, _ => nomatch i
  | _, .cons _ _, ⟨0, _⟩, _ => rfl
  | _, .cons b rest, ⟨k + 1, hk⟩, v =>
    congrArg (Bool.xor b) (parityBelow_setBit_same rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v)

theorem parityBelow_setBit_of_gt : ∀ {n : Nat} (s : FockBasis n) (i j : Fin n) (v : Bool),
    j.val < i.val → parityBelow (setBit s i v) j = parityBelow s j
  | _, .nil, i, _, _, _ => nomatch i
  | _, .cons _ _, ⟨0, _⟩, ⟨_, _⟩, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | _, .cons _ _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _ => rfl
  | _, .cons b rest, ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩, v, hlt =>
    congrArg (Bool.xor b)
      (parityBelow_setBit_of_gt rest ⟨i', Nat.lt_of_succ_lt_succ hi⟩
        ⟨j', Nat.lt_of_succ_lt_succ hj⟩ v (Nat.lt_of_succ_lt_succ hlt))

theorem parityBelow_setBit_flip_of_lt : ∀ {n : Nat} (s : FockBasis n) (i j : Fin n),
    i.val < j.val → parityBelow (setBit s i (!getBit s i)) j = !(parityBelow s j)
  | _, .nil, i, _, _ => nomatch i
  | _, .cons _ _, _, ⟨0, _⟩, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | _, .cons b rest, ⟨0, _⟩, ⟨k + 1, hk⟩, _ =>
    bool_xor_not_left b (parityBelow rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
  | _, .cons b rest, ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩, hlt =>
    (congrArg (Bool.xor b)
      (parityBelow_setBit_flip_of_lt rest ⟨i', Nat.lt_of_succ_lt_succ hi⟩
        ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hlt))).trans
      (bool_xor_not_right b (parityBelow rest ⟨j', Nat.lt_of_succ_lt_succ hj⟩))

/-! ## 3. Exact Characteristic-Free `ℤ` Canonical Anticommutation Relations -/

theorem car_LL_lt {n : Nat} (i j : Fin n) (hlt : i.val < j.val)
    (ψ : FockState n) (s : FockBasis n) :
    createOp i (createOp j ψ) s + createOp j (createOp i ψ) s = 0 := by
  have hne : i.val ≠ j.val := fun hEq => Nat.lt_irrefl i.val (hEq ▸ hlt)
  have hne' : j.val ≠ i.val := fun hEq => hne hEq.symm
  unfold createOp
  cases hbi : getBit s i with
  | false =>
    cases hbj : getBit s j with
    | false => rfl
    | true =>
      dsimp only
      rw [getBit_setBit_ne s j i false hne', hbi]
      dsimp only
      rw [applySign_zero]
      rfl
  | true =>
    cases hbj : getBit s j with
    | false =>
      dsimp only
      rw [getBit_setBit_ne s i j false hne, hbj]
      dsimp only
      rw [applySign_zero]
      rfl
    | true =>
      dsimp only
      rw [getBit_setBit_ne s i j false hne, hbj, getBit_setBit_ne s j i false hne', hbi]
      dsimp only
      have hFlip := parityBelow_setBit_flip_of_lt s i j hlt
      rw [hbi] at hFlip
      change parityBelow (setBit s i false) j = !(parityBelow s j) at hFlip
      rw [hFlip, parityBelow_setBit_of_gt s j i false hlt, setBit_comm s i j false false hne]
      exact applySign_not_add_zero (parityBelow s i) (parityBelow s j)
        (ψ (setBit (setBit s j false) i false))

theorem car_LL_gt {n : Nat} (i j : Fin n) (hgt : j.val < i.val)
    (ψ : FockState n) (s : FockBasis n) :
    createOp i (createOp j ψ) s + createOp j (createOp i ψ) s = 0 := by
  have hne : j.val ≠ i.val := fun hEq => Nat.lt_irrefl j.val (hEq ▸ hgt)
  have hne' : i.val ≠ j.val := fun hEq => hne hEq.symm
  unfold createOp
  cases hbi : getBit s i with
  | false =>
    cases hbj : getBit s j with
    | false => rfl
    | true =>
      dsimp only
      rw [getBit_setBit_ne s j i false hne, hbi]
      dsimp only
      rw [applySign_zero]
      rfl
  | true =>
    cases hbj : getBit s j with
    | false =>
      dsimp only
      rw [getBit_setBit_ne s i j false hne', hbj]
      dsimp only
      rw [applySign_zero]
      rfl
    | true =>
      dsimp only
      rw [getBit_setBit_ne s i j false hne', hbj, getBit_setBit_ne s j i false hne, hbi]
      dsimp only
      have hFlip := parityBelow_setBit_flip_of_lt s j i hgt
      rw [hbj] at hFlip
      change parityBelow (setBit s j false) i = !(parityBelow s i) at hFlip
      rw [hFlip, parityBelow_setBit_of_gt s i j false hgt, setBit_comm s i j false false hne']
      exact applySign_add_not_zero (parityBelow s i) (parityBelow s j)
        (ψ (setBit (setBit s j false) i false))

/-- **Creation Anticommutation (`car_LL_anticomm`):**
`{L_i, L_j} = 0` over exact `ℤ` for all `n`, all modes `i, j`, all `ψ`, and all basis states `s`. -/
theorem car_LL_anticomm {n : Nat} (i j : Fin n) (ψ : FockState n) (s : FockBasis n) :
    createOp i (createOp j ψ) s + createOp j (createOp i ψ) s = 0 := by
  cases Nat.lt_trichotomy i.val j.val with
  | inl hlt => exact car_LL_lt i j hlt ψ s
  | inr h =>
    cases h with
    | inl hEq =>
      have hij : i = j := finExtVal hEq
      subst hij
      unfold createOp
      cases hbi : getBit s i with
      | false => rfl
      | true =>
        dsimp only
        rw [getBit_setBit_same]
        dsimp only
        rw [applySign_zero]
        rfl
    | inr hgt => exact car_LL_gt i j hgt ψ s

theorem car_DD_lt {n : Nat} (i j : Fin n) (hlt : i.val < j.val)
    (ψ : FockState n) (s : FockBasis n) :
    annihOp i (annihOp j ψ) s + annihOp j (annihOp i ψ) s = 0 := by
  have hne : i.val ≠ j.val := fun hEq => Nat.lt_irrefl i.val (hEq ▸ hlt)
  have hne' : j.val ≠ i.val := fun hEq => hne hEq.symm
  unfold annihOp
  cases hbi : getBit s i with
  | true =>
    cases hbj : getBit s j with
    | true => rfl
    | false =>
      dsimp only
      rw [getBit_setBit_ne s j i true hne', hbi]
      dsimp only
      rw [applySign_zero]
      rfl
  | false =>
    cases hbj : getBit s j with
    | true =>
      dsimp only
      rw [getBit_setBit_ne s i j true hne, hbj]
      dsimp only
      rw [applySign_zero]
      rfl
    | false =>
      dsimp only
      rw [getBit_setBit_ne s i j true hne, hbj, getBit_setBit_ne s j i true hne', hbi]
      dsimp only
      have hFlip := parityBelow_setBit_flip_of_lt s i j hlt
      rw [hbi] at hFlip
      change parityBelow (setBit s i true) j = !(parityBelow s j) at hFlip
      rw [hFlip, parityBelow_setBit_of_gt s j i true hlt, setBit_comm s i j true true hne]
      exact applySign_not_add_zero (parityBelow s i) (parityBelow s j)
        (ψ (setBit (setBit s j true) i true))

theorem car_DD_gt {n : Nat} (i j : Fin n) (hgt : j.val < i.val)
    (ψ : FockState n) (s : FockBasis n) :
    annihOp i (annihOp j ψ) s + annihOp j (annihOp i ψ) s = 0 := by
  have hne : j.val ≠ i.val := fun hEq => Nat.lt_irrefl j.val (hEq ▸ hgt)
  have hne' : i.val ≠ j.val := fun hEq => hne hEq.symm
  unfold annihOp
  cases hbi : getBit s i with
  | true =>
    cases hbj : getBit s j with
    | true => rfl
    | false =>
      dsimp only
      rw [getBit_setBit_ne s j i true hne, hbi]
      dsimp only
      rw [applySign_zero]
      rfl
  | false =>
    cases hbj : getBit s j with
    | true =>
      dsimp only
      rw [getBit_setBit_ne s i j true hne', hbj]
      dsimp only
      rw [applySign_zero]
      rfl
    | false =>
      dsimp only
      rw [getBit_setBit_ne s i j true hne', hbj, getBit_setBit_ne s j i true hne, hbi]
      dsimp only
      have hFlip := parityBelow_setBit_flip_of_lt s j i hgt
      rw [hbj] at hFlip
      change parityBelow (setBit s j true) i = !(parityBelow s i) at hFlip
      rw [hFlip, parityBelow_setBit_of_gt s i j true hgt, setBit_comm s i j true true hne']
      exact applySign_add_not_zero (parityBelow s i) (parityBelow s j)
        (ψ (setBit (setBit s j true) i true))

/-- **Annihilation Anticommutation (`car_DD_anticomm`):**
`{D_i, D_j} = 0` over exact `ℤ` for all `n`, all modes `i, j`, all `ψ`, and all basis states `s`. -/
theorem car_DD_anticomm {n : Nat} (i j : Fin n) (ψ : FockState n) (s : FockBasis n) :
    annihOp i (annihOp j ψ) s + annihOp j (annihOp i ψ) s = 0 := by
  cases Nat.lt_trichotomy i.val j.val with
  | inl hlt => exact car_DD_lt i j hlt ψ s
  | inr h =>
    cases h with
    | inl hEq =>
      have hij : i = j := finExtVal hEq
      subst hij
      unfold annihOp
      cases hbi : getBit s i with
      | true => rfl
      | false =>
        dsimp only
        rw [getBit_setBit_same]
        dsimp only
        rw [applySign_zero]
        rfl
    | inr hgt => exact car_DD_gt i j hgt ψ s

theorem car_DL_same {n : Nat} (i : Fin n) (ψ : FockState n) (s : FockBasis n) :
    annihOp i (createOp i ψ) s + createOp i (annihOp i ψ) s = ψ s := by
  unfold annihOp createOp
  cases hbi : getBit s i with
  | false =>
    dsimp only
    rw [getBit_setBit_same, parityBelow_setBit_same, setBit_same, setBit_getBit s i false hbi]
    dsimp only
    rw [applySign_xor_self, int_add_zero]
  | true =>
    dsimp only
    rw [getBit_setBit_same, parityBelow_setBit_same, setBit_same, setBit_getBit s i true hbi]
    dsimp only
    rw [applySign_xor_self, int_zero_add]

theorem car_DL_ne_lt {n : Nat} (i j : Fin n) (hlt : i.val < j.val)
    (ψ : FockState n) (s : FockBasis n) :
    annihOp j (createOp i ψ) s + createOp i (annihOp j ψ) s = 0 := by
  have hne : i.val ≠ j.val := fun hEq => Nat.lt_irrefl i.val (hEq ▸ hlt)
  have hne' : j.val ≠ i.val := fun hEq => hne hEq.symm
  unfold annihOp createOp
  cases hbi : getBit s i with
  | false =>
    cases hbj : getBit s j with
    | false =>
      dsimp only
      rw [getBit_setBit_ne s j i true hne', hbi]
      dsimp only
      rw [applySign_zero]
      rfl
    | true => rfl
  | true =>
    cases hbj : getBit s j with
    | true =>
      dsimp only
      rw [getBit_setBit_ne s i j false hne, hbj]
      dsimp only
      rw [applySign_zero]
      rfl
    | false =>
      dsimp only
      rw [getBit_setBit_ne s j i true hne', hbi, getBit_setBit_ne s i j false hne, hbj]
      dsimp only
      have hFlip := parityBelow_setBit_flip_of_lt s i j hlt
      rw [hbi] at hFlip
      change parityBelow (setBit s i false) j = !(parityBelow s j) at hFlip
      rw [hFlip, parityBelow_setBit_of_gt s j i true hlt, setBit_comm s j i true false hne']
      exact applySign_add_not_zero (parityBelow s j) (parityBelow s i)
        (ψ (setBit (setBit s i false) j true))

theorem car_DL_ne_gt {n : Nat} (i j : Fin n) (hlt : j.val < i.val)
    (ψ : FockState n) (s : FockBasis n) :
    annihOp j (createOp i ψ) s + createOp i (annihOp j ψ) s = 0 := by
  have hne : j.val ≠ i.val := fun hEq => Nat.lt_irrefl j.val (hEq ▸ hlt)
  have hne' : i.val ≠ j.val := fun hEq => hne hEq.symm
  unfold annihOp createOp
  cases hbi : getBit s i with
  | false =>
    cases hbj : getBit s j with
    | false =>
      dsimp only
      rw [getBit_setBit_ne s j i true hne, hbi]
      dsimp only
      rw [applySign_zero]
      rfl
    | true => rfl
  | true =>
    cases hbj : getBit s j with
    | true =>
      dsimp only
      rw [getBit_setBit_ne s i j false hne', hbj]
      dsimp only
      rw [applySign_zero]
      rfl
    | false =>
      dsimp only
      rw [getBit_setBit_ne s j i true hne, hbi, getBit_setBit_ne s i j false hne', hbj]
      dsimp only
      have hFlip := parityBelow_setBit_flip_of_lt s j i hlt
      rw [hbj] at hFlip
      change parityBelow (setBit s j true) i = !(parityBelow s i) at hFlip
      rw [hFlip, parityBelow_setBit_of_gt s i j false hlt, setBit_comm s j i true false hne]
      exact applySign_not_add_zero (parityBelow s j) (parityBelow s i)
        (ψ (setBit (setBit s i false) j true))

/-- **Mixed Fermionic CAR (`car_DL_anticomm`):**
`{D_j, L_i} = δ_{ij} I` over exact `ℤ` for all `n`, all `i, j`, all `ψ`, and all basis states `s`. -/
theorem car_DL_anticomm {n : Nat} (i j : Fin n) (ψ : FockState n) (s : FockBasis n) :
    annihOp j (createOp i ψ) s + createOp i (annihOp j ψ) s = carDelta i j (ψ s) := by
  unfold carDelta
  cases Nat.lt_trichotomy i.val j.val with
  | inl hlt =>
    have hne : i.val ≠ j.val := fun hEq => Nat.lt_irrefl i.val (hEq ▸ hlt)
    rw [natBeqFalseOfNe i.val j.val hne]
    exact car_DL_ne_lt i j hlt ψ s
  | inr h =>
    cases h with
    | inl hEq =>
      have hij : i = j := finExtVal hEq
      subst hij
      rw [natBeqSelf i.val]
      exact car_DL_same i ψ s
    | inr hgt =>
      have hne : i.val ≠ j.val := fun hEq => Nat.lt_irrefl j.val (hEq.symm ▸ hgt)
      rw [natBeqFalseOfNe i.val j.val hne]
      exact car_DL_ne_gt i j hgt ψ s

/-- **Rule-2 Unsigned Sharpness Witness (`unsigned_create_breaks_anticomm`):**
Dropping the Jordan–Wigner parity factor breaks creation anticommutation on `n = 2` modes
(`{U_0, U_1} ≠ 0`), showing that the parity sign is essential rather than cosmetic. -/
theorem unsigned_create_breaks_anticomm :
    ∃ (i j : Fin 2) (ψ : FockState 2) (s : FockBasis 2),
      unsignedCreateOp i (unsignedCreateOp j ψ) s +
        unsignedCreateOp j (unsignedCreateOp i ψ) s ≠ 0 :=
  ⟨⟨0, Nat.zero_lt_succ 1⟩, ⟨1, Nat.lt_succ_self 1⟩, fun _ => 1, .cons true (.cons true .nil),
    by
      change Int.ofNat 2 ≠ Int.ofNat 0
      intro h
      cases h⟩

/-- Bundled canonical anticommutation algebra over `ℤ` for mode count `n`. -/
structure ExteriorCARLaw (n : Nat) : Prop where
  llZero : ∀ (i j : Fin n) (ψ : FockState n) (s : FockBasis n),
    createOp i (createOp j ψ) s + createOp j (createOp i ψ) s = 0
  ddZero : ∀ (i j : Fin n) (ψ : FockState n) (s : FockBasis n),
    annihOp i (annihOp j ψ) s + annihOp j (annihOp i ψ) s = 0
  dlDelta : ∀ (i j : Fin n) (ψ : FockState n) (s : FockBasis n),
    annihOp j (createOp i ψ) s + createOp i (annihOp j ψ) s = carDelta i j (ψ s)

/-- **All Three Canonical `ℤ` CAR Relations Hold for Every Finite Mode Count (`exterior_car_holds`):**
Zero axioms (`[]`), zero Mathlib, zero characteristic restrictions. -/
theorem exterior_car_holds (n : Nat) : ExteriorCARLaw n where
  llZero := car_LL_anticomm
  ddZero := car_DD_anticomm
  dlDelta := car_DL_anticomm

end CrossScaleUnification
