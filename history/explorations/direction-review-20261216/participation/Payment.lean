import Dao.Core.Observation

/-!
The same eight-batch review on a successful sequence of encounters.
Whether a receipt is correct or whether the next encounter occurs is
deliberately not inferred from solvency. Billing rules and causal splicing.
-/
set_option autoImplicit false
namespace Participation.Payment

/-- Packets consumed by an uninterrupted review of a nonempty letter.
    The reviewer does not know this number before buying. -/
structure Visit where
  packets : Nat
  positive : 0 < packets
  limited : packets ≤ 8
  fee : Nat

def Visit.cost (v : Visit) := 32*v.packets + v.fee

def charges : List Visit → Nat
  | [] => 0
  | v::vs => v.cost + charges vs

def packets : List Visit → Nat
  | [] => 0
  | v::vs => v.packets + packets vs

def fees : List Visit → Nat
  | [] => 0
  | v::vs => v.fee + fees vs

/-- Run the very same full receipts without hitting a funding cut.
    The reserve for an outstanding invitation is a commitment, not spent. -/
def Funded (reserve : Nat) : Nat → List Visit → Prop
  | cash, [] => 64 ≤ cash
  | cash, v::vs => 64 + v.cost + (if vs.isEmpty then 0 else reserve) ≤ cash ∧
      Funded reserve (cash-v.cost) vs

theorem total (vs : List Visit) : charges vs = 32*packets vs + fees vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [charges, Visit.cost, packets, fees, ih]
    omega

theorem paid {vs : List Visit} {r b : Nat} (h : Funded r b vs) :
    64 + charges vs ≤ b := by
  induction vs generalizing b with
  | nil => exact h
  | cons v vs ih =>
    rw [Funded] at h
    have := ih h.2
    rw [charges]
    omega

theorem batchIff (vs : List Visit) (b : Nat) :
    Funded 0 b vs ↔ 64 + charges vs ≤ b := by
  refine ⟨paid,?_⟩
  induction vs generalizing b with
  | nil => exact fun h => h
  | cons v vs ih =>
    rw [charges,Funded]
    intro h
    exact ⟨by simp; omega,ih _ (by omega)⟩

/-- A second 32-packet opportunity plus up to three relays. If at least
    three remain *after* the whole list, no earlier window needs to stop. -/
theorem threeLeft (vs : List Visit) (b : Nat) (spare : 64 + charges vs + 3 ≤ b) :
    Funded 35 b vs := by
  induction vs generalizing b with
  | nil =>
    rw [charges] at spare
    rw [Funded]
    omega
  | cons v vs ih =>
    rw [charges] at spare
    rw [Funded]
    refine ⟨?_,ih _ (by omega)⟩
    cases vs with
    | nil => simp; omega
    | cons u us =>
      have pos := u.positive
      simp only [charges,Visit.cost] at spare
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Visit.cost]
      omega

/-- With 32-aligned money, any positive total relay charge of at most 29
    uses one block's worth of headroom. The identity of a short route
    cannot change the feasibility of *all* uninterrupted reviews. -/
theorem aligned (vs : List Visit) (k : Nat) (positive : 0 < fees vs)
    (small : fees vs ≤ 29) (r : Nat) (rule : r = 0 ∨ r = 35) :
    Funded r (64+32*k) vs ↔ packets vs + 1 ≤ k := by
  constructor
  · intro h
    have c := paid h
    rw [total] at c
    omega
  · intro fit
    rcases rule with rfl|rfl
    · rw [batchIff,total]
      omega
    · apply threeLeft
      rw [total]
      omega

theorem sameRoom (xs ys : List Visit) (k : Nat) (same : packets xs = packets ys)
    (px : 0 < fees xs) (py : 0 < fees ys) (sx : fees xs ≤ 29) (sy : fees ys ≤ 29) :
    Funded 0 (64+32*k) xs ↔ Funded 35 (64+32*k) ys := by
  rw [aligned xs k px sx 0 (.inl rfl),aligned ys k py sy 35 (.inr rfl),same]

theorem firstOnly (v : Visit) (toll : 0 < v.fee) (cash : Nat) (cap : cash ≤ 352) :
    cash - v.cost < 320 := by
  have := v.positive
  unfold Visit.cost
  omega

/-- A stopped inquiry may use the remaining slack without delivering a
    decision. With no income, paying up to the last affordable batch
    excludes even one later batch at the original floor. -/
theorem consumed (cash used : Nat) (next : cash < 64 + used + 32) (fee : Nat) :
    cash - used < 64 + fee + 32 := by omega

/-- The gate is not a physical lower bound. An available first packet
    need not pay for the worst case. -/
theorem distinctPromises :
    (64 + 32 ≤ 96 ∧ 96 < 64 + 8 * 32) ∧
    (∀ n : Nat, 1 ≤ n → n ≤ 8 → 64 + 32 * n ≤ 320) ∧
    (∀ b : Nat, (∀ n : Nat, 1 ≤ n → n ≤ 8 → 64 + 32 * n ≤ b) → 320 ≤ b) :=
  ⟨by decide, by intro n h ha; omega, fun _ h => h 8 (by decide) (by decide)⟩

end Participation.Payment
