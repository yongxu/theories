import Questions

/-! An instance from the real inputs. No assumption on the network or its accuracy. -/
set_option autoImplicit false
namespace Asked.Carry

abbrev Pair (p : Nat) := Fin p × Fin p
abbrev raw {p : Nat} (z : Pair p) := z.1.val + z.2.val
def residue {p : Nat} (z : Pair p) := raw z % p
def oddBit (n : Nat) : Bool := decide (n % 2 = 1)
def parity {p : Nat} (z : Pair p) := oddBit (raw z)
def carry {p : Nat} (z : Pair p) := decide (p ≤ raw z)

variable {p : Nat}

theorem oneWrap (z : Pair p) :
    raw z = residue z + (if carry z then p else 0) := by
  have lt : raw z < p+p := Nat.add_lt_add z.1.isLt z.2.isLt
  unfold residue carry
  by_cases h : p ≤ raw z
  · rw [if_pos (decide_eq_true h), Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show raw z - p < p by omega)]
    omega
  · rw [if_neg (by simpa using h : ¬ decide (p ≤ raw z) = true)]
    rw [Nat.mod_eq_of_lt (by omega : raw z < p), Nat.add_zero]

theorem offset (hp : p % 2 = 1) (z : Pair p) :
    (parity z ^^ carry z) = oddBit (residue z) := by
  have h := oneWrap z
  unfold parity oddBit
  cases eq : carry z with
  | false =>
    rw [eq] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
    rw [h]
    simp
  | true =>
    rw [eq] at h
    simp only [↓reduceIte] at h
    by_cases small : residue z % 2 = 1
    · have other : raw z % 2 ≠ 1 := by omega
      simp [small, other]
    · have other : raw z % 2 = 1 := by omega
      simp [small, other]

def bias : Item (Pair p) → Bool
  | none => false
  | some z => oddBit (residue z)

theorem offsetAt (hp : p % 2 = 1) (x : Item (Pair p)) :
    change parity carry x = bias x := by
  cases x with
  | none => rfl
  | some z => exact offset hp z

theorem sameAnswer (hp : p % 2 = 1) (a b : Item (Pair p)) :
    answer parity (a,b) = answer carry (a,b) ↔ bias a = bias b := by
  rw [edge, offsetAt hp, offsetAt hp]

/-- Exact even for questions chosen in light of previous answers.
  To distinguish the two named explanations an actual returned comparison
  must cross residue parity (or compare an odd residue to the reference). -/
theorem sameRun (hp : p % 2 = 1) (r : Rule (Pair p)) (n : Nat) :
    log r parity n = log r carry n ↔
      ∀ a b d, ((a,b),d) ∈ log r parity n → bias a = bias b := by
  rw [sameLog]
  constructor
  · exact fun eq a b d m => (sameAnswer hp a b).mp (eq (a,b) d m)
  · rintro eq ⟨a,b⟩ d m
    exact (sameAnswer hp a b).mpr (eq a b d m)

theorem sameResidue (hp : p % 2 = 1) (a b : Pair p) (e : residue a = residue b) :
    answer parity (some a, some b) = answer carry (some a, some b) := by
  apply (sameAnswer hp _ _).mpr
  simp [bias, e]

/-- A witness against treating the order of the arguments as the same feature. -/
def greater (z : Pair 23) := decide (z.1.val > z.2.val)

theorem separateOrder :
    let a : Pair 23 := (2,7)
    let b : Pair 23 := (15,17)
    let c : Pair 23 := (6,3)
    residue a = residue b ∧ residue a = residue c ∧
    parity a ≠ parity b ∧ greater a = greater b ∧
    parity a = parity c ∧ greater a ≠ greater c := by decide

end Asked.Carry
