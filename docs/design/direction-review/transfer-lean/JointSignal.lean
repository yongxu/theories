import Signal

/-!
# Two individually insufficient reports of a shared effect

The two sources may have different integer values. The known relation
is only equality of their doubled residues modulo g. Include zero
moduli (exact observations) and negative sensor moduli.
-/

namespace JointSignal

def Enough (g p q : Int) := g ∣ 2 * (Int.lcm p q : Int)

theorem common (p q k : Int) (hp : p ∣ k) (hq : q ∣ k) : (Int.lcm p q : Int) ∣ k :=
  Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr
    (Int.lcm_dvd (Int.dvd_natAbs.mpr hp) (Int.dvd_natAbs.mpr hq)))

/-- Extended Euclid by division, returning the actual multipliers.
The division version also works when one input is zero. -/
def bez : Nat → Nat → Int × Int
  | 0, _ => (0,1)
  | u+1, v =>
    let w := bez (v % (u+1)) (u+1)
    (w.2 - w.1 * (v / (u+1) : Nat),w.1)
termination_by u _ => u
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

private theorem division (a b r s x y : Int) (h : b = r + a*s) :
    (y - x*s)*a + x*b = x*r + y*a := by
  rw [h,Int.sub_mul,Int.mul_add,Int.mul_right_comm x s a,Int.mul_assoc x a s]
  omega

theorem bezEq (u v : Nat) :
    (bez u v).1 * u + (bez u v).2 * v = (Nat.gcd u v : Int) := by
  induction u using Nat.strongRecOn generalizing v with
  | ind u ih =>
    cases u with
    | zero =>
      rw [bez,Nat.gcd_zero_left]
      dsimp only
      rw [Int.zero_mul,Int.zero_add,Int.one_mul]
    | succ u =>
      have recEq := ih _ (Nat.mod_lt v (Nat.succ_pos u)) (u+1)
      have eq := congrArg Nat.cast (α := Nat) (β := Int) (Nat.mod_add_div v (u+1)).symm
      rw [Int.natCast_add,Int.natCast_mul] at eq
      rw [bez,Nat.gcd_rec]
      exact (division _ _ _ _ _ _ eq).trans recEq

def decode (g p q l r : Int) : Int :=
  if p = 0 then 2*l % g else
    let k := p.natAbs.gcd q.natAbs
    let u := p.natAbs / k
    let v := q.natAbs / k
    let pair := bez u v
    (pair.2 * v * (2*l) + pair.1 * u * (2*r)) % g

private theorem first (p q : Int) :
    (Int.lcm p q : Int) ∣ ((q.natAbs / (p.natAbs.gcd q.natAbs) : Nat) : Int) * p := by
  have eq : (Int.lcm p q : Int) =
      ((q.natAbs / (p.natAbs.gcd q.natAbs) : Nat) : Int) * (p.natAbs:Int) := by
    rw [← Int.natCast_mul,Nat.mul_comm,← Nat.mul_div_assoc p.natAbs (Nat.gcd_dvd_right _ _)]
    exact congrArg Nat.cast (Nat.lcm_eq_mul_div _ _)
  rw [eq]
  exact Int.mul_dvd_mul_left _ Int.natAbs_dvd_self

private theorem scale {g p k : Int} (ok : g ∣ 2 * (k*p)) (x : Int) :
    (k * (2 * (x % p))) % g = (k * (2*x)) % g := by
  have h : p ∣ (x%p-x) := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod x p))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,← Int.mul_sub,
    ← Int.mul_sub,Int.mul_left_comm k 2,← Int.mul_assoc]
  rw [← Int.mul_assoc] at ok
  exact Int.dvd_trans ok (Int.mul_dvd_mul_left _ h)

private theorem extend {g p q k : Int} (h : Enough g p q)
    (dvd : (Int.lcm p q : Int) ∣ k * p) (a : Int) :
    g ∣ 2 * (a*k*p) := by
  rw [Int.mul_assoc a,Int.mul_left_comm]
  exact Int.dvd_trans (Int.dvd_trans h (Int.mul_dvd_mul_left 2 dvd)) (Int.dvd_mul_left _ _)

theorem combine {g p q : Int} (ok : Enough g p q) :
    ∀ x y : Int, 2*x % g = 2*y % g →
      decode g p q (x % p) (y % q) = 2*x % g := by
  intro x y same
  by_cases zero : p = 0
  · rw [decode,if_pos zero,zero,Int.emod_zero]
  let r := p.natAbs.gcd q.natAbs
  let u := p.natAbs / r
  let v := q.natAbs / r
  have pos : 0 < r := Nat.gcd_pos_of_pos_left q.natAbs (by omega)
  let a := (bez u v).1
  let b := (bez u v).2
  have h := bezEq u v
  rw [show Nat.gcd u v = 1 from (Nat.coprime_div_gcd_div_gcd pos).gcd_eq_one] at h
  let A := b * v
  let B := a * u
  have left : g ∣ 2 * (A * p) := extend ok (first p q) b
  have rev : Enough g q p := by
    unfold Enough at *
    rwa [Int.lcm_comm]
  have right : g ∣ 2 * (B * q) := by
    have d := first q p
    rw [Nat.gcd_comm] at d
    exact extend rev d a
  rw [decode,if_neg zero]
  change (A*(2*(x%p)) + B*(2*(y%q))) % g = _
  have switch : (B*(2*y)) % g = (B*(2*x)) % g := by
    rw [Int.mul_emod B,← same,← Int.mul_emod]
  have sum : A+B = 1 := (Int.add_comm A B).trans h
  rw [Int.add_emod,scale left,scale right,switch,← Int.add_emod,← Int.add_mul,sum,Int.one_mul]

theorem combineIff (g p q : Int) :
    (∃ read : Int → Int → Int, ∀ x y : Int, 2*x % g = 2*y % g →
      read (x % p) (y % q) = 2*x % g) ↔ Enough g p q := by
  refine ⟨?_,fun h => ⟨_,combine h⟩⟩
  rintro ⟨read,ok⟩
  have eq := ok (Int.lcm p q) (Int.lcm p q) rfl
  rw [Int.dvd_iff_emod_eq_zero.mp (Int.dvd_lcm_left _ _),
    Int.dvd_iff_emod_eq_zero.mp (Int.dvd_lcm_right _ _)] at eq
  have zero := ok 0 0 rfl
  rw [Int.zero_emod,Int.zero_emod,Int.mul_zero,Int.zero_emod] at zero
  exact Int.dvd_iff_emod_eq_zero.mpr (eq.symm.trans zero)

/-- At g = 4 one parity report already suffices. -/
theorem binary (p q : Int) :
    Enough 4 p q ↔ (2:Int) ∣ p ∨ (2:Int) ∣ q := by
  constructor
  · intro ok
    have h := Int.dvd_trans ok (Int.mul_dvd_mul_left 2 (common p q (p*q)
      (Int.dvd_mul_right _ _) (Int.dvd_mul_left _ _)))
    by_cases hp : (2:Int) ∣ p
    · exact .inl hp
    right
    have even : (p*q) % 2 = 0 := by omega
    rw [Int.mul_emod,show p % 2 = 1 by omega,Int.one_mul] at even
    omega
  · intro ok
    have h : (2:Int) ∣ (Int.lcm p q : Int) :=
      ok.elim (fun h => Int.dvd_trans h (Int.dvd_lcm_left _ _))
        (fun h => Int.dvd_trans h (Int.dvd_lcm_right _ _))
    exact Int.mul_dvd_mul_left 2 h

#print axioms common
#print axioms bezEq
#print axioms combine
#print axioms combineIff
#print axioms binary

end JointSignal
