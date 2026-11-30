import Becoming.CoreHelpers

/-!
For positive periods advanced by one at each step, two bounded phase labels occur
together exactly when they agree modulo the greatest common divisor. Each attainable
pair occurs once per window of length the least common multiple, which is also
the first positive return to the initial pair.

* Quiriguá Stela C, A3–A8 and B14–B15, records one paired date. The National
  Museum of the American Indian gives the 260- and 365-day periods and their
  18,980-day return in *The Maya Calendar System*, pp. 8–10 (WT reading 15).
* The L5 card's arithmetic example uses periods 10 and 12. Exactly the 60
  phase pairs of equal parity occur among the 120 possible index pairs.
* The six-step instance is the statement of the kernel's
  `coprime_phase_hits_overlap_from`. Skipping a single tick in that example
  tests the uninterrupted-clock premise from WT reading §E.1.
-/

namespace Becoming.TwoCycles

open Becoming

-- A one-step equation for a natural-valued recursion that respects pointwise
-- equality of its recursive calls. Its proof compares any two sufficient fuels.
private theorem fix_pointwise {α : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → h y < h x → Nat) → Nat)
    (ext : ∀ (x : α) (u v : (y : α) → h y < h x → Nat),
      (∀ y hy, u y hy = v y hy) → F x u = F x v) (x : α) :
    WellFounded.Nat.fix h F x = F x (fun y _ => WellFounded.Nat.fix h F y) := by
  have stable (f : Nat) : ∀ (g : Nat) (z : α) (hf : h z < f) (hg : h z < g),
      WellFounded.Nat.fix.go h F f z hf = WellFounded.Nat.fix.go h F g z hg := by
    induction f with
    | zero => intro g z hf; exact absurd hf (Nat.not_lt_zero _)
    | succ f ih =>
      intro g z hf hg
      cases g with
      | zero => exact absurd hg (Nat.not_lt_zero _)
      | succ g => exact ext z _ _ (fun y hy => ih g y
          (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hf))
          (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hg)))
  have one (f : Nat) (hf : h x < f) :
      WellFounded.Nat.fix.go h F f x hf = F x (fun y _ => WellFounded.Nat.fix h F y) := by
    cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f => exact ext x _ _ (fun y hy => stable f (WellFounded.Nat.eager (h y + 1)) y
        (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hf))
        (WellFounded.Nat.eager_eq _ ▸ Nat.lt_succ_self _))
  exact one (WellFounded.Nat.eager (h x + 1)) (WellFounded.Nat.eager_eq _ ▸ Nat.lt_succ_self _)

private theorem gcd_equation (m n : Nat) :
    m.gcd n = (if m = 0 then n else (n % m).gcd m) := by
  delta Nat.gcd Nat.gcd._unary
  refine Eq.trans (fix_pointwise _ _ ?_ _) ?_
  · rintro ⟨j, k⟩ u v same
    cases j with
    | zero => rfl
    | succ j => exact same _ _
  · cases m <;> rfl

private theorem gcd_base (n : Nat) : Nat.gcd 0 n = n :=
  gcd_equation 0 n

private theorem gcd_step {m n : Nat} (hm : 0 < m) :
    m.gcd n = (n % m).gcd m :=
  (gcd_equation m n).trans (CoreHelpers.ite_neg' (Nat.ne_of_gt hm))

private theorem gcd_divides (m n : Nat) : m.gcd n ∣ m ∧ m.gcd n ∣ n := by
  induction m using Nat.strongRecOn generalizing n with
  | _ m ih =>
    cases m with
    | zero =>
      rw [gcd_base]
      exact ⟨⟨0, rfl⟩, ⟨1, (Nat.mul_one n).symm⟩⟩
    | succ m =>
      have hm := Nat.succ_pos m
      let r := n % m.succ
      let s := n / m.succ
      let d := r.gcd m.succ
      have ⟨splitN, hlt⟩ := CoreHelpers.div_mod_decomp hm n
      obtain ⟨⟨u, hu⟩, hv⟩ := ih r hlt m.succ
      obtain ⟨v, he⟩ := hv
      rw [gcd_step hm]
      refine ⟨⟨v, he⟩, s * v + u, ?_⟩
      calc
        n = s * m.succ + r := splitN
        _ = s * (d * v) + r := congrArg (fun z => s * z + r) he
        _ = d * (s * v) + d * u := (congrArg (· + r) (mul_turn _ _ _)).trans (congrArg (d * (s * v) + ·) hu)
        _ = d * (s * v + u) := (CoreHelpers.mul_add_nat _ _ _).symm

private theorem gcd_pos {m n : Nat} (hm : 0 < m) : 0 < m.gcd n :=
  Nat.pos_of_dvd_of_pos (gcd_divides m n).1 hm

private theorem drop_periods {n : Nat} (hn : 0 < n) (r : Nat) :
    ∀ k : Nat, (k * n + r) % n = r % n
  | 0 => congrArg (· % n) ((congrArg (· + r) (Nat.zero_mul n)).trans (Nat.zero_add r))
  | k + 1 => by
    rw [Nat.succ_mul, Nat.add_right_comm (k * n) n r,
      CoreHelpers.mod_add_self n hn, drop_periods hn r k]

private theorem reduce_shifted_offset {n : Nat} (hn : 0 < n) (T x : Nat) :
    (T + x) % n = (T + x % n) % n := by
  have dx := (CoreHelpers.div_mod_decomp hn x).1
  have h : T + x = (x / n) * n + (T + x % n) :=
    (congrArg (T + ·) dx).trans (Nat.add_left_comm _ _ _)
  exact (congrArg (· % n) h).trans (drop_periods hn _ _)

private theorem mod_zero_iff_dvd {n t : Nat} (hn : 0 < n) : t % n = 0 ↔ n ∣ t := by
  constructor
  · intro h
    refine ⟨t / n, ?_⟩
    calc t = (t / n) * n + t % n := (CoreHelpers.div_mod_decomp hn t).1
      _ = n * (t / n) := by rw [h, Nat.add_zero, Nat.mul_comm]
  · rintro ⟨k, rfl⟩
    have hd := drop_periods hn 0 k
    rw [Nat.add_zero] at hd
    exact (congrArg (· % n) (Nat.mul_comm n k)).trans hd

private theorem reduce_mod_of_dvd {d n : Nat} (hd : 0 < d) (hn : 0 < n)
    (h : d ∣ n) (x : Nat) : (x % n) % d = x % d := by
  obtain ⟨k, hk⟩ := h
  have decomp := (CoreHelpers.div_mod_decomp hn x).1
  have scale : x / n * n = (x / n * k) * d := calc
    x / n * n = x / n * (k * d) := congrArg (x / n * ·) (hk.trans (Nat.mul_comm d k))
    _ = _ := (mul_assoc_nat _ _ _).symm
  exact ((congrArg (· % d) (decomp.trans (congrArg (· + x % n) scale))).trans
    (drop_periods hd _ _)).symm

/-- A shift preserves a phase exactly when its length is a multiple of the period. -/
private theorem same_after_iff_dvd {n : Nat} (hn : 0 < n) (x d : Nat) :
    (x + d) % n = x % n ↔ n ∣ d := by
  constructor
  · intro h
    apply (mod_zero_iff_dvd hn).1
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ m =>
      let c := x * m
      have complete : c + x = x * m.succ := (Nat.mul_succ x m).symm
      have undo (z : Nat) : (c + (x + z)) % m.succ = z % m.succ := by
        rw [← Nat.add_assoc, complete, drop_periods hn]
      have hc : (c + (x + d)) % m.succ = (c + x) % m.succ :=
        (reduce_shifted_offset hn c (x + d)).trans
          ((congrArg (fun r => (c + r) % m.succ) h).trans (reduce_shifted_offset hn c x).symm)
      exact (undo d).symm.trans (hc.trans (undo 0))
  · rintro ⟨k, hk⟩
    rw [hk, Nat.mul_comm n k, Nat.add_comm x, drop_periods hn]

-- Expand products of sums, then sort natural-number sums and products.
local macro "cycle_terms" : conv =>
  `(conv| simp -failIfUnchanged only [CoreHelpers.mul_add_nat, add_mul_split, mul_assoc_nat,
    mul_turn, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
local macro "cycle_arithmetic" : tactic =>
  `(tactic| (conv => lhs; cycle_terms) <;> (conv => rhs; cycle_terms) <;> rfl)

-- Euclid's identity with all four coefficients natural. The quotient transfers
-- copies of the smaller period to the opposite side at each descent.
private theorem balanced_gcd (p q : Nat) :
    ∃ i j k l : Nat, p.gcd q + (p * i + q * j) = p * k + q * l := by
  induction p using Nat.strongRecOn generalizing q with
  | _ p ih =>
    cases p with
    | zero =>
      exact ⟨0, 0, 0, 1, (gcd_base q).trans ((Nat.zero_add (q * 1)).trans (Nat.mul_one q)).symm⟩
    | succ n =>
      let m := n.succ
      let r := q % m
      let s := q / m
      have hm : 0 < m := Nat.succ_pos n
      obtain ⟨decomp, less⟩ := CoreHelpers.div_mod_decomp hm q
      obtain ⟨i, j, k, l, previous⟩ := ih r less m
      have splitQ (v : Nat) : q * v = r * v + m * (s * v) := calc
        q * v = (s * m + r) * v := congrArg (· * v) decomp
        _ = _ := by cycle_arithmetic
      refine ⟨j + s * k, i, l + s * i, k, ?_⟩
      calc
        m.gcd q + (m * (j + s * k) + q * i) =
            (r.gcd m + (r * i + m * j)) + (m * (s * i) + m * (s * k)) := by
              rw [show m.gcd q = r.gcd m from gcd_step hm, splitQ i]
              cycle_arithmetic
        _ = (r * k + m * l) + (m * (s * i) + m * (s * k)) := congrArg (· + _) previous
        _ = m * (l + s * i) + q * k := by rw [splitQ k]; cycle_arithmetic

-- Add the same quantity to both sides so each side contains only multiples
-- of its own period above the specified phase.
private theorem hit_of_balance {p q a b i j k l : Nat}
    (hp : 0 < p) (hq : 0 < q) (ha : a < p) (hb : b < q)
    (bal : a + (p * i + q * j) = b + (p * k + q * l)) :
    ∃ t, t % p = a ∧ t % q = b := by
  obtain ⟨P, hP⟩ := exists_add_of_le hp
  obtain ⟨Q, hQ⟩ := exists_add_of_le hq
  have expand (x y z : Nat) (h : x = y + 1) : x * z = y * z + z :=
    (congrArg (· * z) h).trans (Nat.succ_mul y z)
  have together : a + p * (i + q * j + Q * k) = b + q * (l + p * k + P * j) := calc
    a + p * (i + q * j + Q * k) = a + (p * i + p * (q * j)) + Q * (p * k) := by cycle_arithmetic
    _ = (a + (p * i + q * j)) + (P * (q * j) + Q * (p * k)) := by
      rw [expand p P (q * j) hP]
      cycle_arithmetic
    _ = (b + (p * k + q * l)) + (P * (q * j) + Q * (p * k)) := congrArg (· + _) bal
    _ = b + (q * l + q * (p * k)) + P * (q * j) := by
      rw [expand q Q (p * k) hQ]
      cycle_arithmetic
    _ = b + q * (l + p * k + P * j) := by cycle_arithmetic
  have residue (n r s : Nat) (hn : 0 < n) (hr : r < n) : (r + n * s) % n = r := by
    rw [Nat.add_comm r (n * s), Nat.mul_comm n s, drop_periods hn r s,
      CoreHelpers.mod_eq_self_of_lt hn hr]
  exact ⟨_, residue p a _ hp ha, (congrArg (· % q) together).trans (residue q b _ hq hb)⟩

private theorem hit_of_agree {p q a b : Nat} (hp : 0 < p) (hq : 0 < q)
    (ha : a < p) (hb : b < q) (h : a % p.gcd q = b % p.gcd q) :
    ∃ t, t % p = a ∧ t % q = b := by
  let d := p.gcd q
  let A := a / d
  let B := b / d
  obtain ⟨i, j, k, l, bez⟩ := balanced_gcd p q
  let X := p * i + q * j
  let Y := p * k + q * l
  have hd : 0 < d := gcd_pos hp
  have collect (u v w r : Nat) (hu : u = v * d + r) :
      u + (v * X + w * Y) = (r + v * (d + X)) + w * Y := by
    rw [hu]
    cycle_arithmetic
  have balance : a + (A * X + B * Y) = b + (B * X + A * Y) := calc
    a + (A * X + B * Y) = (a % d + A * (d + X)) + B * Y :=
      collect a A B _ (CoreHelpers.div_mod_decomp hd a).1
    _ = (b % d + B * (d + X)) + A * Y := by
      rw [show d + X = Y from bez, show a % d = b % d from h, Nat.add_right_comm]
    _ = b + (B * X + A * Y) := (collect b B A _ (CoreHelpers.div_mod_decomp hd b).1).symm
  apply hit_of_balance (i := A * i + B * k) (j := A * j + B * l) (k := B * i + A * k) (l := B * j + A * l) hp hq ha hb
  calc
    a + (p * (A * i + B * k) + q * (A * j + B * l)) = a + (A * X + B * Y) := by
      dsimp only [X, Y]
      cycle_arithmetic
    _ = b + (B * X + A * Y) := balance
    _ = b + (p * (B * i + A * k) + q * (B * j + A * l)) := by
      dsimp only [X, Y]
      cycle_arithmetic

private theorem lcm_eq_of_mul_eq {p q v : Nat} (hg : 0 < p.gcd q)
    (h : p * q = p.gcd q * v) : p.lcm q = v := by
  change (p * q) / p.gcd q = v
  rw [h, Nat.mul_comm (p.gcd q) v]
  exact CoreHelpers.div_mul_add_rem hg (r := 0) hg v

private theorem lcm_factors {p q : Nat} (hp : 0 < p) :
    p ∣ p.lcm q ∧ q ∣ p.lcm q ∧ p.gcd q * p.lcm q = p * q := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := gcd_divides p q
  have left : p * q = p.gcd q * (p * v) :=
    (congrArg (p * ·) hv).trans (mul_turn _ _ _)
  have right : p * q = p.gcd q * (q * u) :=
    (Nat.mul_comm p q).trans ((congrArg (q * ·) hu).trans (mul_turn _ _ _))
  have hg : 0 < p.gcd q := gcd_pos hp
  have hL := lcm_eq_of_mul_eq hg left
  exact ⟨⟨v, hL⟩, ⟨u, lcm_eq_of_mul_eq hg right⟩,
    (congrArg (p.gcd q * ·) hL).trans left.symm⟩

private theorem lcm_pos {p q : Nat} (hp : 0 < p) (hq : 0 < q) : 0 < p.lcm q := by
  apply Nat.pos_of_ne_zero
  intro h
  have hprod := (lcm_factors (q := q) hp).2.2
  rw [h, Nat.mul_zero] at hprod
  exact Nat.ne_of_gt (Nat.mul_pos hp hq) hprod.symm

-- For a common multiple x, multiply the Bézout identity by x. Both linear sums
-- become multiples of p * q, so p * q divides gcd(p,q) * x. Cancel the gcd.
private theorem lcm_dvd_iff {p q x : Nat} (hp : 0 < p) (hq : 0 < q) :
    p.lcm q ∣ x ↔ p ∣ x ∧ q ∣ x := by
  obtain ⟨hleft, hright, hprod⟩ := lcm_factors (q := q) hp
  constructor
  · rintro ⟨w, hw⟩
    have compose {n : Nat} : n ∣ p.lcm q → n ∣ x := fun ⟨k, hk⟩ =>
      ⟨k * w, hw.trans ((congrArg (· * w) hk).trans (mul_assoc_nat _ _ _))⟩
    exact ⟨compose hleft, compose hright⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hpx : p * q ∣ p * x :=
      ⟨v, (congrArg (p * ·) hv).trans (mul_assoc_nat _ _ _).symm⟩
    have hqx : p * q ∣ q * x :=
      ⟨u, (congrArg (q * ·) hu).trans ((mul_turn _ _ _).trans
        (mul_assoc_nat _ _ _).symm)⟩
    have linear (i j : Nat) : p * q ∣ (p * i + q * j) * x := by
      rw [add_mul_split, Naturals.mul_right_comm p i x, Naturals.mul_right_comm q j x]
      obtain ⟨c, hc⟩ := hpx
      obtain ⟨d, hd⟩ := hqx
      refine ⟨c * i + d * j, ?_⟩
      rw [hc, hd, Nat.mul_add, mul_assoc_nat (p * q) c i, mul_assoc_nat (p * q) d j]
    obtain ⟨i, j, k, l, heq⟩ := balanced_gcd p q
    have scaled : (p.gcd q + (p * i + q * j)) * x = (p * k + q * l) * x := congrArg (· * x) heq
    rw [add_mul_split (p.gcd q)] at scaled
    obtain ⟨s, hs⟩ := linear i j
    obtain ⟨t, ht⟩ := linear k l
    have equal : s * (p * q) + p.gcd q * x = t * (p * q) + 0 := calc
      _ = (p * i + q * j) * x + p.gcd q * x :=
        congrArg (· + p.gcd q * x) ((Nat.mul_comm s _).trans hs.symm)
      _ = (p * k + q * l) * x := (Nat.add_comm _ _).trans scaled
      _ = _ := ht.trans (Nat.mul_comm _ t)
    have hpos := Nat.mul_pos hp hq
    have zero := (drop_periods hpos _ s).symm.trans
      ((congrArg (· % (p * q)) equal).trans (drop_periods hpos 0 t))
    obtain ⟨w, hw⟩ := (mod_zero_iff_dvd hpos).mp zero
    exact ⟨w, Nat.eq_of_mul_eq_mul_left (gcd_pos (n := q) hp)
      (hw.trans (((congrArg (· * w) hprod).symm).trans (mul_assoc_nat _ _ _)))⟩

/-- Bounded phases of two positive periods meet exactly when they agree modulo the gcd. -/
theorem phases_meet_iff {p q a b : Nat} (hp : 0 < p) (hq : 0 < q)
    (ha : a < p) (hb : b < q) :
    (∃ t, t % p = a ∧ t % q = b) ↔ a % p.gcd q = b % p.gcd q := by
  constructor
  · rintro ⟨t, h₁, h₂⟩
    rw [← h₁, ← h₂, reduce_mod_of_dvd (gcd_pos hp) hp (gcd_divides p q).1,
      reduce_mod_of_dvd (gcd_pos hp) hq (gcd_divides p q).2]
  · exact hit_of_agree hp hq ha hb

/-- Equality of both readings is equality of the single reading at the joint period. -/
theorem same_phases_iff_same_mod_lcm {p q x y : Nat} (hp : 0 < p) (hq : 0 < q) :
    (x % p = y % p ∧ x % q = y % q) ↔ x % p.lcm q = y % p.lcm q := by
  have ordered (s d : Nat) :
      ((s + d) % p = s % p ∧ (s + d) % q = s % q) ↔ (s + d) % p.lcm q = s % p.lcm q := by
    constructor
    · intro h
      exact (same_after_iff_dvd (lcm_pos hp hq) s d).2 ((lcm_dvd_iff hp hq).2
        ⟨(same_after_iff_dvd hp s d).1 h.1, (same_after_iff_dvd hq s d).1 h.2⟩)
    · intro h
      have hd := (lcm_dvd_iff hp hq).1 ((same_after_iff_dvd (lcm_pos hp hq) s d).1 h)
      exact ⟨(same_after_iff_dvd hp s d).2 hd.1, (same_after_iff_dvd hq s d).2 hd.2⟩
  cases Nat.le_total y x with
  | inl h =>
    have eq := ordered y (x - y)
    rw [Naturals.add_sub_of_le h] at eq
    exact eq
  | inr h =>
    have eq := ordered x (y - x)
    rw [Naturals.add_sub_of_le h] at eq
    exact ⟨fun ⟨h₁, h₂⟩ => (eq.1 ⟨h₁.symm, h₂.symm⟩).symm,
      fun h₀ =>
        let pair := eq.2 h₀.symm
        ⟨pair.1.symm, pair.2.symm⟩⟩

/-- The lcm returns both positive-period clocks to phase zero and is least among positive returns. -/
theorem first_joint_return {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    (0 < p.lcm q ∧ p.lcm q % p = 0 ∧ p.lcm q % q = 0) ∧
    ∀ t, 0 < t → t % p = 0 → t % q = 0 → p.lcm q ≤ t := by
  have both := (lcm_dvd_iff hp hq).1 ⟨1, (Nat.mul_one _).symm⟩
  refine ⟨⟨lcm_pos hp hq, (mod_zero_iff_dvd hp).2 both.1, (mod_zero_iff_dvd hq).2 both.2⟩, ?_⟩
  intro t ht h₁ h₂
  obtain ⟨k, hk⟩ := (lcm_dvd_iff hp hq).2
    ⟨(mod_zero_iff_dvd hp).1 h₁, (mod_zero_iff_dvd hq).1 h₂⟩
  cases k with
  | zero =>
    rw [hk, Nat.mul_zero] at ht
    exact absurd ht (Nat.lt_irrefl 0)
  | succ k =>
    rw [hk, Nat.mul_succ]
    exact Nat.le_add_left _ _

/-- For two positive periods, every window one joint period long contains exactly one
offset for any pair of phases attained together. -/
theorem unique_hit_in_lcm_window (T : Nat) {p q a b : Nat} (hp : 0 < p) (hq : 0 < q)
    (hit : ∃ x, x % p = a ∧ x % q = b) :
    ∃ j, (j < p.lcm q ∧ (T + j) % p = a ∧ (T + j) % q = b) ∧
      ∀ k, (k < p.lcm q ∧ (T + k) % p = a ∧ (T + k) % q = b) → k = j := by
  obtain ⟨x, hxp, hxq⟩ := hit
  let n := p.lcm q
  have hn : 0 < n := lcm_pos hp hq
  let c := n - T % n
  have dT := CoreHelpers.div_mod_decomp hn T
  have complete : T + c = (T / n + 1) * n := calc
    T + c = ((T / n) * n + T % n) + c := congrArg (· + c) dT.1
    _ = (T / n) * n + (T % n + c) := Nat.add_assoc _ _ _
    _ = (T / n) * n + n := congrArg (_ + ·) (Naturals.add_sub_of_le (Nat.le_of_lt dT.2))
    _ = (T / n + 1) * n := (Nat.succ_mul _ _).symm
  have undo (u v : Nat) (huv : u + v = (T / n + 1) * n) (z : Nat) :
      (u + (v + z)) % n = z % n := by
    rw [← Nat.add_assoc, huv, drop_periods hn]
  -- Adding c cancels the window origin modulo n. Reducing c + x gives the offset.
  let j := (c + x) % n
  have hj : j < n := (CoreHelpers.div_mod_decomp hn (c + x)).2
  have shifted : (T + j) % n = x % n :=
    (reduce_shifted_offset hn T (c + x)).symm.trans (undo T c complete x)
  have phases := (same_phases_iff_same_mod_lcm hp hq).2 shifted
  refine ⟨j, ⟨hj, phases.1.trans hxp, phases.2.trans hxq⟩, ?_⟩
  intro k hk
  have eq := (same_phases_iff_same_mod_lcm hp hq).1
    ⟨hk.2.1.trans hxp.symm, hk.2.2.trans hxq.symm⟩
  have back : (c + (T + k)) % n = (c + x) % n :=
    (reduce_shifted_offset hn c (T + k)).trans
      ((congrArg (fun r => (c + r) % n) eq).trans (reduce_shifted_offset hn c x).symm)
  exact (CoreHelpers.mod_eq_self_of_lt hn hk.1).symm.trans
    ((undo c T ((Nat.add_comm c T).trans complete) k).symm.trans back)

/-- Day 18,980 is the first positive return to both starting labels. Quiriguá
Stela C, A3–A8 and B14–B15, records one paired date. NMAI, *The Maya Calendar
System*, pp. 8–10, gives the two periods and the joint return (WT reading 15). -/
theorem first_return_260_365 :
    (18980 % 260 = 0 ∧ 18980 % 365 = 0) ∧
      ∀ t : Nat, 0 < t → t % 260 = 0 → t % 365 = 0 → 18980 ≤ t := by
  have h := first_joint_return (p := 260) (q := 365) (by decide) (by decide)
  exact ⟨h.1.2, h.2⟩

/-- WT reading §E.1 observes that from a common origin, phase zero modulo 260
and phase one modulo 365 never meet. NMAI, *The Maya Calendar System*,
pp. 8–10, supplies the two periods. -/
theorem zero_one_never_meet_260_365 :
    ¬ ∃ t : Nat, t % 260 = 0 ∧ t % 365 = 1 := by
  intro hit
  have compatible := (phases_meet_iff (p := 260) (q := 365) (a := 0) (b := 1)
    (by decide) (by decide) (by decide) (by decide)).1 hit
  exact (by decide : (0 : Nat) % 5 ≠ 1 % 5) compatible

/-- The periods 10 and 12 first return together to phase zero at step 60
(WT lane L5, arithmetic case). -/
theorem first_return_10_12 :
    (60 % 10 = 0 ∧ 60 % 12 = 0) ∧
      ∀ t : Nat, 0 < t → t % 10 = 0 → t % 12 = 0 → 60 ≤ t := by
  have h := first_joint_return (p := 10) (q := 12) (by decide) (by decide)
  exact ⟨h.1.2, h.2⟩

/-- For periods 10 and 12 counted from zero, a pair of in-range phase indices
occurs exactly when the indices have equal parity (WT lane L5). -/
theorem phases_meet_10_12_iff_parity {a b : Nat} (ha : a < 10) (hb : b < 12) :
    (∃ t : Nat, t % 10 = a ∧ t % 12 = b) ↔ a % 2 = b % 2 :=
  phases_meet_iff (p := 10) (q := 12) (by decide) (by decide) ha hb

/-- Exactly 60 of the 120 index pairs have equal parity. The preceding theorem
identifies these pairs with the ones attained by the two readings (WT lane L5). -/
theorem sixty_of_120_pairs_agree_in_parity :
    let pairs := (List.range 10).flatMap fun a => (List.range 12).map fun b => (a, b)
    pairs.length = 120 ∧ (pairs.filter fun z => z.1 % 2 == z.2 % 2).length = 60 := by
  decide

/-- The general window theorem gives the statement of
`Becoming.Kernel.FiniteCounting.coprime_phase_hits_overlap_from`
(`Kernel/FiniteCounting.lean:233`, reading §E.1) at periods two and three. -/
theorem two_three_hit_from (T : Nat) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ∃ j, j < 6 ∧ (T + j) % 2 = r₂ ∧ (T + j) % 3 = r₃ := by
  have zero (r : Nat) : r % 1 = 0 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (CoreHelpers.div_mod_decomp (y := 1) (by decide) r).2)
      (Nat.zero_le _)
  have hit := (phases_meet_iff (p := 2) (q := 3) (by decide) (by decide) h₂ h₃).2
    ((zero r₂).trans (zero r₃).symm)
  obtain ⟨j, hj, _⟩ := unique_hit_in_lcm_window T (by decide : 0 < 2) (by decide : 0 < 3) hit
  exact ⟨j, hj⟩

private def skip_first_tick : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- WT reading §E.1 names a skipped day as outside the uninterrupted-clock
model. Here skipping tick one repeats the starting pair at observed step five
and misses the starting phase modulo two at observed step six. -/
theorem skipping_one_tick_breaks_six_step_return :
    (5 < 6 ∧ skip_first_tick 5 % 2 = skip_first_tick 0 % 2 ∧
      skip_first_tick 5 % 3 = skip_first_tick 0 % 3) ∧
      skip_first_tick 6 % 2 ≠ skip_first_tick 0 % 2 := by
  decide

/-- The same skipped tick also breaks the window law. The pair (1,1) occurs
at observed step six and is absent from the six-step window starting at zero. -/
theorem skipping_one_tick_misses_first_window :
    (skip_first_tick 6 % 2 = 1 ∧ skip_first_tick 6 % 3 = 1) ∧
      ∀ j : Nat, j < 6 → ¬ (skip_first_tick j % 2 = 1 ∧ skip_first_tick j % 3 = 1) := by
  decide

end Becoming.TwoCycles
