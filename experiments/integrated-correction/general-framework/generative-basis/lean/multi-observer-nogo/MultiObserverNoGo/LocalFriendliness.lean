import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Local Friendliness (Bong–Brukner 2020) in Extended Wigner's Friend Scenarios

Part of `MultiObserverNoGo` (Row `CFP4`, 4 December 2026). Formalizes the theory-independent
Local Friendliness (LF) assumptions — **Absoluteness of Observed Events (AOE)** and
**Local Agency (LA)** — without assuming hidden variables, determinism, or outcome independence:

1. **1-Friend EWFS (`OneFriendModel`):** Alice's wing encloses friend Charlie (`c : Bool`).
   Setting `x = 0` opens the box and reads Charlie (`a = c`); setting `x = 1` applies a
   superobserver measurement (`a`). Bob chooses `y : Fin 2` (`b`). We prove:
   - `oneFriend_implies_noSignaling`: `AOE + LocalAgency` strictly implies observable
     No-Signaling across both wings (while constraining joint hidden-friend marginals `(b, c)`
     and `(a, c)`, making `LocalAgency` strictly stronger than observable No-Signaling).
   - `oneFriend_lf_chsh_le_two`: `|CHSH| ≤ 2` via elementary quadratic spin identities
     (`(1 ± ab)(1 - bc) ≥ 0`) and exact cancellation of the unobservable `E[A₁ C]` term.
2. **2-Friend EWFS (`TwoFriendModel`):** Symmetric two-wing EWFS with friends Charlie (`c`)
   and Debbie (`d`), proving `twoFriend_lf_chsh_le_two` (`|CHSH| ≤ 2`) directly on the
   single joint distribution `prob 1 1` without invoking Bell's Local Causality.
3. **Strict Weakness vs. Bell (`ThreeSettingOneFriendModel` & `lf_strictly_weaker_than_bell`):**
   Constructs an explicit 3-setting 1-Friend LF witness (`prBoxThreeSettingLF`) that satisfies
   every `AOE + LocalAgency` axiom yet attains `CHSH = 4 > 2` on settings `{1, 2} × {1, 2}`.

All declarations are named and non-private, avoid `lemma`/`class`/`instance`/`opaque`/`partial`/
`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, and depend only on Lean's standard axioms.
-/

namespace MultiObserverNoGo

open scoped BigOperators

/-! ## Section 1: Binary Outcome Signs and Elementary Spin Inequalities -/

/-- Map Boolean measurement outcome `true ↦ +1`, `false ↦ -1`. -/
def outcomeSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem outcomeSign_sq (b : Bool) : outcomeSign b * outcomeSign b = 1 := by
  cases b <;> norm_num [outcomeSign]

theorem outcomeSign_abs (b : Bool) : |outcomeSign b| = 1 := by
  cases b <;> norm_num [outcomeSign]

theorem spin_tri_ineq_pos (a b c : Bool) :
    outcomeSign a * outcomeSign b + outcomeSign b * outcomeSign c -
      outcomeSign a * outcomeSign c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> norm_num [outcomeSign]

theorem spin_tri_ineq_neg (a b c : Bool) :
    -(outcomeSign a * outcomeSign b) + outcomeSign b * outcomeSign c +
      outcomeSign a * outcomeSign c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> norm_num [outcomeSign]

theorem spin_tri_ineq_pos_rev (a b c : Bool) :
    -(outcomeSign a * outcomeSign b) - outcomeSign b * outcomeSign c -
      outcomeSign a * outcomeSign c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> norm_num [outcomeSign]

theorem spin_tri_ineq_neg_rev (a b c : Bool) :
    outcomeSign a * outcomeSign b - outcomeSign b * outcomeSign c +
      outcomeSign a * outcomeSign c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> norm_num [outcomeSign]

theorem spin_quad_chsh_abs_le_two (a b c d : Bool) :
    |outcomeSign c * outcomeSign d + outcomeSign c * outcomeSign b +
      outcomeSign a * outcomeSign d - outcomeSign a * outcomeSign b| ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [outcomeSign]

/-! ## Section 2: One-Friend Extended Wigner's Friend Scenario (`OneFriendModel`) -/

/-- Theory-independent 1-Friend Extended Wigner's Friend probability model (`AOE + LocalAgency`).
Setting `x = 0` opens the friend's lab (`a = c`); setting `x = 1` performs an incompatible
superobserver test. Note that `LocalAgency` constrains joint distributions including the friend's
past outcome `c`, making it strictly stronger than plain observable No-Signaling. -/
structure OneFriendModel where
  prob : Fin 2 → Fin 2 → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y a b c, 0 ≤ prob x y a b c
  sum_one : ∀ x y, (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, prob x y a b c) = 1
  aoe_read_friend : ∀ y a b c, a ≠ c → prob 0 y a b c = 0
  local_agency_alice : ∀ y b c,
    (∑ a : Bool, prob 1 y a b c) = ∑ a : Bool, prob 0 y a b c
  local_agency_bob : ∀ a c,
    (∑ b : Bool, prob 1 0 a b c) = ∑ b : Bool, prob 1 1 a b c

/-- Observable Alice marginal `P(a | x, y)`. -/
def OneFriendModel.aliceMarginal (m : OneFriendModel) (x y : Fin 2) (a : Bool) : ℝ :=
  ∑ b : Bool, ∑ c : Bool, m.prob x y a b c

/-- Observable Bob marginal `P(b | x, y)`. -/
def OneFriendModel.bobMarginal (m : OneFriendModel) (x y : Fin 2) (b : Bool) : ℝ :=
  ∑ a : Bool, ∑ c : Bool, m.prob x y a b c

/-- Observable two-party correlator `⟨A_x B_y⟩`. -/
def OneFriendModel.corr (m : OneFriendModel) (x y : Fin 2) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob x y a b c * (outcomeSign a * outcomeSign b)

/-- Standard 2-setting CHSH functional on observable outcomes `(a, b)`. -/
def OneFriendModel.chsh (m : OneFriendModel) : ℝ :=
  m.corr 0 0 + m.corr 0 1 + m.corr 1 0 - m.corr 1 1

/-- `OneFriendModel` (`AOE + LocalAgency`) implies observable No-Signaling on both wings. -/
theorem oneFriend_implies_noSignaling (m : OneFriendModel) :
    (∀ x y b, m.bobMarginal x y b = m.bobMarginal 0 y b) ∧
    (∀ x y a, m.aliceMarginal x y a = m.aliceMarginal x 0 a) := by
  constructor
  · intro x y b
    fin_cases x
    · rfl
    · unfold OneFriendModel.bobMarginal
      rw [Finset.sum_comm]
      have hswap : (∑ a : Bool, ∑ c : Bool, m.prob 0 y a b c) =
          ∑ c : Bool, ∑ a : Bool, m.prob 0 y a b c := Finset.sum_comm
      rw [hswap]
      exact Finset.sum_congr rfl fun c _ => m.local_agency_alice y b c
  · intro x y a
    have hfin (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp
    have h0 (yy : Fin 2) :
        (∑ b : Bool, ∑ c : Bool, m.prob 0 yy a b c) =
          ∑ b : Bool, ∑ a' : Bool, m.prob 1 yy a' b a := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsingle : (∑ c : Bool, m.prob 0 yy a b c) = m.prob 0 yy a b a := by
        rw [Finset.sum_eq_single a]
        · intro c _ hc; exact m.aoe_read_friend yy a b c (Ne.symm hc)
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hsingle2 : (∑ a' : Bool, m.prob 0 yy a' b a) = m.prob 0 yy a b a := by
        rw [Finset.sum_eq_single a]
        · intro a' _ ha'; exact m.aoe_read_friend yy a' b a ha'
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hsingle, ← hsingle2, m.local_agency_alice yy b a]
    rcases hfin x with rfl | rfl <;> rcases hfin y with rfl | rfl
    · rfl
    · unfold OneFriendModel.aliceMarginal
      rw [h0 1, h0 0, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ => (m.local_agency_bob a' a).symm
    · rfl
    · unfold OneFriendModel.aliceMarginal
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => (m.local_agency_bob a c).symm

theorem oneFriend_corr_zero_eq_friend (m : OneFriendModel) (y : Fin 2) :
    m.corr 0 y =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 y a b c * (outcomeSign c * outcomeSign b) := by
  unfold OneFriendModel.corr
  have hreplace :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 0 y a b c * (outcomeSign a * outcomeSign b)) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 0 y a b c * (outcomeSign c * outcomeSign b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    by_cases hac : a = c
    · subst hac; rfl
    · simp [m.aoe_read_friend y a b c hac]
  rw [hreplace]
  have hfactor (x : Fin 2) :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob x y a b c * (outcomeSign c * outcomeSign b)) =
      ∑ b : Bool, ∑ c : Bool, (∑ a : Bool, m.prob x y a b c) * (outcomeSign c * outcomeSign b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
  rw [hfactor 0, hfactor 1]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [m.local_agency_alice y b c]

theorem oneFriend_unobserved_ac_eq (m : OneFriendModel) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign a * outcomeSign c)) =
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign a * outcomeSign c)) := by
  have hfactor (y : Fin 2) :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 y a b c * (outcomeSign a * outcomeSign c)) =
      ∑ a : Bool, ∑ c : Bool, (∑ b : Bool, m.prob 1 y a b c) * (outcomeSign a * outcomeSign c) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
  rw [hfactor 0, hfactor 1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [m.local_agency_bob a c]

/-- **1-Friend Local Friendliness CHSH Inequality (`oneFriend_lf_chsh_le_two`):**
Every 1-Friend EWFS model satisfying `AOE` and `LocalAgency` obeys `|CHSH| ≤ 2`, without
assuming hidden variables, determinism, or outcome independence. -/
theorem oneFriend_lf_chsh_le_two (m : OneFriendModel) : |m.chsh| ≤ 2 := by
  let ac0 := ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign a * outcomeSign c)
  let ac1 := ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign a * outcomeSign c)
  have hac : ac0 = ac1 := oneFriend_unobserved_ac_eq m
  have hc0 : m.corr 0 0 =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign c * outcomeSign b) :=
    oneFriend_corr_zero_eq_friend m 0
  have hc1 : m.corr 0 1 =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign c * outcomeSign b) :=
    oneFriend_corr_zero_eq_friend m 1
  have h10_pos : m.corr 1 0 + m.corr 0 0 - ac0 ≤ 1 := by
    rw [hc0]
    dsimp only [OneFriendModel.corr, ac0]
    have hexp :
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign a * outcomeSign b)) +
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign c * outcomeSign b)) -
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign a * outcomeSign c)) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c *
          (outcomeSign a * outcomeSign b + outcomeSign b * outcomeSign c - outcomeSign a * outcomeSign c) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [hexp, ← m.sum_one 1 0]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    exact mul_le_of_le_one_right (m.nonneg 1 0 a b c) (spin_tri_ineq_pos a b c)
  have h11_neg : -m.corr 1 1 + m.corr 0 1 + ac1 ≤ 1 := by
    rw [hc1]
    dsimp only [OneFriendModel.corr, ac1]
    have hexp :
        -(∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign a * outcomeSign b)) +
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign c * outcomeSign b)) +
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign a * outcomeSign c)) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c *
          (-(outcomeSign a * outcomeSign b) + outcomeSign b * outcomeSign c + outcomeSign a * outcomeSign c) := by
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [hexp, ← m.sum_one 1 1]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    exact mul_le_of_le_one_right (m.nonneg 1 1 a b c) (spin_tri_ineq_neg a b c)
  have h10_neg : -m.corr 1 0 - m.corr 0 0 - ac0 ≤ 1 := by
    rw [hc0]
    dsimp only [OneFriendModel.corr, ac0]
    have hexp :
        -(∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign a * outcomeSign b)) -
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign c * outcomeSign b)) -
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c * (outcomeSign a * outcomeSign c)) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 0 a b c *
          (-(outcomeSign a * outcomeSign b) - outcomeSign b * outcomeSign c - outcomeSign a * outcomeSign c) := by
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [hexp, ← m.sum_one 1 0]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    exact mul_le_of_le_one_right (m.nonneg 1 0 a b c) (spin_tri_ineq_pos_rev a b c)
  have h11_pos : m.corr 1 1 - m.corr 0 1 + ac1 ≤ 1 := by
    rw [hc1]
    dsimp only [OneFriendModel.corr, ac1]
    have hexp :
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign a * outcomeSign b)) -
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign c * outcomeSign b)) +
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c * (outcomeSign a * outcomeSign c)) =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob 1 1 a b c *
          (outcomeSign a * outcomeSign b - outcomeSign b * outcomeSign c + outcomeSign a * outcomeSign c) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [hexp, ← m.sum_one 1 1]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    exact mul_le_of_le_one_right (m.nonneg 1 1 a b c) (spin_tri_ineq_neg_rev a b c)
  unfold OneFriendModel.chsh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Section 3: Two-Friend Extended Wigner's Friend Scenario (`TwoFriendModel`) -/

/-- Theory-independent 2-Friend Extended Wigner's Friend model (`AOE + LocalAgency`).
Alice encloses Charlie (`c`), Bob encloses Debbie (`d`); setting `0` on either wing reads the
respective friend (`a = c`, `b = d`). -/
structure TwoFriendModel where
  prob : Fin 2 → Fin 2 → Bool → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y a b c d, 0 ≤ prob x y a b c d
  sum_one : ∀ x y, (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, prob x y a b c d) = 1
  aoe_alice : ∀ y a b c d, a ≠ c → prob 0 y a b c d = 0
  aoe_bob : ∀ x a b c d, b ≠ d → prob x 0 a b c d = 0
  local_agency_alice : ∀ x₁ x₂ y b c d,
    (∑ a : Bool, prob x₁ y a b c d) = ∑ a : Bool, prob x₂ y a b c d
  local_agency_bob : ∀ x y₁ y₂ a c d,
    (∑ b : Bool, prob x y₁ a b c d) = ∑ b : Bool, prob x y₂ a b c d

def TwoFriendModel.corr (m : TwoFriendModel) (x y : Fin 2) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
    m.prob x y a b c d * (outcomeSign a * outcomeSign b)

def TwoFriendModel.chsh (m : TwoFriendModel) : ℝ :=
  m.corr 0 0 + m.corr 0 1 + m.corr 1 0 - m.corr 1 1

theorem twoFriend_corr00_on_11 (m : TwoFriendModel) :
    m.corr 0 0 = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      m.prob 1 1 a b c d * (outcomeSign c * outcomeSign d) := by
  unfold TwoFriendModel.corr
  have haoe :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 0 0 a b c d * (outcomeSign a * outcomeSign b)) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 0 0 a b c d * (outcomeSign c * outcomeSign d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hac : a = c
    · by_cases hbd : b = d
      · subst hac; subst hbd; rfl
      · simp [m.aoe_bob 0 a b c d hbd]
    · simp [m.aoe_alice 0 a b c d hac]
  rw [haoe]
  have hreorder (x y : Fin 2) :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob x y a b c d * (outcomeSign c * outcomeSign d)) =
      ∑ c : Bool, ∑ d : Bool,
        (∑ a : Bool, ∑ b : Bool, m.prob x y a b c d) * (outcomeSign c * outcomeSign d) := by
    calc
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
          m.prob x y a b c d * (outcomeSign c * outcomeSign d))
          = ∑ a : Bool, ∑ c : Bool, ∑ b : Bool, ∑ d : Bool,
              m.prob x y a b c d * (outcomeSign c * outcomeSign d) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Bool, ∑ a : Bool, ∑ b : Bool, ∑ d : Bool,
            m.prob x y a b c d * (outcomeSign c * outcomeSign d) := Finset.sum_comm
      _ = ∑ c : Bool, ∑ a : Bool, ∑ d : Bool, ∑ b : Bool,
            m.prob x y a b c d * (outcomeSign c * outcomeSign d) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Bool, ∑ d : Bool, ∑ a : Bool, ∑ b : Bool,
            m.prob x y a b c d * (outcomeSign c * outcomeSign d) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Bool, ∑ d : Bool,
            (∑ a : Bool, ∑ b : Bool, m.prob x y a b c d) * (outcomeSign c * outcomeSign d) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp_rw [Finset.sum_mul]
  rw [hreorder 0 0, hreorder 1 1]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hbridge :
      (∑ a : Bool, ∑ b : Bool, m.prob 0 0 a b c d) =
        ∑ a : Bool, ∑ b : Bool, m.prob 1 1 a b c d := by
    calc
      (∑ a : Bool, ∑ b : Bool, m.prob 0 0 a b c d)
          = ∑ a : Bool, ∑ b : Bool, m.prob 0 1 a b c d :=
        Finset.sum_congr rfl fun a _ => m.local_agency_bob 0 0 1 a c d
      _ = ∑ b : Bool, ∑ a : Bool, m.prob 0 1 a b c d := Finset.sum_comm
      _ = ∑ b : Bool, ∑ a : Bool, m.prob 1 1 a b c d :=
        Finset.sum_congr rfl fun b _ => m.local_agency_alice 0 1 1 b c d
      _ = ∑ a : Bool, ∑ b : Bool, m.prob 1 1 a b c d := Finset.sum_comm
  rw [hbridge]

theorem twoFriend_corr01_on_11 (m : TwoFriendModel) :
    m.corr 0 1 = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      m.prob 1 1 a b c d * (outcomeSign c * outcomeSign b) := by
  unfold TwoFriendModel.corr
  have haoe :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 0 1 a b c d * (outcomeSign a * outcomeSign b)) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 0 1 a b c d * (outcomeSign c * outcomeSign b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hac : a = c
    · subst hac; rfl
    · simp [m.aoe_alice 1 a b c d hac]
  rw [haoe]
  have hreorder (x : Fin 2) :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob x 1 a b c d * (outcomeSign c * outcomeSign b)) =
      ∑ b : Bool, ∑ c : Bool,
        (∑ d : Bool, ∑ a : Bool, m.prob x 1 a b c d) * (outcomeSign c * outcomeSign b) := by
    calc
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
          m.prob x 1 a b c d * (outcomeSign c * outcomeSign b))
          = ∑ b : Bool, ∑ a : Bool, ∑ c : Bool, ∑ d : Bool,
              m.prob x 1 a b c d * (outcomeSign c * outcomeSign b) := Finset.sum_comm
      _ = ∑ b : Bool, ∑ c : Bool, ∑ a : Bool, ∑ d : Bool,
            m.prob x 1 a b c d * (outcomeSign c * outcomeSign b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ a : Bool,
            m.prob x 1 a b c d * (outcomeSign c * outcomeSign b) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b : Bool, ∑ c : Bool,
            (∑ d : Bool, ∑ a : Bool, m.prob x 1 a b c d) * (outcomeSign c * outcomeSign b) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        simp_rw [Finset.sum_mul]
  rw [hreorder 0, hreorder 1]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  have hbridge :
      (∑ d : Bool, ∑ a : Bool, m.prob 0 1 a b c d) =
        ∑ d : Bool, ∑ a : Bool, m.prob 1 1 a b c d :=
    Finset.sum_congr rfl fun d _ => m.local_agency_alice 0 1 1 b c d
  rw [hbridge]

theorem twoFriend_corr10_on_11 (m : TwoFriendModel) :
    m.corr 1 0 = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
      m.prob 1 1 a b c d * (outcomeSign a * outcomeSign d) := by
  unfold TwoFriendModel.corr
  have haoe :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 1 0 a b c d * (outcomeSign a * outcomeSign b)) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 1 0 a b c d * (outcomeSign a * outcomeSign d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hbd : b = d
    · subst hbd; rfl
    · simp [m.aoe_bob 1 a b c d hbd]
  rw [haoe]
  have hreorder (y : Fin 2) :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 1 y a b c d * (outcomeSign a * outcomeSign d)) =
      ∑ a : Bool, ∑ d : Bool,
        (∑ c : Bool, ∑ b : Bool, m.prob 1 y a b c d) * (outcomeSign a * outcomeSign d) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      (∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 y a b c d * (outcomeSign a * outcomeSign d))
          = ∑ c : Bool, ∑ b : Bool, ∑ d : Bool, m.prob 1 y a b c d * (outcomeSign a * outcomeSign d) :=
        Finset.sum_comm
      _ = ∑ c : Bool, ∑ d : Bool, ∑ b : Bool, m.prob 1 y a b c d * (outcomeSign a * outcomeSign d) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d : Bool, ∑ c : Bool, ∑ b : Bool, m.prob 1 y a b c d * (outcomeSign a * outcomeSign d) :=
        Finset.sum_comm
      _ = ∑ d : Bool, (∑ c : Bool, ∑ b : Bool, m.prob 1 y a b c d) * (outcomeSign a * outcomeSign d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        simp_rw [Finset.sum_mul]
  rw [hreorder 0, hreorder 1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  have hbridge :
      (∑ c : Bool, ∑ b : Bool, m.prob 1 0 a b c d) =
        ∑ c : Bool, ∑ b : Bool, m.prob 1 1 a b c d :=
    Finset.sum_congr rfl fun c _ => m.local_agency_bob 1 0 1 a c d
  rw [hbridge]

/-- **2-Friend Local Friendliness CHSH Inequality (`twoFriend_lf_chsh_le_two`):**
Every 2-Friend EWFS model satisfying `AOE` and `LocalAgency` obeys `|CHSH| ≤ 2`. -/
theorem twoFriend_lf_chsh_le_two (m : TwoFriendModel) : |m.chsh| ≤ 2 := by
  unfold TwoFriendModel.chsh
  rw [twoFriend_corr00_on_11, twoFriend_corr01_on_11, twoFriend_corr10_on_11]
  dsimp only [TwoFriendModel.corr]
  have hexp :
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 1 1 a b c d * (outcomeSign c * outcomeSign d)) +
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 1 1 a b c d * (outcomeSign c * outcomeSign b)) +
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 1 1 a b c d * (outcomeSign a * outcomeSign d)) -
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
        m.prob 1 1 a b c d * (outcomeSign a * outcomeSign b)) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d *
        (outcomeSign c * outcomeSign d + outcomeSign c * outcomeSign b +
          outcomeSign a * outcomeSign d - outcomeSign a * outcomeSign b) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hexp]
  have hpt (a b c d : Bool) := abs_le.mp (spin_quad_chsh_abs_le_two a b c d)
  have hle : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d *
      (outcomeSign c * outcomeSign d + outcomeSign c * outcomeSign b +
        outcomeSign a * outcomeSign d - outcomeSign a * outcomeSign b)) ≤ 2 := by
    calc
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d *
          (outcomeSign c * outcomeSign d + outcomeSign c * outcomeSign b +
            outcomeSign a * outcomeSign d - outcomeSign a * outcomeSign b))
          ≤ ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d * 2 := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
        exact mul_le_mul_of_nonneg_left (hpt a b c d).2 (m.nonneg 1 1 a b c d)
      _ = (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d) * 2 := by
        simp_rw [← Finset.sum_mul]
      _ = 2 := by rw [m.sum_one 1 1, one_mul]
  have hge : (-2 : ℝ) ≤ ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d *
      (outcomeSign c * outcomeSign d + outcomeSign c * outcomeSign b +
        outcomeSign a * outcomeSign d - outcomeSign a * outcomeSign b) := by
    calc
      (-2 : ℝ) = (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d) * (-2) := by
        rw [m.sum_one 1 1, one_mul]
      _ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d * (-2) := by
        simp_rw [← Finset.sum_mul]
      _ ≤ ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, m.prob 1 1 a b c d *
          (outcomeSign c * outcomeSign d + outcomeSign c * outcomeSign b +
            outcomeSign a * outcomeSign d - outcomeSign a * outcomeSign b) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
        exact mul_le_mul_of_nonneg_left (hpt a b c d).1 (m.nonneg 1 1 a b c d)
  exact abs_le.mpr ⟨hge, hle⟩

/-! ## Section 4: Local Friendliness Is Strictly Weaker Than Bell's Local Causality -/

/-- Three-setting 1-Friend EWFS model (`x, y : Fin 3`): setting `x = 0` reads friend Charlie,
while `x, y ∈ {1, 2}` correspond to two superobserver/remote measurement choices. -/
structure ThreeSettingOneFriendModel where
  prob : Fin 3 → Fin 3 → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y a b c, 0 ≤ prob x y a b c
  sum_one : ∀ x y, (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, prob x y a b c) = 1
  aoe_read_friend : ∀ y a b c, a ≠ c → prob 0 y a b c = 0
  local_agency_alice : ∀ x y b c,
    (∑ a : Bool, prob x y a b c) = ∑ a : Bool, prob 0 y a b c
  local_agency_bob : ∀ x y₁ y₂ a c,
    (∑ b : Bool, prob x y₁ a b c) = ∑ b : Bool, prob x y₂ a b c

def ThreeSettingOneFriendModel.corr (m : ThreeSettingOneFriendModel) (x y : Fin 3) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, m.prob x y a b c * (outcomeSign a * outcomeSign b)

/-- Popescu–Rohrlich correlation table on settings `(1, 2) × (1, 2)`, extended to `Fin 3 × Fin 3`
with Charlie's coin `c` independent and uniform on `x ∈ {1, 2}`. -/
noncomputable def prBoxThreeSettingProb (x y : Fin 3) (a b c : Bool) : ℝ :=
  if x = 0 then (if a = c then 1 / 4 else 0)
  else if y = 0 then 1 / 8
  else if x = 2 ∧ y = 2 then (if a ≠ b then 1 / 4 else 0)
  else (if a = b then 1 / 4 else 0)

/-- Explicit `ThreeSettingOneFriendModel` witness embedding the PR box on `{1, 2} × {1, 2}`. -/
noncomputable def prBoxThreeSettingLF : ThreeSettingOneFriendModel where
  prob := prBoxThreeSettingProb
  nonneg x y a b c := by
    unfold prBoxThreeSettingProb
    split_ifs <;> norm_num
  sum_one x y := by
    fin_cases x <;> fin_cases y <;>
      simp [prBoxThreeSettingProb] <;> norm_num
  aoe_read_friend y a b c hac := by
    simp [prBoxThreeSettingProb, hac]
  local_agency_alice x y b c := by
    fin_cases x <;> fin_cases y <;> cases b <;> cases c <;>
      simp [prBoxThreeSettingProb] <;> norm_num
  local_agency_bob x y₁ y₂ a c := by
    fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> cases a <;> cases c <;>
      simp [prBoxThreeSettingProb] <;> norm_num

/-- **Strict Weakness Theorem (`lf_strictly_weaker_than_bell`):**
`prBoxThreeSettingLF` satisfies all 3-setting Local Friendliness axioms (`AOE + LocalAgency`)
while violating Bell's inequality maximally (`CHSH = 4 > 2`) on settings `(1, 2) × (1, 2)`.
Hence `Local Friendliness` is strictly weaker than Bell's `Local Causality` (which rules out
every `CHSH > 2` on `{1, 2} × {1, 2}`). -/
theorem lf_strictly_weaker_than_bell :
    prBoxThreeSettingLF.corr 1 1 + prBoxThreeSettingLF.corr 1 2 +
      prBoxThreeSettingLF.corr 2 1 - prBoxThreeSettingLF.corr 2 2 = 4 ∧
    (2 : ℝ) < prBoxThreeSettingLF.corr 1 1 + prBoxThreeSettingLF.corr 1 2 +
      prBoxThreeSettingLF.corr 2 1 - prBoxThreeSettingLF.corr 2 2 := by
  have hc11 : prBoxThreeSettingLF.corr 1 1 = 1 := by
    simp [ThreeSettingOneFriendModel.corr, prBoxThreeSettingLF, prBoxThreeSettingProb,
      outcomeSign]
    norm_num
  have hc12 : prBoxThreeSettingLF.corr 1 2 = 1 := by
    simp [ThreeSettingOneFriendModel.corr, prBoxThreeSettingLF, prBoxThreeSettingProb,
      outcomeSign]
    norm_num
  have hc21 : prBoxThreeSettingLF.corr 2 1 = 1 := by
    simp [ThreeSettingOneFriendModel.corr, prBoxThreeSettingLF, prBoxThreeSettingProb,
      outcomeSign]
    norm_num
  have hc22 : prBoxThreeSettingLF.corr 2 2 = -1 := by
    simp [ThreeSettingOneFriendModel.corr, prBoxThreeSettingLF, prBoxThreeSettingProb,
      outcomeSign]
    norm_num
  rw [hc11, hc12, hc21, hc22]
  norm_num

/-- Explicit factorized Bell-local 3-setting hidden-variable model (`ParameterIndependence` +
`OutcomeIndependence` + `MeasurementIndependence` on `λ : Fin n`). -/
structure BellLocalThreeSettingModel (n : ℕ) where
  weight : Fin n → ℝ
  weight_nonneg : ∀ l, 0 ≤ weight l
  weight_sum_one : (∑ l : Fin n, weight l) = 1
  friendVal : Fin n → Bool
  aliceResp : Fin 3 → Bool → Fin n → ℝ
  alice_nonneg : ∀ x a l, 0 ≤ aliceResp x a l
  alice_sum_one : ∀ x l, (∑ a : Bool, aliceResp x a l) = 1
  alice_reads_friend : ∀ a l, a ≠ friendVal l → aliceResp 0 a l = 0
  bobResp : Fin 3 → Bool → Fin n → ℝ
  bob_nonneg : ∀ y b l, 0 ≤ bobResp y b l
  bob_sum_one : ∀ y l, (∑ b : Bool, bobResp y b l) = 1

/-- Every Bell-local 3-setting model induces a `ThreeSettingOneFriendModel`
(`Bell Local Causality ⇒ Local Friendliness`). -/
noncomputable def BellLocalThreeSettingModel.toThreeSettingLF {n : ℕ}
    (bell : BellLocalThreeSettingModel n) : ThreeSettingOneFriendModel where
  prob x y a b c :=
    ∑ l : Fin n, bell.weight l * bell.aliceResp x a l * bell.bobResp y b l *
      (if c = bell.friendVal l then 1 else 0)
  nonneg x y a b c := by
    refine Finset.sum_nonneg fun l _ => ?_
    refine mul_nonneg (mul_nonneg (mul_nonneg (bell.weight_nonneg l) (bell.alice_nonneg x a l))
      (bell.bob_nonneg y b l)) ?_
    split_ifs <;> norm_num
  sum_one x y := by
    have hinner (l : Fin n) :
        (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          bell.weight l * bell.aliceResp x a l * bell.bobResp y b l *
            (if c = bell.friendVal l then (1 : ℝ) else 0)) = bell.weight l := by
      calc
        _ = ∑ a : Bool, ∑ b : Bool,
              (bell.weight l * bell.aliceResp x a l * bell.bobResp y b l) *
                ∑ c : Bool, (if c = bell.friendVal l then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum]
        _ = ∑ a : Bool, ∑ b : Bool, bell.weight l * bell.aliceResp x a l * bell.bobResp y b l := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single (bell.friendVal l)]
          · simp
          · intro c _ hc; simp [hc]
          · intro hl; exact absurd (Finset.mem_univ (bell.friendVal l)) hl
        _ = ∑ a : Bool, (bell.weight l * bell.aliceResp x a l) * ∑ b : Bool, bell.bobResp y b l := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
        _ = (bell.weight l) * ∑ a : Bool, bell.aliceResp x a l := by
          simp_rw [bell.bob_sum_one y l, mul_one, ← Finset.mul_sum]
        _ = bell.weight l := by rw [bell.alice_sum_one x l, mul_one]
    calc
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ l : Fin n,
          bell.weight l * bell.aliceResp x a l * bell.bobResp y b l *
            (if c = bell.friendVal l then (1 : ℝ) else 0)
          = ∑ a : Bool, ∑ b : Bool, ∑ l : Fin n, ∑ c : Bool,
              bell.weight l * bell.aliceResp x a l * bell.bobResp y b l *
                (if c = bell.friendVal l then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a : Bool, ∑ l : Fin n, ∑ b : Bool, ∑ c : Bool,
            bell.weight l * bell.aliceResp x a l * bell.bobResp y b l *
              (if c = bell.friendVal l then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
            bell.weight l * bell.aliceResp x a l * bell.bobResp y b l *
              (if c = bell.friendVal l then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ l : Fin n, bell.weight l := Finset.sum_congr rfl fun l _ => hinner l
      _ = 1 := bell.weight_sum_one
  aoe_read_friend y a b c hac := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hc : c = bell.friendVal l
    · rw [bell.alice_reads_friend a l (hc ▸ hac)]
      simp
    · simp [hc]
  local_agency_alice x y b c := by
    have hmargA (xx : Fin 3) :
        (∑ a : Bool, ∑ l : Fin n, bell.weight l * bell.aliceResp xx a l * bell.bobResp y b l *
          (if c = bell.friendVal l then (1 : ℝ) else 0)) =
        ∑ l : Fin n, bell.weight l * bell.bobResp y b l *
          (if c = bell.friendVal l then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      calc
        ∑ a : Bool, bell.weight l * bell.aliceResp xx a l * bell.bobResp y b l *
            (if c = bell.friendVal l then (1 : ℝ) else 0)
            = (bell.weight l * bell.bobResp y b l *
                (if c = bell.friendVal l then (1 : ℝ) else 0)) *
              ∑ a : Bool, bell.aliceResp xx a l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        _ = bell.weight l * bell.bobResp y b l *
              (if c = bell.friendVal l then (1 : ℝ) else 0) := by
          rw [bell.alice_sum_one xx l, mul_one]
    rw [hmargA x, hmargA 0]
  local_agency_bob x y₁ y₂ a c := by
    have hmargB (yy : Fin 3) :
        (∑ b : Bool, ∑ l : Fin n, bell.weight l * bell.aliceResp x a l * bell.bobResp yy b l *
          (if c = bell.friendVal l then (1 : ℝ) else 0)) =
        ∑ l : Fin n, bell.weight l * bell.aliceResp x a l *
          (if c = bell.friendVal l then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      calc
        ∑ b : Bool, bell.weight l * bell.aliceResp x a l * bell.bobResp yy b l *
            (if c = bell.friendVal l then (1 : ℝ) else 0)
            = (bell.weight l * bell.aliceResp x a l *
                (if c = bell.friendVal l then (1 : ℝ) else 0)) *
              ∑ b : Bool, bell.bobResp yy b l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        _ = bell.weight l * bell.aliceResp x a l *
              (if c = bell.friendVal l then (1 : ℝ) else 0) := by
          rw [bell.bob_sum_one yy l, mul_one]
    rw [hmargB y₁, hmargB y₂]

/-- Every Bell-local 3-setting model obeys `|CHSH_{1,2}| ≤ 2`, separating it strictly from
`prBoxThreeSettingLF` (`4 > 2`). -/
theorem bellLocal_threeSetting_chsh_le_two {n : ℕ} (bell : BellLocalThreeSettingModel n) :
    |bell.toThreeSettingLF.corr 1 1 + bell.toThreeSettingLF.corr 1 2 +
      bell.toThreeSettingLF.corr 2 1 - bell.toThreeSettingLF.corr 2 2| ≤ 2 := by
  have hcorr (x y : Fin 3) :
      bell.toThreeSettingLF.corr x y =
        ∑ l : Fin n, bell.weight l *
          ((∑ a : Bool, bell.aliceResp x a l * outcomeSign a) *
           (∑ b : Bool, bell.bobResp y b l * outcomeSign b)) := by
    unfold ThreeSettingOneFriendModel.corr BellLocalThreeSettingModel.toThreeSettingLF
    dsimp only
    calc
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
          (∑ l : Fin n, bell.weight l * bell.aliceResp x a l * bell.bobResp y b l *
            (if c = bell.friendVal l then (1 : ℝ) else 0)) * (outcomeSign a * outcomeSign b)
          = ∑ a : Bool, ∑ b : Bool, ∑ l : Fin n,
              bell.weight l * (bell.aliceResp x a l * outcomeSign a) *
                (bell.bobResp y b l * outcomeSign b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single (bell.friendVal l)]
        · simp only [↓reduceIte, mul_one]; ring
        · intro c _ hc; simp [hc]
        · intro hl; exact absurd (Finset.mem_univ (bell.friendVal l)) hl
      _ = ∑ l : Fin n, ∑ a : Bool, ∑ b : Bool,
            bell.weight l * (bell.aliceResp x a l * outcomeSign a) *
              (bell.bobResp y b l * outcomeSign b) := by
        have hstep :
            (∑ a : Bool, ∑ b : Bool, ∑ l : Fin n,
              bell.weight l * (bell.aliceResp x a l * outcomeSign a) *
                (bell.bobResp y b l * outcomeSign b)) =
            ∑ a : Bool, ∑ l : Fin n, ∑ b : Bool,
              bell.weight l * (bell.aliceResp x a l * outcomeSign a) *
                (bell.bobResp y b l * outcomeSign b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hstep, Finset.sum_comm]
      _ = ∑ l : Fin n, bell.weight l *
            ((∑ a : Bool, bell.aliceResp x a l * outcomeSign a) *
             (∑ b : Bool, bell.bobResp y b l * outcomeSign b)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        calc
          ∑ a : Bool, ∑ b : Bool,
              bell.weight l * (bell.aliceResp x a l * outcomeSign a) *
                (bell.bobResp y b l * outcomeSign b)
              = ∑ a : Bool, (bell.weight l * (bell.aliceResp x a l * outcomeSign a)) *
                  ∑ b : Bool, bell.bobResp y b l * outcomeSign b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
          _ = (∑ a : Bool, bell.weight l * (bell.aliceResp x a l * outcomeSign a)) *
                ∑ b : Bool, bell.bobResp y b l * outcomeSign b := by
            rw [← Finset.sum_mul]
          _ = bell.weight l *
                ((∑ a : Bool, bell.aliceResp x a l * outcomeSign a) *
                 (∑ b : Bool, bell.bobResp y b l * outcomeSign b)) := by
            rw [← Finset.mul_sum, mul_assoc]
  let α1 (l : Fin n) := ∑ a : Bool, bell.aliceResp 1 a l * outcomeSign a
  let α2 (l : Fin n) := ∑ a : Bool, bell.aliceResp 2 a l * outcomeSign a
  let β1 (l : Fin n) := ∑ b : Bool, bell.bobResp 1 b l * outcomeSign b
  let β2 (l : Fin n) := ∑ b : Bool, bell.bobResp 2 b l * outcomeSign b
  have hbound :
      ∀ l : Fin n, |α1 l * β1 l + α1 l * β2 l + α2 l * β1 l - α2 l * β2 l| ≤ 2 := by
    intro l
    have hs : ∀ a : Bool, |outcomeSign a| = 1 := fun a => by cases a <;> norm_num [outcomeSign]
    have ha (x : Fin 3) : |∑ a : Bool, bell.aliceResp x a l * outcomeSign a| ≤ 1 := by
      rw [abs_le]
      constructor
      · calc
          (-1 : ℝ) = ∑ a : Bool, bell.aliceResp x a l * (-1) := by
            rw [← Finset.sum_mul, bell.alice_sum_one x l]; norm_num
          _ ≤ ∑ a : Bool, bell.aliceResp x a l * outcomeSign a := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (abs_le.mp (hs a).le).1 (bell.alice_nonneg x a l)
      · calc
          ∑ a : Bool, bell.aliceResp x a l * outcomeSign a
              ≤ ∑ a : Bool, bell.aliceResp x a l * 1 := by
            refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (abs_le.mp (hs a).le).2 (bell.alice_nonneg x a l)
          _ = 1 := by rw [← Finset.sum_mul, bell.alice_sum_one x l, one_mul]
    have hb (y : Fin 3) : |∑ b : Bool, bell.bobResp y b l * outcomeSign b| ≤ 1 := by
      rw [abs_le]
      constructor
      · calc
          (-1 : ℝ) = ∑ b : Bool, bell.bobResp y b l * (-1) := by
            rw [← Finset.sum_mul, bell.bob_sum_one y l]; norm_num
          _ ≤ ∑ b : Bool, bell.bobResp y b l * outcomeSign b := by
            refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
              (abs_le.mp (hs b).le).1 (bell.bob_nonneg y b l)
      · calc
          ∑ b : Bool, bell.bobResp y b l * outcomeSign b
              ≤ ∑ b : Bool, bell.bobResp y b l * 1 := by
            refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
              (abs_le.mp (hs b).le).2 (bell.bob_nonneg y b l)
          _ = 1 := by rw [← Finset.sum_mul, bell.bob_sum_one y l, one_mul]
    have ha1 := abs_le.mp (ha 1)
    have ha2 := abs_le.mp (ha 2)
    have hb1 := abs_le.mp (hb 1)
    have hb2 := abs_le.mp (hb 2)
    have hpt : ∀ u v x y : ℝ, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 →
        -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → |u * x + u * y + v * x - v * y| ≤ 2 := by
      intro u v x y hu1 hu2 hv1 hv2 hx1 hx2 hy1 hy2
      have hfactor : u * x + u * y + v * x - v * y = u * (x + y) + v * (x - y) := by ring
      rw [hfactor]
      have h1 : |u * (x + y)| ≤ |x + y| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hu1, hu2⟩)
      have h2 : |v * (x - y)| ≤ |x - y| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hv1, hv2⟩)
      have hsum : |x + y| + |x - y| ≤ 2 := by
        rcases le_total 0 (x + y) with hpos1 | hneg1 <;>
        rcases le_total 0 (x - y) with hpos2 | hneg2
        · rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]; linarith
        · rw [abs_of_nonneg hpos1, abs_of_nonpos hneg2]; linarith
        · rw [abs_of_nonpos hneg1, abs_of_nonneg hpos2]; linarith
        · rw [abs_of_nonpos hneg1, abs_of_nonpos hneg2]; linarith
      exact (abs_add_le _ _).trans (by linarith)
    exact hpt _ _ _ _ ha1.1 ha1.2 ha2.1 ha2.2 hb1.1 hb1.2 hb2.1 hb2.2
  rw [hcorr 1 1, hcorr 1 2, hcorr 2 1, hcorr 2 2]
  have hcomb :
      (∑ l : Fin n, bell.weight l * (α1 l * β1 l)) +
        (∑ l : Fin n, bell.weight l * (α1 l * β2 l)) +
        (∑ l : Fin n, bell.weight l * (α2 l * β1 l)) -
        (∑ l : Fin n, bell.weight l * (α2 l * β2 l)) =
      ∑ l : Fin n, bell.weight l * (α1 l * β1 l + α1 l * β2 l + α2 l * β1 l - α2 l * β2 l) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hcomb]
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      (-2 : ℝ) = ∑ l : Fin n, bell.weight l * (-2) := by
        rw [← Finset.sum_mul, bell.weight_sum_one, one_mul]
      _ ≤ ∑ l : Fin n, bell.weight l *
          (α1 l * β1 l + α1 l * β2 l + α2 l * β1 l - α2 l * β2 l) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (abs_le.mp (hbound l)).1 (bell.weight_nonneg l)
  · calc
      ∑ l : Fin n, bell.weight l *
          (α1 l * β1 l + α1 l * β2 l + α2 l * β1 l - α2 l * β2 l)
          ≤ ∑ l : Fin n, bell.weight l * 2 := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (abs_le.mp (hbound l)).2 (bell.weight_nonneg l)
      _ = 2 := by rw [← Finset.sum_mul, bell.weight_sum_one, one_mul]

/-- Explicit counterexample showing `LocalAgency` alone (without `AOE`) permits Alice to signal
from Bob's setting `y` on `x = 0`. -/
def signalingWithoutAOEProb (x y : Fin 2) (a b c : Bool) : ℝ :=
  if x = 0 then (if a = (y == 1) ∧ b = true ∧ c = true then 1 else 0)
  else (if a = true ∧ b = true ∧ c = true then 1 else 0)

theorem signalingWithoutAOEProb_nonneg (x y : Fin 2) (a b c : Bool) :
    0 ≤ signalingWithoutAOEProb x y a b c := by
  unfold signalingWithoutAOEProb
  split_ifs <;> norm_num

theorem signalingWithoutAOEProb_sum_one (x y : Fin 2) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, signalingWithoutAOEProb x y a b c) = 1 := by
  simp_rw [Fintype.sum_bool]
  fin_cases x <;> fin_cases y <;> simp [signalingWithoutAOEProb]

theorem hasLocalAgency_without_aoe_can_signal :
    (∀ y b c, (∑ a : Bool, signalingWithoutAOEProb 1 y a b c) =
      ∑ a : Bool, signalingWithoutAOEProb 0 y a b c) ∧
    (∀ a c, (∑ b : Bool, signalingWithoutAOEProb 1 0 a b c) =
      ∑ b : Bool, signalingWithoutAOEProb 1 1 a b c) ∧
    (∑ b : Bool, ∑ c : Bool, signalingWithoutAOEProb 0 1 true b c) ≠
      ∑ b : Bool, ∑ c : Bool, signalingWithoutAOEProb 0 0 true b c := by
  refine ⟨?_, ?_, ?_⟩
  · intro y b c
    fin_cases y <;> cases b <;> cases c <;> simp [signalingWithoutAOEProb]
  · intro a c
    cases a <;> cases c <;> simp [signalingWithoutAOEProb]
  · simp [signalingWithoutAOEProb]

end MultiObserverNoGo
