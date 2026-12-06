import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.Viability
import WorldModelLanguage.MetaPolarity

/-!
# Incentive-Grounded Signaling & Arbiter-Free Truthfulness (`WorldModelLanguage.IncentiveGroundedSignaling`)

AI-written zero-axiom (`import Init` + `Becoming.*` + `WorldModelLanguage.MetaPolarity`, `[]`
axiom profile, `0` `sorry`) module closing the strategic-language mechanism-design frontier
beyond passive Crawford–Sobel communication walls (`Row WM8`):

1. **Spence Single-Crossing Differential-Burden Separation (`§1`):**
   - `spence_separating_iff`: exact equivalence placing receiver reward spread `w true - w false`
     inside `[burden true true - burden true false, burden false true - burden false false]`,
     with constructive witness `spence_constructive_separating_witness`.
   - `uniform_burden_refutes_separation` & `type_indep_burden_refutes_strict_separation`:
     zero-differential / type-independent signal burdens destroy separating equilibria.
2. **Groves / VCG Dominant-Strategy Truthfulness & Bilateral Deficit Wall (`§2`):**
   - `groves_truthful_dominant`: universal over arbitrary finite outcome lists `outcomes : List O`,
     agent count `n : Nat`, and rival-only baselines `baseline`: truthful reporting maximizes
     agent `i`'s net gain over every misreport and rival profile.
   - `bilateral_exchange_ir_eff_ic_deficit_wall` & `vcgBilateralWitness_satisfies_all`:
     discrete Myerson–Satterthwaite / Green–Laffont boundary proving every efficient,
     dominant-strategy IC, individually rational 2-agent exchange mechanism runs a strict
     transfer deficit `≥ 1` (`¬ ReserveNeutral`).
3. **Shared-Substrate Co-Fate Truthfulness Bridge (`§3`):**
   - `shared_substrate_endogenous_single_crossing` & `coFateDissipative_truthful_invariant`:
     coupling sender and receiver through a shared renewing substrate
     (`Becoming.Kernel.DissipativeOpen` + `Becoming.Viability`) induces endogenous single-crossing
     sustaining truthful warning at zero external reward (`Δw = 0`, no central sovereign) and
     preserving bounded drawdown invariance via `neutral_pair_invariant`.
   - `insulated_sender_defects_wall`: insulating the sender (`share = 0`) breaks separation,
     prefers deceptive silence, and drives drawdown past every finite ceiling `R`.
4. **Canonical `验 ⊭` & `独 ⊭` Boundaries (`§4`):**
   - `signaling_finite_prefix_undecided` (`Becoming.FinitePrefixFirewall`) &
     `signaling_dynamics_eval_indep` (`Becoming.Kernel.Modal.ParamIndep` /
     `Becoming.EvaluativeIndependence`).

Not proved and outside this `import Init` module (Rule 2 limitations): continuous measure-space
Bayes-Nash equilibria, infinite type manifolds, empirical human/LLM strategic compliance rates,
and normative selection of shared-substrate survival (`向〔生〕`).
-/

namespace WorldModelLanguage.IncentiveGroundedSignaling

/-! ## §0. Constructive `0`-Axiom `Int` Order & `Fin`-Sum Helpers -/

theorem nat_le_antisymm_local : ∀ {a b : Nat}, a ≤ b → b ≤ a → a = b
  | 0, 0, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | 0, _ + 1, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h1, h2 =>
    congrArg Nat.succ (nat_le_antisymm_local (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

theorem int_nonneg_add : ∀ {x y : Int}, x.NonNeg → y.NonNeg → (x + y).NonNeg
  | Int.ofNat m, Int.ofNat n, _, _ => Int.NonNeg.mk (m + n)

theorem int_neg_neg : ∀ x : Int, -(-x) = x
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

theorem int_sub_self (a : Int) : a - a = 0 :=
  MetaPolarity.int_add_right_neg a

theorem int_sub_zero (a : Int) : a - 0 = a :=
  MetaPolarity.int_add_zero a

theorem int_zero_sub (a : Int) : 0 - a = -a :=
  MetaPolarity.int_zero_add (-a)

theorem int_le_refl (x : Int) : x ≤ x := by
  change (x - x).NonNeg
  rw [int_sub_self]
  exact Int.NonNeg.mk 0

theorem int_le_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change (b - a).NonNeg at hab
  change (c - b).NonNeg at hbc
  change (c - a).NonNeg
  have hAdd : (b - a) + (c - b) = c - a := by
    change (b + -a) + (c + -b) = c + -a
    rw [MetaPolarity.int_add_comm b (-a), MetaPolarity.int_add_assoc (-a) b (c + -b),
      MetaPolarity.int_add_comm c (-b), ← MetaPolarity.int_add_assoc b (-b) c,
      MetaPolarity.int_add_right_neg, MetaPolarity.int_zero_add, MetaPolarity.int_add_comm (-a) c]
  rw [← hAdd]
  exact int_nonneg_add hab hbc

theorem int_le_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  change (b - a).NonNeg at h1
  change (a - b).NonNeg at h2
  rw [MetaPolarity.int_sub_eq_subNatNat] at h1 h2
  have hL1 := MetaPolarity.subNatNat_nonneg_to_le h1
  have hL2 := MetaPolarity.subNatNat_nonneg_to_le h2
  have hSumEq : MetaPolarity.intNeg b + MetaPolarity.intPos a =
      MetaPolarity.intPos b + MetaPolarity.intNeg a :=
    nat_le_antisymm_local hL1
      (by rw [Nat.add_comm (MetaPolarity.intPos b) (MetaPolarity.intNeg a),
              Nat.add_comm (MetaPolarity.intNeg b) (MetaPolarity.intPos a)]; exact hL2)
  have h0 : b - a = 0 := by
    rw [MetaPolarity.int_sub_eq_subNatNat, hSumEq, MetaPolarity.subNatNat_of_ge (Nat.le_refl _),
      Nat.sub_self]
    rfl
  have hEq : a + (b - a) = b := by
    change a + (b + -a) = b
    rw [MetaPolarity.int_add_comm b (-a), ← MetaPolarity.int_add_assoc a (-a) b,
      MetaPolarity.int_add_right_neg, MetaPolarity.int_zero_add]
  rw [h0, MetaPolarity.int_add_zero] at hEq
  exact hEq

theorem int_lt_irrefl (a : Int) : ¬ a < a := by
  intro h
  change (a - (a + 1)).NonNeg at h
  rw [MetaPolarity.int_sub_eq_subNatNat] at h
  have hLe := MetaPolarity.subNatNat_nonneg_to_le h
  have hA1 : MetaPolarity.intPos (a + 1) + MetaPolarity.intNeg a =
      MetaPolarity.intNeg (a + 1) + MetaPolarity.intPos a + 1 := by
    cases a with
    | ofNat n =>
      change MetaPolarity.intPos (Int.ofNat (n + 1)) + 0 =
        MetaPolarity.intNeg (Int.ofNat (n + 1)) + n + 1
      dsimp only [MetaPolarity.intPos, MetaPolarity.intNeg]
      rw [Nat.add_zero, Nat.zero_add]
    | negSucc n =>
      cases n with
      | zero => rfl
      | succ k =>
        change MetaPolarity.intPos (Int.negSucc k) + (k + 2) =
          MetaPolarity.intNeg (Int.negSucc k) + 0 + 1
        change 0 + (k + 2) = (k + 1) + 0 + 1
        rw [Nat.zero_add, Nat.add_zero]
  rw [Nat.add_comm (MetaPolarity.intNeg a) (MetaPolarity.intPos (a + 1)), hA1,
    Nat.add_comm (MetaPolarity.intPos a) (MetaPolarity.intNeg (a + 1))] at hLe
  exact Nat.not_succ_le_self _ hLe

theorem int_not_le_of_gt {a b : Int} (h : a < b) (hle : b ≤ a) : False :=
  int_lt_irrefl a (int_le_trans h hle)

theorem int_lt_trans {a b c : Int} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 : b ≤ b + 1 := by
    change ((b + 1) - b).NonNeg
    have hEq : (b + 1) + -b = 1 := by
      rw [MetaPolarity.int_add_comm b 1, MetaPolarity.int_add_assoc 1 b (-b),
        MetaPolarity.int_add_right_neg, MetaPolarity.int_add_zero]
    change ((b + 1) + -b).NonNeg
    rw [hEq]
    exact Int.NonNeg.mk 1
  exact int_le_trans hab (int_le_trans h1 hbc)

theorem int_ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  change (Int.ofNat n - Int.ofNat m).NonNeg
  rw [MetaPolarity.int_sub_eq_subNatNat]
  change (Int.subNatNat (n + 0) (0 + m)).NonNeg
  rw [Nat.add_zero, Nat.zero_add]
  exact MetaPolarity.subNatNat_nonneg_of_le h

theorem int_ofNat_lt_ofNat {m n : Nat} (h : m < n) : Int.ofNat m < Int.ofNat n :=
  int_ofNat_le_ofNat h

theorem int_neg_lt_neg {a b : Int} (h : a < b) : -b < -a := by
  change ((-a) - (-b + 1)).NonNeg
  change (b - (a + 1)).NonNeg at h
  have hEq : (-a) - (-b + 1) = b - (a + 1) := by
    change (-a) + -((-b) + 1) = b + -(a + 1)
    rw [MetaPolarity.int_neg_add (-b) 1, int_neg_neg b, MetaPolarity.int_neg_add a 1,
      ← MetaPolarity.int_add_assoc (-a) b (-1),
      MetaPolarity.int_add_comm (-a) b, MetaPolarity.int_add_assoc b (-a) (-1)]
  rw [hEq]
  exact h

theorem int_sub_le_sub_right {a b : Int} (h : a ≤ b) (c : Int) : a - c ≤ b - c := by
  change ((b - c) - (a - c)).NonNeg
  change (b - a).NonNeg at h
  have hEq : (b - c) - (a - c) = b - a := by
    change (b + -c) + -(a + -c) = b + -a
    rw [MetaPolarity.int_neg_add a (-c), int_neg_neg c, MetaPolarity.int_add_assoc b (-c) (-a + c),
      MetaPolarity.int_add_comm (-a) c, ← MetaPolarity.int_add_assoc (-c) c (-a),
      MetaPolarity.int_add_comm (-c) c, MetaPolarity.int_add_right_neg, MetaPolarity.int_zero_add]
  rw [hEq]
  exact h

theorem int_add_le_add_left {x y : Int} (h : x ≤ y) (a : Int) : a + x ≤ a + y := by
  change ((a + y) - (a + x)).NonNeg
  change (y - x).NonNeg at h
  have hEq : (a + y) - (a + x) = y - x := by
    change (a + y) + -(a + x) = y + -x
    rw [MetaPolarity.int_neg_add a x, MetaPolarity.int_add_comm a y,
      MetaPolarity.int_add_assoc y a (-a + -x), ← MetaPolarity.int_add_assoc a (-a) (-x),
      MetaPolarity.int_add_right_neg, MetaPolarity.int_zero_add]
  rw [hEq]
  exact h

theorem int_le_of_add_le_add_left {x y a : Int} (h : a + x ≤ a + y) : x ≤ y := by
  change (y - x).NonNeg
  change ((a + y) - (a + x)).NonNeg at h
  have hEq : (a + y) - (a + x) = y - x := by
    change (a + y) + -(a + x) = y + -x
    rw [MetaPolarity.int_neg_add a x, MetaPolarity.int_add_comm a y,
      MetaPolarity.int_add_assoc y a (-a + -x), ← MetaPolarity.int_add_assoc a (-a) (-x),
      MetaPolarity.int_add_right_neg, MetaPolarity.int_zero_add]
  rw [← hEq]
  exact h

theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change ((b + d) - (a + c)).NonNeg
  change (b - a).NonNeg at h1
  change (d - c).NonNeg at h2
  have hEq : (b + d) - (a + c) = (b - a) + (d - c) := by
    change (b + d) + -(a + c) = (b + -a) + (d + -c)
    rw [MetaPolarity.int_neg_add a c, MetaPolarity.int_add_assoc b d (-a + -c),
      MetaPolarity.int_add_comm (-a) (-c), ← MetaPolarity.int_add_assoc d (-c) (-a),
      MetaPolarity.int_add_comm (d + -c) (-a), ← MetaPolarity.int_add_assoc b (-a) (d + -c)]
  rw [hEq]
  exact int_nonneg_add h1 h2

theorem int_add_sub_assoc (a b c : Int) : a + (b - c) = (a + b) - c :=
  (MetaPolarity.int_add_assoc a b (-c)).symm

theorem int_sub_le_iff_le_add (a b c : Int) : a - b ≤ c ↔ a ≤ c + b := by
  have hEq : c - (a - b) = (c + b) - a := by
    change c + -(a + -b) = (c + b) + -a
    rw [MetaPolarity.int_neg_add a (-b), int_neg_neg b, MetaPolarity.int_add_comm (-a) b,
      ← MetaPolarity.int_add_assoc c b (-a)]
  constructor
  · intro h
    change (c - (a - b)).NonNeg at h
    change ((c + b) - a).NonNeg
    rw [← hEq]
    exact h
  · intro h
    change ((c + b) - a).NonNeg at h
    change (c - (a - b)).NonNeg
    rw [hEq]
    exact h

theorem int_le_sub_iff_add_le (a b c : Int) : a ≤ b - c ↔ a + c ≤ b := by
  have hEq : (b - c) - a = b - (a + c) := by
    change (b + -c) + -a = b + -(a + c)
    rw [MetaPolarity.int_neg_add a c, MetaPolarity.int_add_comm (-a) (-c),
      MetaPolarity.int_add_assoc b (-c) (-a)]
  constructor
  · intro h
    change ((b - c) - a).NonNeg at h
    change (b - (a + c)).NonNeg
    rw [← hEq]
    exact h
  · intro h
    change (b - (a + c)).NonNeg at h
    change ((b - c) - a).NonNeg
    rw [hEq]
    exact h

theorem int_sub_add_swap (a b c : Int) : (a - b) + c = (c - b) + a := by
  change (a + -b) + c = (c + -b) + a
  rw [MetaPolarity.int_add_assoc, MetaPolarity.int_add_comm (-b) c, ← MetaPolarity.int_add_assoc,
    MetaPolarity.int_add_comm a c, MetaPolarity.int_add_assoc, MetaPolarity.int_add_comm a (-b),
    ← MetaPolarity.int_add_assoc]

theorem int_eq_of_add_le_and_le_add {x y a b : Int}
    (h1 : a + y ≤ a + x) (h2 : b + x ≤ b + y) : x = y :=
  int_le_antisymm (int_le_of_add_le_add_left h2) (int_le_of_add_le_add_left h1)

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun j => f j.succ)

def sumFinExcept : (n : Nat) → Fin n → (Fin n → Int) → Int
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f =>
    match i with
    | ⟨0, _⟩ => sumFin n (fun j => f j.succ)
    | ⟨k + 1, hk⟩ =>
      f ⟨0, Nat.zero_lt_succ n⟩ +
        sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ)

theorem sumFin_eq_add_sumFinExcept :
    ∀ (n : Nat) (i : Fin n) (f : Fin n → Int),
      sumFin n f = f i + sumFinExcept n i f
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, _ => rfl
  | n + 1, ⟨k + 1, hk⟩, f => by
    have ih := sumFin_eq_add_sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ)
    have hAssoc1 := MetaPolarity.int_add_assoc (f ⟨0, Nat.zero_lt_succ n⟩)
      (f ⟨k + 1, hk⟩) (sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ))
    have hComm := MetaPolarity.int_add_comm (f ⟨0, Nat.zero_lt_succ n⟩) (f ⟨k + 1, hk⟩)
    have hAssoc2 := MetaPolarity.int_add_assoc (f ⟨k + 1, hk⟩)
      (f ⟨0, Nat.zero_lt_succ n⟩) (sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ))
    change f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun j => f j.succ) =
      f ⟨k + 1, hk⟩ + (f ⟨0, Nat.zero_lt_succ n⟩ +
        sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ))
    rw [ih]
    change f ⟨0, Nat.zero_lt_succ n⟩ + (f ⟨k + 1, hk⟩ +
        sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ)) =
      f ⟨k + 1, hk⟩ + (f ⟨0, Nat.zero_lt_succ n⟩ +
        sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ))
    rw [← hAssoc1, hComm, hAssoc2]

theorem sumFinExcept_congr_off :
    ∀ (n : Nat) (i : Fin n) (f g : Fin n → Int),
      (∀ j : Fin n, j ≠ i → f j = g j) →
      sumFinExcept n i f = sumFinExcept n i g
  | 0, i, _, _, _ => Fin.elim0 i
  | n + 1, ⟨0, h0⟩, f, g, hOff => by
    change sumFin n (fun j => f j.succ) = sumFin n (fun j => g j.succ)
    have hSucc : ∀ m (a b : Fin m → Int), (∀ j, a j = b j) → sumFin m a = sumFin m b := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
        intro a b hab
        change a ⟨0, Nat.zero_lt_succ k⟩ + sumFin k (fun j => a j.succ) =
          b ⟨0, Nat.zero_lt_succ k⟩ + sumFin k (fun j => b j.succ)
        rw [hab ⟨0, Nat.zero_lt_succ k⟩, ihk (fun j => a j.succ) (fun j => b j.succ) (fun j => hab j.succ)]
    refine hSucc n _ _ fun j => hOff j.succ ?_
    intro hEq
    have hVal : j.val + 1 = 0 := congrArg Fin.val hEq
    exact Nat.noConfusion hVal
  | n + 1, ⟨k + 1, hk⟩, f, g, hOff => by
    have h0Eq : f ⟨0, Nat.zero_lt_succ n⟩ = g ⟨0, Nat.zero_lt_succ n⟩ := by
      refine hOff ⟨0, Nat.zero_lt_succ n⟩ ?_
      intro hEq
      have hVal : 0 = k + 1 := congrArg Fin.val hEq
      exact Nat.noConfusion hVal
    have hTail := sumFinExcept_congr_off n ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (fun j => f j.succ) (fun j => g j.succ) fun j hne => by
        refine hOff j.succ ?_
        intro hEq
        have hVal : j.val + 1 = k + 1 := congrArg Fin.val hEq
        exact hne (Fin.ext (Nat.succ.inj hVal))
    change f ⟨0, Nat.zero_lt_succ n⟩ +
        sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => f j.succ) =
      g ⟨0, Nat.zero_lt_succ n⟩ +
        sumFinExcept n ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j => g j.succ)
    rw [h0Eq, hTail]

theorem nat_beq_refl_local : ∀ k : Nat, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => nat_beq_refl_local k

def updateFin {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun j => cond (Nat.beq j.val i.val) v (f j)

theorem updateFin_self {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (v : α) :
    updateFin f i v i = v := by
  unfold updateFin
  change cond (Nat.beq i.val i.val) v (f i) = v
  rw [nat_beq_refl_local i.val]
  rfl

theorem updateFin_of_ne {α : Type} {n : Nat} (f : Fin n → α) {i j : Fin n} (v : α)
    (hne : j ≠ i) : updateFin f i v j = f j := by
  unfold updateFin
  have hBeqFalse : Nat.beq j.val i.val = false := by
    cases hB : Nat.beq j.val i.val with
    | false => rfl
    | true => exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hB)) hne
  rw [hBeqFalse]
  rfl

/-! ## §1. Spence Single-Crossing Differential-Burden Separation -/

/-- Sender net utility of type `θ` (`false` = low, `true` = high) sending signal `m`
(`false` = low signal, `true` = high signal) under receiver reward schedule `w`. -/
def senderUtility (burden : Bool → Bool → Int) (w : Bool → Int) (θ m : Bool) : Int :=
  w m - burden θ m

/-- Truthful separating incentive compatibility (`θ = true ↦ m = true`, `θ = false ↦ m = false`). -/
def SeparatingEquilibrium (burden : Bool → Bool → Int) (w : Bool → Int) : Prop :=
  senderUtility burden w true false ≤ senderUtility burden w true true ∧
  senderUtility burden w false true ≤ senderUtility burden w false false

/-- Strict separating incentive compatibility. -/
def StrictSeparatingEquilibrium (burden : Bool → Bool → Int) (w : Bool → Int) : Prop :=
  senderUtility burden w true false < senderUtility burden w true true ∧
  senderUtility burden w false true < senderUtility burden w false false

/-- **Theorem 1 (`spence_separating_iff`):**
A separating truthful equilibrium exists iff the receiver reward spread `w true - w false` lies
in the closed interval `[burden true true - burden true false, burden false true - burden false false]`. -/
theorem spence_separating_iff (burden : Bool → Bool → Int) (w : Bool → Int) :
    SeparatingEquilibrium burden w ↔
      (burden true true - burden true false ≤ w true - w false ∧
       w true - w false ≤ burden false true - burden false false) := by
  unfold SeparatingEquilibrium senderUtility
  constructor
  · rintro ⟨hHigh, hLow⟩
    constructor
    · have h1 : (w false - burden true false) + burden true true ≤ w true :=
        (int_le_sub_iff_add_le _ _ _).mp hHigh
      rw [int_sub_add_swap] at h1
      exact (int_le_sub_iff_add_le _ _ _).mpr h1
    · have h1 : w true ≤ (w false - burden false false) + burden false true :=
        (int_sub_le_iff_le_add _ _ _).mp hLow
      rw [int_sub_add_swap] at h1
      exact (int_sub_le_iff_le_add _ _ _).mpr h1
  · rintro ⟨hLB, hUB⟩
    constructor
    · have h1 : (burden true true - burden true false) + w false ≤ w true :=
        (int_le_sub_iff_add_le _ _ _).mp hLB
      rw [int_sub_add_swap] at h1
      exact (int_le_sub_iff_add_le _ _ _).mpr h1
    · have h1 : w true ≤ (burden false true - burden false false) + w false :=
        (int_sub_le_iff_le_add _ _ _).mp hUB
      rw [int_sub_add_swap] at h1
      exact (int_sub_le_iff_le_add _ _ _).mpr h1

/-- The separating reward-spread interval is nonempty iff exact discrete single-crossing holds. -/
theorem spence_single_crossing_nonempty (burden : Bool → Bool → Int) :
    (∃ spread : Int,
      burden true true - burden true false ≤ spread ∧
      spread ≤ burden false true - burden false false) ↔
    burden true true - burden true false ≤ burden false true - burden false false := by
  constructor
  · rintro ⟨_, h1, h2⟩
    exact int_le_trans h1 h2
  · intro hSC
    exact ⟨burden true true - burden true false, int_le_refl _, hSC⟩

/-- Constructive witness: whenever discrete single-crossing holds, `wStar false = 0`,
`wStar true = burden true true - burden true false` achieves a separating truthful equilibrium. -/
theorem spence_constructive_separating_witness (burden : Bool → Bool → Int)
    (hSC : burden true true - burden true false ≤ burden false true - burden false false) :
    SeparatingEquilibrium burden (fun m => if m then burden true true - burden true false else 0) := by
  refine (spence_separating_iff burden _).mpr ?_
  change burden true true - burden true false ≤ (burden true true - burden true false) - 0 ∧
    (burden true true - burden true false) - 0 ≤ burden false true - burden false false
  rw [int_sub_zero]
  exact ⟨int_le_refl _, hSC⟩

/-- **Theorem 2 (`uniform_burden_refutes_separation`):**
When signal burden is uniform across signals (e.g., cheap talk `0` or signal-independent) and the
receiver offers a strictly higher reward for the high signal (`w false < w true`), no separating
truthful equilibrium exists (pooling/babbling wall). -/
theorem uniform_burden_refutes_separation (burden : Bool → Bool → Int) (w : Bool → Int)
    (hSigIndep : ∀ θ : Bool, burden θ true = burden θ false)
    (hSpread : w false < w true) :
    ¬ SeparatingEquilibrium burden w := by
  intro hEq
  have hBound := (spence_separating_iff burden w).mp hEq
  have hDiffZero : burden false true - burden false false = 0 := by
    rw [hSigIndep false, int_sub_self]
  have hWLe : w true - w false ≤ 0 := by
    rw [← hDiffZero]
    exact hBound.2
  have hLe : w true ≤ w false := by
    have h := (int_sub_le_iff_le_add (w true) (w false) 0).mp hWLe
    rw [MetaPolarity.int_zero_add] at h
    exact h
  exact int_not_le_of_gt hSpread hLe

/-- When signal burden is type-independent (`burden true m = burden false m`), both types share
identical preferences, refuting strict separation for every reward schedule `w`. -/
theorem type_indep_burden_refutes_strict_separation (burden : Bool → Bool → Int) (w : Bool → Int)
    (hTypeIndep : ∀ m : Bool, burden true m = burden false m) :
    ¬ StrictSeparatingEquilibrium burden w := by
  intro ⟨hHigh, hLow⟩
  have hSameF : senderUtility burden w true false = senderUtility burden w false false := by
    unfold senderUtility
    rw [hTypeIndep false]
  have hSameT : senderUtility burden w true true = senderUtility burden w false true := by
    unfold senderUtility
    rw [hTypeIndep true]
  rw [hSameF, hSameT] at hHigh
  exact int_lt_irrefl _ (int_lt_trans hHigh hLow)

/-! ## §2. Groves / VCG Dominant-Strategy Truthfulness & Bilateral Deficit Wall -/

/-- Outcome `oStar` maximizes total reported social valuation across `outcomes : List O`. -/
def IsSocialMax {O : Type} (outcomes : List O) (n : Nat) (r : Fin n → O → Int) (oStar : O) : Prop :=
  oStar ∈ outcomes ∧ ∀ o ∈ outcomes, sumFin n (fun j => r j o) ≤ sumFin n (fun j => r j oStar)

/-- Groves externality transfer for agent `i`: sum of all other agents' reported valuations
at outcome `o`, shifted by an arbitrary rival-only baseline `baseline r`. -/
def grovesTransfer {O : Type} (n : Nat) (baseline : (Fin n → O → Int) → Int)
    (r : Fin n → O → Int) (i : Fin n) (o : O) : Int :=
  sumFinExcept n i (fun j => r j o) - baseline r

/-- Agent net utility combining private valuation `v_i o` and Groves transfer `t`. -/
def grovesNetGain {O : Type} (v_i : O → Int) (t : Int) (o : O) : Int :=
  v_i o + t

/-- **Theorem 3 (`groves_truthful_dominant`):**
For any finite outcome list `outcomes : List O`, agent count `n`, agent `i`, true valuation `v_i`,
misreport `r_lie`, rival profile `r_others`, and rival-only baseline `baseline`, truthful reporting
weakly dominates `r_lie` under every rival report profile. -/
theorem groves_truthful_dominant {O : Type} (outcomes : List O) (n : Nat) (i : Fin n)
    (v_i r_lie : O → Int) (r_others : Fin n → O → Int)
    (baseline : (Fin n → O → Int) → Int)
    (hBaseline : ∀ r1 r2 : Fin n → O → Int, (∀ j, j ≠ i → r1 j = r2 j) → baseline r1 = baseline r2)
    {oTruth oLie : O}
    (hTruth : IsSocialMax outcomes n (updateFin r_others i v_i) oTruth)
    (hLie : IsSocialMax outcomes n (updateFin r_others i r_lie) oLie) :
    grovesNetGain v_i (grovesTransfer n baseline (updateFin r_others i r_lie) i oLie) oLie ≤
    grovesNetGain v_i (grovesTransfer n baseline (updateFin r_others i v_i) i oTruth) oTruth := by
  have hBaseEq : baseline (updateFin r_others i r_lie) = baseline (updateFin r_others i v_i) :=
    hBaseline _ _ fun j hne => by rw [updateFin_of_ne r_others r_lie hne, updateFin_of_ne r_others v_i hne]
  have hExceptLie :
      sumFinExcept n i (fun j => updateFin r_others i r_lie j oLie) =
      sumFinExcept n i (fun j => updateFin r_others i v_i j oLie) :=
    sumFinExcept_congr_off n i _ _ fun j hne => by
      rw [updateFin_of_ne r_others r_lie hne, updateFin_of_ne r_others v_i hne]
  have hSoc :
      sumFin n (fun j => updateFin r_others i v_i j oLie) ≤
      sumFin n (fun j => updateFin r_others i v_i j oTruth) :=
    hTruth.2 oLie hLie.1
  rw [sumFin_eq_add_sumFinExcept n i (fun j => updateFin r_others i v_i j oLie),
      sumFin_eq_add_sumFinExcept n i (fun j => updateFin r_others i v_i j oTruth),
      updateFin_self] at hSoc
  unfold grovesNetGain grovesTransfer
  rw [hExceptLie, hBaseEq, int_add_sub_assoc, int_add_sub_assoc]
  exact int_sub_le_sub_right hSoc (baseline (updateFin r_others i v_i))

/-- Two-type seller valuation (`0` or `2`). -/
def sellerVal (s : Bool) : Int := if s then 2 else 0

/-- Two-type buyer valuation (`1` or `3`). -/
def buyerVal (b : Bool) : Int := if b then 3 else 1

/-- Direct deterministic 2-agent bilateral exchange mechanism (`alloc`, `buyerTransfer`, `sellerTransfer`). -/
structure BilateralMechanism where
  trade : Bool → Bool → Bool
  buyerTransfer : Bool → Bool → Int
  sellerTransfer : Bool → Bool → Int

def bilateralBuyerUtility (m : BilateralMechanism) (s bReport bTrue : Bool) : Int :=
  (if m.trade s bReport then buyerVal bTrue else 0) + m.buyerTransfer s bReport

def bilateralSellerUtility (m : BilateralMechanism) (sReport b sTrue : Bool) : Int :=
  (if m.trade sReport b then -sellerVal sTrue else 0) + m.sellerTransfer sReport b

def BilateralEfficient (m : BilateralMechanism) : Prop :=
  ∀ s b : Bool, m.trade s b = true ↔ sellerVal s ≤ buyerVal b

def BilateralDSIC (m : BilateralMechanism) : Prop :=
  (∀ s bTrue bLie : Bool, bilateralBuyerUtility m s bLie bTrue ≤ bilateralBuyerUtility m s bTrue bTrue) ∧
  (∀ sTrue sLie b : Bool, bilateralSellerUtility m sLie b sTrue ≤ bilateralSellerUtility m sTrue b sTrue)

def BilateralIR (m : BilateralMechanism) : Prop :=
  (∀ s b : Bool, 0 ≤ bilateralBuyerUtility m s b b) ∧
  (∀ s b : Bool, 0 ≤ bilateralSellerUtility m s b s)

def ReserveNeutral (m : BilateralMechanism) : Prop :=
  ∀ s b : Bool, m.buyerTransfer s b + m.sellerTransfer s b ≤ 0

/-- **Theorem 4 (`bilateral_exchange_ir_eff_ic_deficit_wall`):**
Discrete Myerson–Satterthwaite / Green–Laffont boundary: every deterministic 2-agent bilateral
exchange mechanism over `sellerVal ∈ {0, 2}`, `buyerVal ∈ {1, 3}` that is Efficient, Dominant-Strategy
Incentive Compatible, and Individually Rational must run a strict net transfer deficit `≥ 1` at
`(false, true)` (`¬ ReserveNeutral`). -/
theorem bilateral_exchange_ir_eff_ic_deficit_wall (m : BilateralMechanism)
    (hEff : BilateralEfficient m) (hIC : BilateralDSIC m) (hIR : BilateralIR m) :
    1 ≤ m.buyerTransfer false true + m.sellerTransfer false true ∧ ¬ ReserveNeutral m := by
  have hTrFF : m.trade false false = true := (hEff false false).mpr (by decide)
  have hTrFT : m.trade false true = true := (hEff false true).mpr (by decide)
  have hTrTT : m.trade true true = true := (hEff true true).mpr (by decide)
  have hB1 : bilateralBuyerUtility m false true false ≤ bilateralBuyerUtility m false false false :=
    hIC.1 false false true
  have hB2 : bilateralBuyerUtility m false false true ≤ bilateralBuyerUtility m false true true :=
    hIC.1 false true false
  unfold bilateralBuyerUtility at hB1 hB2
  rw [hTrFT, hTrFF] at hB1 hB2
  have hBEq : m.buyerTransfer false true = m.buyerTransfer false false :=
    int_eq_of_add_le_and_le_add hB2 hB1
  have hBIR : 0 ≤ bilateralBuyerUtility m false false false := hIR.1 false false
  unfold bilateralBuyerUtility at hBIR
  rw [hTrFF] at hBIR
  have hBMinus1 : (-1 : Int) ≤ m.buyerTransfer false true := by
    rw [hBEq]
    have hShift : (-1 : Int) + 0 ≤ (-1 : Int) + (buyerVal false + m.buyerTransfer false false) :=
      int_add_le_add_left hBIR (-1)
    change (-1 : Int) + 0 ≤ (-1 : Int) + (1 + m.buyerTransfer false false) at hShift
    have hL : (-1 : Int) + 0 = -1 := MetaPolarity.int_add_zero (-1)
    have hR : (-1 : Int) + (1 + m.buyerTransfer false false) = m.buyerTransfer false false := by
      rw [← MetaPolarity.int_add_assoc]
      have hZ : (-1 : Int) + 1 = 0 := by decide
      rw [hZ, MetaPolarity.int_zero_add]
    rw [hL, hR] at hShift
    exact hShift
  have hS1 : bilateralSellerUtility m false true true ≤ bilateralSellerUtility m true true true :=
    hIC.2 true false true
  have hS2 : bilateralSellerUtility m true true false ≤ bilateralSellerUtility m false true false :=
    hIC.2 false true true
  unfold bilateralSellerUtility at hS1 hS2
  rw [hTrFT, hTrTT] at hS1 hS2
  have hSEq : m.sellerTransfer true true = m.sellerTransfer false true :=
    int_eq_of_add_le_and_le_add hS1 hS2
  have hSIR : 0 ≤ bilateralSellerUtility m true true true := hIR.2 true true
  unfold bilateralSellerUtility at hSIR
  rw [hTrTT] at hSIR
  have hSPlus2 : (2 : Int) ≤ m.sellerTransfer false true := by
    rw [← hSEq]
    have hShift : (2 : Int) + 0 ≤ (2 : Int) + (-sellerVal true + m.sellerTransfer true true) :=
      int_add_le_add_left hSIR 2
    change (2 : Int) + 0 ≤ (2 : Int) + (-2 + m.sellerTransfer true true) at hShift
    have hL : (2 : Int) + 0 = 2 := MetaPolarity.int_add_zero 2
    have hR : (2 : Int) + (-2 + m.sellerTransfer true true) = m.sellerTransfer true true := by
      rw [← MetaPolarity.int_add_assoc]
      have hZ : (2 : Int) + -2 = 0 := by decide
      rw [hZ, MetaPolarity.int_zero_add]
    rw [hL, hR] at hShift
    exact hShift
  have hSum : (1 : Int) ≤ m.buyerTransfer false true + m.sellerTransfer false true := by
    have hAdd := int_add_le_add hBMinus1 hSPlus2
    have hOne : (-1 : Int) + 2 = 1 := by decide
    rw [hOne] at hAdd
    exact hAdd
  refine ⟨hSum, fun hRN => ?_⟩
  have hZero := hRN false true
  have hBad : (1 : Int) ≤ 0 := int_le_trans hSum hZero
  exact absurd hBad (by decide)

/-- Tight VCG witness attaining exact deficit `= 1` while satisfying `Efficient ∧ DSIC ∧ IR`. -/
def vcgBilateralWitness : BilateralMechanism where
  trade s b := decide (sellerVal s ≤ buyerVal b)
  buyerTransfer s b := if s = false then -1 else if b = true then -2 else 0
  sellerTransfer _ b := if b = true then 2 else 0

theorem vcgBilateralWitness_satisfies_all :
    BilateralEfficient vcgBilateralWitness ∧
    BilateralDSIC vcgBilateralWitness ∧
    BilateralIR vcgBilateralWitness ∧
    vcgBilateralWitness.buyerTransfer false true + vcgBilateralWitness.sellerTransfer false true = 1 := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩
  · intro s b; cases s <;> cases b <;> decide
  · intro s bTrue bLie; cases s <;> cases bTrue <;> cases bLie <;> decide
  · intro sTrue sLie b; cases sTrue <;> cases sLie <;> cases b <;> decide
  · intro s b; cases s <;> cases b <;> decide
  · intro s b; cases s <;> cases b <;> decide

/-! ## §3. Shared-Substrate Co-Fate Truthfulness & Dissipative Viability Bridge -/

/-- Parameters for sender–receiver signaling over a shared renewing substrate (`share = 0` means
an asymmetrically insulated sender; `share > 0` couples the sender to unwarned crisis crash). -/
structure CoFateParams where
  sigDraw : Nat
  falseAlarmDraw : Nat
  crashLoss : Nat
  share : Nat

/-- Endogenous burden incurred by sender in state `crisis` (`false` = calm, `true` = crisis) when
sending signal `warn` (`false` = quiet, `true` = warn). -/
def coFateBurden (p : CoFateParams) (crisis warn : Bool) : Int :=
  match crisis, warn with
  | true, true => (p.sigDraw : Int)
  | true, false => ((p.share * p.crashLoss : Nat) : Int)
  | false, true => ((p.sigDraw + p.falseAlarmDraw : Nat) : Int)
  | false, false => 0

/-- **Theorem 5 (`shared_substrate_endogenous_single_crossing`):**
Coupling sender and receiver through a shared substrate with `sigDraw ≤ share * crashLoss` induces
endogenous single-crossing and makes truthful crisis warning a separating equilibrium under
**zero external transfer** (`w := fun _ => 0`, no central arbiter), strictly so when
`0 < sigDraw + falseAlarmDraw` and `sigDraw < share * crashLoss`. -/
theorem shared_substrate_endogenous_single_crossing (p : CoFateParams)
    (hCouple : p.sigDraw ≤ p.share * p.crashLoss) :
    (coFateBurden p true true - coFateBurden p true false ≤
      coFateBurden p false true - coFateBurden p false false) ∧
    SeparatingEquilibrium (coFateBurden p) (fun _ => 0) := by
  have hDiffLow :
      coFateBurden p false true - coFateBurden p false false = ((p.sigDraw + p.falseAlarmDraw : Nat) : Int) := by
    unfold coFateBurden
    exact int_sub_zero _
  have hDiffHighLeZero : coFateBurden p true true - coFateBurden p true false ≤ 0 := by
    unfold coFateBurden
    have hIntLe : Int.ofNat p.sigDraw ≤ Int.ofNat (p.share * p.crashLoss) :=
      int_ofNat_le_ofNat hCouple
    have hSub := int_sub_le_sub_right hIntLe (Int.ofNat (p.share * p.crashLoss))
    rw [int_sub_self] at hSub
    exact hSub
  have hLowNonneg : 0 ≤ coFateBurden p false true - coFateBurden p false false := by
    rw [hDiffLow]
    exact Int.NonNeg.mk _
  have hSC : coFateBurden p true true - coFateBurden p true false ≤
      coFateBurden p false true - coFateBurden p false false :=
    int_le_trans hDiffHighLeZero hLowNonneg
  refine ⟨hSC, (spence_separating_iff (coFateBurden p) (fun _ => 0)).mpr ?_⟩
  change coFateBurden p true true - coFateBurden p true false ≤ (0 : Int) - 0 ∧
    (0 : Int) - 0 ≤ coFateBurden p false true - coFateBurden p false false
  rw [int_sub_self]
  exact ⟨hDiffHighLeZero, hLowNonneg⟩

/-- Shared-substrate dissipative drawdown component (`Becoming.Kernel.DissipativeOpen.DiscreteDissipative`).
State `x : Nat` tracks cumulative substrate drawdown; unwarned crisis (`u.1 && !u.2`) adds
`crashLoss` drawdown, whereas warned crisis or calm balances renewal against `sigDraw`. -/
def coFateDissipative (sigDraw crashLoss : Nat) :
    _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative
      Nat _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale Nat (Bool × Bool) Unit where
  step x u x' := x' = x + (if u.1 && !u.2 then crashLoss else 0)
  out _ _ := ()
  storage x := x
  inRate u _ := if u.1 && !u.2 then crashLoss else sigDraw
  outRate u _ := if u.1 && !u.2 then 0 else sigDraw
  dissipative x u x' hStep := by
    subst hStep
    cases u with
    | mk crisis warn =>
      cases crisis <;> cases warn
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · change (x + crashLoss) + 0 ≤ x + crashLoss
        rw [Nat.add_zero]
        exact Nat.le_refl _
      · exact Nat.le_refl _

/-- Under the co-fate truthful warning regime (`crisis = true → warn = true`), drawdown sublevels
`{x | x ≤ R}` are modally closed (`Becoming.Kernel.Modal.Closed`) and invariant across every trace. -/
theorem coFateDissipative_truthful_invariant (sigDraw crashLoss R : Nat) :
    let AllowedTruthful : Nat → (Bool × Bool) → Prop := fun _ u => u.1 = true → u.2 = true
    _root_.Becoming.Kernel.Modal.Closed
        ((coFateDissipative sigDraw crashLoss).allowedStepRel AllowedTruthful)
        ((coFateDissipative sigDraw crashLoss).sublevel R) ∧
    (∀ x x' us,
      _root_.Generative.Trace
        ((coFateDissipative sigDraw crashLoss).toProcess AllowedTruthful) x us x' →
      (coFateDissipative sigDraw crashLoss).storage x' ≤
        (coFateDissipative sigDraw crashLoss).storage x) := by
  intro AllowedTruthful
  have hNeutral : ∀ x (u : Bool × Bool), AllowedTruthful x u →
      _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale.le
        ((coFateDissipative sigDraw crashLoss).inRate u ((coFateDissipative sigDraw crashLoss).out x u))
        ((coFateDissipative sigDraw crashLoss).outRate u ((coFateDissipative sigDraw crashLoss).out x u)) := by
    intro _ ⟨crisis, warn⟩ hAllow
    cases crisis <;> cases warn
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact absurd (hAllow rfl) Bool.noConfusion
    · exact Nat.le_refl _
  refine ⟨_root_.Becoming.Kernel.DissipativeOpen.neutral_pair_invariant
      (coFateDissipative sigDraw crashLoss) R
      _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative hNeutral,
    fun x x' us hTr =>
      (coFateDissipative sigDraw crashLoss).storage_trace_le
        _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative hNeutral hTr⟩

/-- **Theorem 6 (`insulated_sender_defects_wall`):**
When the sender is insulated from shared substrate loss (`p.share = 0`) and warning costs
`0 < p.sigDraw`: (1) zero-transfer truthful separation fails, (2) in crisis the insulated sender
strictly prefers deceptive silence (`warn = false`), and (3) a deceptive silence step during a
crisis with `R < crashLoss` escapes every `Becoming.Viability.Kernel` guarded by `x ≤ R`. -/
theorem insulated_sender_defects_wall (p : CoFateParams)
    (hIns : p.share = 0) (hSig : 0 < p.sigDraw) (R : Nat) (hCrash : R < p.crashLoss) :
    ¬ SeparatingEquilibrium (coFateBurden p) (fun _ => 0) ∧
    senderUtility (coFateBurden p) (fun _ => 0) true true <
      senderUtility (coFateBurden p) (fun _ => 0) true false ∧
    ¬ _root_.Becoming.Viability.Kernel
        { step := (coFateDissipative p.sigDraw p.crashLoss).step }
        (fun x => x ≤ R) 0 := by
  have hNotSep : ¬ SeparatingEquilibrium (coFateBurden p) (fun _ => 0) := by
    intro hEq
    have hBound := (spence_separating_iff (coFateBurden p) (fun _ => 0)).mp hEq
    have hHigh : Int.ofNat p.sigDraw ≤ 0 := by
      have h1 := hBound.1
      unfold coFateBurden at h1
      rw [hIns, Nat.zero_mul] at h1
      change Int.ofNat p.sigDraw - 0 ≤ (0 : Int) - 0 at h1
      rw [int_sub_zero, int_sub_zero] at h1
      exact h1
    have hPos : (0 : Int) < Int.ofNat p.sigDraw := int_ofNat_lt_ofNat hSig
    exact int_not_le_of_gt hPos hHigh
  have hPrefQuiet :
      senderUtility (coFateBurden p) (fun _ => 0) true true <
      senderUtility (coFateBurden p) (fun _ => 0) true false := by
    unfold senderUtility coFateBurden
    rw [hIns, Nat.zero_mul, int_zero_sub, int_zero_sub]
    change -(Int.ofNat p.sigDraw) < -(0 : Int)
    exact int_neg_lt_neg (int_ofNat_lt_ofNat hSig)
  have hBreach :
      ¬ _root_.Becoming.Viability.Kernel
          { step := (coFateDissipative p.sigDraw p.crashLoss).step }
          (fun x => x ≤ R) 0 := by
    intro hViable
    have hStep : ({ step := (coFateDissipative p.sigDraw p.crashLoss).step } :
        _root_.Generative.Process Nat (Bool × Bool)).step 0 (true, false) p.crashLoss := by
      change p.crashLoss = 0 + p.crashLoss
      rw [Nat.zero_add]
    have hReach : _root_.Becoming.Reach
        ({ step := (coFateDissipative p.sigDraw p.crashLoss).step } :
          _root_.Generative.Process Nat (Bool × Bool)) 0 p.crashLoss :=
      _root_.Becoming.Reach.of_step hStep
    have hLe : p.crashLoss ≤ R := hViable p.crashLoss hReach
    exact Nat.not_le_of_gt hCrash hLe
  exact ⟨hNotSep, hPrefQuiet, hBreach⟩

/-! ## §4. Canonical `验 ⊭` & `独 ⊭` Boundaries -/

/-- Observable signaling trace (`(warnSignal, cumulativeDrawdown)`). -/
def SignalingTrace : Type := Nat → (Bool × Nat)

def sigTraceViable (R : Nat) (tr : SignalingTrace) : Prop :=
  ∀ t : Nat, (tr t).2 ≤ R

def sigPrefix (k : Nat) (tr : SignalingTrace) : List (Bool × Nat) :=
  match k with
  | 0 => [tr 0]
  | n + 1 => tr (n + 1) :: sigPrefix n tr

theorem sigPrefix_eq_of_le (tr1 tr2 : SignalingTrace) :
    ∀ k : Nat, (∀ t : Nat, t ≤ k → tr1 t = tr2 t) → sigPrefix k tr1 = sigPrefix k tr2
  | 0, h => by
    change [tr1 0] = [tr2 0]
    rw [h 0 (Nat.le_refl 0)]
  | n + 1, h => by
    have hHead : tr1 (n + 1) = tr2 (n + 1) := h (n + 1) (Nat.le_refl _)
    have hTail : sigPrefix n tr1 = sigPrefix n tr2 :=
      sigPrefix_eq_of_le tr1 tr2 n fun t ht => h t (Nat.le_succ_of_le ht)
    change tr1 (n + 1) :: sigPrefix n tr1 = tr2 (n + 1) :: sigPrefix n tr2
    rw [hHead, hTail]

/-- **Model–World Boundary (`验 ⊭`, `signaling_finite_prefix_undecided`):**
Invokes `Becoming.FinitePrefixFirewall` directly: passing any finite horizon `T` of truthful
bounded-drawdown signaling never certifies eternal substrate survival (`trBad` matches `trGood`
through step `T` before suffering an unwarned crisis crash at `T + 1`). -/
theorem signaling_finite_prefix_undecided (T R crashLoss : Nat) (hCrash : R < crashLoss) :
    let trGood : SignalingTrace := fun _ => (true, 0)
    let trBad : SignalingTrace := fun t => cond (Nat.ble t T) (true, 0) (false, crashLoss)
    (sigPrefix T trGood = sigPrefix T trBad) ∧
    sigTraceViable R trGood ∧
    ¬ sigTraceViable R trBad ∧
    (∀ cert : SignalingTrace → Prop,
      _root_.Becoming.Kernel.Modal.Closed (fun a b => sigPrefix T a = sigPrefix T b) cert →
      ¬ ((∀ tr, sigTraceViable R tr → cert tr) ∧ (∀ tr, cert tr → sigTraceViable R tr))) := by
  intro trGood trBad
  have hPointwise : ∀ t : Nat, t ≤ T → trGood t = trBad t := by
    intro t ht
    change (true, 0) = cond (Nat.ble t T) (true, 0) (false, crashLoss)
    rw [MetaPolarity.nat_ble_eq_true_of_le ht]
    rfl
  have hAgree : sigPrefix T trGood = sigPrefix T trBad :=
    sigPrefix_eq_of_le trGood trBad T hPointwise
  have hGood : sigTraceViable R trGood := fun _ => Nat.zero_le R
  have hNotBad : ¬ sigTraceViable R trBad := by
    intro hV
    have hAt : (trBad (T + 1)).2 ≤ R := hV (T + 1)
    have hBleFalse : Nat.ble (T + 1) T = false := by
      cases hB : Nat.ble (T + 1) T with
      | false => rfl
      | true => exact absurd (MetaPolarity.nat_le_of_ble_eq_true (T + 1) T hB) (Nat.not_succ_le_self T)
    have hVal : (trBad (T + 1)).2 = crashLoss := by
      change (cond (Nat.ble (T + 1) T) (true, 0) (false, crashLoss)).2 = crashLoss
      rw [hBleFalse]
      rfl
    rw [hVal] at hAt
    exact Nat.not_le_of_gt hCrash hAt
  refine ⟨hAgree, hGood, hNotBad, fun cert hClosed => ?_⟩
  exact (@_root_.Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    SignalingTrace (fun a b => sigPrefix T a = sigPrefix T b) (sigTraceViable R)
    trGood trBad hAgree hGood hNotBad cert hClosed).2.2

/-- Sound finite-prefix Boolean monitors must still return undecided (`false`) on `trBad`. -/
theorem signaling_sound_monitor_undecided (T R crashLoss : Nat) (hCrash : R < crashLoss)
    (refutes : List (Bool × Nat) → Bool)
    (hSound : ∀ tr : SignalingTrace, sigTraceViable R tr → refutes (sigPrefix T tr) = false) :
    refutes (sigPrefix T (fun t => cond (Nat.ble t T) (true, 0) (false, crashLoss))) = false := by
  have hBase := signaling_finite_prefix_undecided T R crashLoss hCrash
  exact _root_.Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    sigPrefix T hBase.1 hBase.2.1 refutes hSound

/-- Coupled shared-substrate configuration witnessing truthful co-fate equilibrium. -/
structure CoFateEqWitness where
  params : CoFateParams
  coupled : params.sigDraw ≤ params.share * params.crashLoss

def SignalingDynamicsLaw (w : CoFateEqWitness) (_ : Bool → Prop) : Prop :=
  SeparatingEquilibrium (coFateBurden w.params) (fun _ => 0)

theorem coFateEqWitness_inhabited : ∃ w : CoFateEqWitness,
    ∀ eval : Bool → Prop, SignalingDynamicsLaw w eval := by
  refine ⟨⟨⟨1, 1, 2, 1⟩, Nat.le_of_lt (Nat.lt_succ_self 1)⟩, fun _ => ?_⟩
  exact (shared_substrate_endogenous_single_crossing ⟨1, 1, 2, 1⟩
    (Nat.le_of_lt (Nat.lt_succ_self 1))).2

/-- **Is–Ought Boundary (`独 ⊭`, `signaling_dynamics_eval_indep`):**
Incentive-grounded truthful separation (`SignalingDynamicsLaw`) is `Becoming.Kernel.Modal.ParamIndep`
of external evaluative stance (`Bool → Prop`), admits a bounded non-universal rival, and never
entails `MetaPolarity.Unrestricted`. -/
theorem signaling_dynamics_eval_indep :
    _root_.Becoming.Kernel.Modal.ParamIndep SignalingDynamicsLaw ∧
    (∃ w : CoFateEqWitness,
      SignalingDynamicsLaw w (fun b => b = true) ∧
      ¬ MetaPolarity.Unrestricted (fun b => b = true)) ∧
    ¬ (∀ w : CoFateEqWitness, ∀ eval : Bool → Prop,
        SignalingDynamicsLaw w eval → MetaPolarity.Unrestricted eval) := by
  have hIndep : _root_.Becoming.Kernel.Modal.ParamIndep SignalingDynamicsLaw :=
    fun _ _ _ h => h
  have hFail : ¬ MetaPolarity.Unrestricted (fun b => b = true) :=
    fun hU => Bool.noConfusion (hU false)
  obtain ⟨w0, hw0⟩ := coFateEqWitness_inhabited
  have hAdm := _root_.Becoming.EvaluativeIndependence.Independent.admits_rival
    hIndep (holds := hw0 (fun _ => true)) hFail
  refine ⟨hIndep, ⟨w0, hAdm.1, hAdm.2⟩, fun hEntails => ?_⟩
  have hDead := _root_.Becoming.EvaluativeIndependence.Independent.not_entails
    hIndep hEntails hFail (d := w0) (v := fun _ => true)
  exact hDead (hw0 _)

end WorldModelLanguage.IncentiveGroundedSignaling
