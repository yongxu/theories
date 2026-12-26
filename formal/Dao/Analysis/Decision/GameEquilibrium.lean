import Dao.Core.Kernel.Fixpoint
import Dao.Core.Meta
import Dao.Analysis.Probability.Divergences
import Mathlib.Data.Finset.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic

/-!
# Abreu–Pearce–Stacchetti Self-Generation Fixed-Point Equivalence

**Main theorem.** `memSelfGenIffPpe`: a payoff vector lies in the self-generating set `SelfGenSet G k` iff it is the initial value of a one-period coalition perfect public equilibrium.

Proved inside this model:
- Finite repeated games with imperfect public monitoring (`PublicSystem`), `BoxVec`, and the
  Knaster–Tarski self-generation equivalence `memSelfGenIffPpe` (refining `gfpFixed`).

Scope:
- Split from the former `Synthesis.lean` (§4).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Decision`).
-/

namespace Dao.Analysis.Decision.GameEquilibrium

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Fixpoint
open Dao.Analysis.Probability.Divergences

/-! ## 4. Abreu–Pearce–Stacchetti (APS) Self-Generation Fixed-Point Equivalence -/

/-- Invariant hypercube `[-M, M]^n` of bounded discounted return vectors. -/
abbrev BoxVec (n : ℕ) (M : ℝ) : Type :=
  { v : Fin n → ℝ // ∀ i : Fin n, |v i| ≤ M }

/-- Finite repeated system with imperfect public monitoring and uniform stage bound `bound`. -/
structure PublicSystem (n : ℕ) (A : Fin n → Type) (Y : Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y] where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  bound : ℝ
  hbound : 0 ≤ bound
  stageReturn : Fin n → (∀ i, A i) → ℝ
  hstageBound : ∀ i a, |stageReturn i a| ≤ bound
  sigDist : (∀ i, A i) → FinDist Y

/-- Continuation-discounted return for coordinate `i` under action profile `a` and
continuation map `w : Y → BoxVec n G.bound`. -/
noncomputable def discountedReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) (i : Fin n) : ℝ :=
  (1 - G.δ) * G.stageReturn i a + G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i

theorem absDiscountedReturnLe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) (i : Fin n) :
    |discountedReturn G a w i| ≤ G.bound := by
  unfold discountedReturn
  have h1δ : 0 ≤ 1 - G.δ := by linarith [G.hδ1]
  have hδ0 : 0 ≤ G.δ := le_of_lt G.hδ0
  have hsum : |∑ y : Y, (G.sigDist a).w y * (w y).1 i| ≤ G.bound := by
    calc |∑ y : Y, (G.sigDist a).w y * (w y).1 i|
        ≤ ∑ y : Y, |(G.sigDist a).w y * (w y).1 i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Y, (G.sigDist a).w y * |(w y).1 i| :=
          Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg ((G.sigDist a).nonneg y)]
      _ ≤ ∑ y : Y, (G.sigDist a).w y * G.bound :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ((w y).2 i) ((G.sigDist a).nonneg y)
      _ = (∑ y : Y, (G.sigDist a).w y) * G.bound := (Finset.sum_mul _ _ _).symm
      _ = G.bound := by rw [(G.sigDist a).sumEqOne, one_mul]
  calc |(1 - G.δ) * G.stageReturn i a + G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i|
      ≤ |(1 - G.δ) * G.stageReturn i a| + |G.δ * ∑ y : Y, (G.sigDist a).w y * (w y).1 i| :=
        abs_add_le _ _
    _ = (1 - G.δ) * |G.stageReturn i a| + G.δ * |∑ y : Y, (G.sigDist a).w y * (w y).1 i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1δ, abs_of_nonneg hδ0]
    _ ≤ (1 - G.δ) * G.bound + G.δ * G.bound :=
        add_le_add (mul_le_mul_of_nonneg_left (G.hstageBound i a) h1δ)
          (mul_le_mul_of_nonneg_left hsum hδ0)
    _ = G.bound := by ring

/-- Unilateral one-period incentive compatibility. -/
def UnilateralIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (i : Fin n) (a' : A i),
    discountedReturn G (Function.update a i a') w i ≤ discountedReturn G a w i

/-- One-period `k`-strong coalition incentive compatibility. -/
def CoalitionStrongIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) : Prop :=
  ∀ (C : Finset (Fin n)), 1 ≤ C.card → C.card ≤ k →
    ∀ (a' : ∀ i, A i), (∀ j, j ∉ C → a' j = a j) →
      ¬ (∀ i ∈ C, discountedReturn G a w i < discountedReturn G a' w i)

theorem coalitionStrongICOfLe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    {G : PublicSystem n A Y} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {a : ∀ i, A i} {w : Y → BoxVec n G.bound}
    (h : CoalitionStrongIC G k₂ a w) : CoalitionStrongIC G k₁ a w :=
  fun C h1 hle => h C h1 (le_trans hle hk)

theorem coalitionStrongICOneIffUnilateralIC {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (a : ∀ i, A i) (w : Y → BoxVec n G.bound) :
    CoalitionStrongIC G 1 a w ↔ UnilateralIC G a w := by
  constructor
  · intro hC i a'
    by_contra hlt
    replace hlt : discountedReturn G a w i < discountedReturn G (Function.update a i a') w i :=
      lt_of_not_ge hlt
    have hcard : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    refine hC {i} (le_of_eq hcard.symm) (le_of_eq hcard) (Function.update a i a') ?_ ?_
    · intro j hj
      have hne : j ≠ i := by simpa using hj
      exact Function.update_of_ne hne a' a
    · intro j hj
      have hji : j = i := by simpa using hj
      subst hji
      exact hlt
  · intro hU C h1 hle a' hagree hstrict
    have hcard : C.card = 1 := le_antisymm hle h1
    rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
    have ha' : a' = Function.update a i (a' i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hagree j (by simpa using hji)
    have hlt : discountedReturn G a w i < discountedReturn G (Function.update a i (a' i)) w i := by
      rw [← ha']
      exact hstrict i (Finset.mem_singleton_self i)
    exact not_lt_of_ge (hU i (a' i)) hlt

/-- Abreu–Pearce–Stacchetti (1990) self-generation operator `B_k(W)`. -/
def apsOp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (W : Set (BoxVec n G.bound)) : Set (BoxVec n G.bound) :=
  { v | ∃ (α : ∀ i, A i) (w : Y → BoxVec n G.bound),
      (∀ y, w y ∈ W) ∧
      (∀ i, v.1 i = discountedReturn G α w i) ∧
      UnilateralIC G α w ∧
      CoalitionStrongIC G k α w }

theorem apsOpMono {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) : Monotone (apsOp G k) := by
  intro _ _ hsub _ ⟨α, w, hw, heq, hU, hC⟩
  exact ⟨α, w, fun y => hsub (hw y), heq, hU, hC⟩

/-- Bundled monotone order homomorphism on `Set (BoxVec n G.bound)`. -/
def apsOrderHom {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) :
    Set (BoxVec n G.bound) →o Set (BoxVec n G.bound) where
  toFun := apsOp G k
  monotone' := apsOpMono G k

/-- Greatest self-generating value set `E_k(G) := OrderHom.gfp (apsOrderHom G k)`. -/
def SelfGenSet {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) : Set (BoxVec n G.bound) :=
  OrderHom.gfp (apsOrderHom G k)

theorem selfGenSetEqApsOp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) :
    SelfGenSet G k = apsOp G k (SelfGenSet G k) :=
  (apsOrderHom G k).map_gfp.symm

theorem apsSelfGenerationSubset {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G k W) : W ⊆ SelfGenSet G k :=
  (apsOrderHom G k).le_gfp hW

theorem selfGenSetIffCoreGfp {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (v : BoxVec n G.bound) :
    v ∈ SelfGenSet G k ↔ Gfp (fun W u => u ∈ apsOp G k W) v :=
  Iff.rfl

/-- A public strategy assigns an action profile to every finite public signal history. -/
abbrev PublicStrategy {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (_G : PublicSystem n A Y) : Type :=
  List Y → (∀ i, A i)

/-- Discounted `T`-horizon expected return from public history `h` under `σ`. -/
noncomputable def horizonReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G)
    (h : List Y) (T : ℕ) (i : Fin n) : ℝ :=
  Nat.rec (motive := fun _ => List Y → Fin n → ℝ)
    (fun _ _ => 0)
    (fun _ rec h' i' =>
      (1 - G.δ) * G.stageReturn i' (σ h') +
        G.δ * ∑ y : Y, (G.sigDist (σ h')).w y * rec (h' ++ [y]) i')
    T h i

theorem horizonReturnZero {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (h : List Y) (i : Fin n) :
    horizonReturn G σ h 0 i = 0 := rfl

theorem horizonReturnSucc {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (h : List Y) (T : ℕ) (i : Fin n) :
    horizonReturn G σ h (T + 1) i =
      (1 - G.δ) * G.stageReturn i (σ h) +
        G.δ * ∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i := rfl

/-- Infinite-horizon discounted return `v` from public history `h` under strategy `σ`. -/
def InfiniteReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (h : List Y) (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, Filter.Tendsto (fun T => horizonReturn G σ h T i) Filter.atTop (nhds (v i))

/-- Public Perfect Equilibrium `(σ, V)` of `G`. -/
def IsPublicPerfectEq {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) : Prop :=
  (∀ h, InfiniteReturn G σ h (V h).1) ∧
  (∀ h, UnilateralIC G (σ h) (fun y => V (h ++ [y])))

/-- One-period `k`-strong coalition Public Perfect Equilibrium `(σ, V)`. -/
def IsOnePeriodCoalitionPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (σ : PublicStrategy G)
    (V : List Y → BoxVec n G.bound) : Prop :=
  IsPublicPerfectEq G σ V ∧
  (∀ h, CoalitionStrongIC G k (σ h) (fun y => V (h ++ [y])))

theorem isOnePeriodCoalitionPpeOneIff {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound) :
    IsOnePeriodCoalitionPpe G 1 σ V ↔ IsPublicPerfectEq G σ V := by
  constructor
  · exact And.left
  · intro hPpe
    exact ⟨hPpe, fun h => (coalitionStrongICOneIffUnilateralIC G _ _).mpr (hPpe.2 h)⟩

theorem absHorizonReturnSubLeOfBellman {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i, (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i) :
    ∀ (T : ℕ) (h : List Y) (i : Fin n),
      |horizonReturn G σ h T i - (V h).1 i| ≤ G.bound * G.δ ^ T
  | 0, h, i => by
    rw [horizonReturnZero, zero_sub, abs_neg, pow_zero, mul_one]
    exact (V h).2 i
  | T + 1, h, i => by
    have hdiff :
        horizonReturn G σ h (T + 1) i - (V h).1 i =
          G.δ * ∑ y : Y, (G.sigDist (σ h)).w y *
            (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i) := by
      rw [hBell h i, horizonReturnSucc]
      unfold discountedReturn
      dsimp only
      have hsub :
          (∑ y : Y, (G.sigDist (σ h)).w y * horizonReturn G σ (h ++ [y]) T i) -
            (∑ y : Y, (G.sigDist (σ h)).w y * (V (h ++ [y])).1 i) =
            ∑ y : Y, (G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [← hsub]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (le_of_lt G.hδ0)]
    have hsum :
        |∑ y : Y, (G.sigDist (σ h)).w y *
            (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| ≤
          G.bound * G.δ ^ T := by
      calc |∑ y : Y, (G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
          ≤ ∑ y : Y, |(G.sigDist (σ h)).w y *
              (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : Y, (G.sigDist (σ h)).w y *
              |horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i| :=
            Finset.sum_congr rfl fun y _ => by
              rw [abs_mul, abs_of_nonneg ((G.sigDist (σ h)).nonneg y)]
        _ ≤ ∑ y : Y, (G.sigDist (σ h)).w y * (G.bound * G.δ ^ T) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (absHorizonReturnSubLeOfBellman G σ V hBell T (h ++ [y]) i)
                ((G.sigDist (σ h)).nonneg y)
        _ = (∑ y : Y, (G.sigDist (σ h)).w y) * (G.bound * G.δ ^ T) :=
            (Finset.sum_mul _ _ _).symm
        _ = G.bound * G.δ ^ T := by rw [(G.sigDist (σ h)).sumEqOne, one_mul]
    calc G.δ * |∑ y : Y, (G.sigDist (σ h)).w y *
            (horizonReturn G σ (h ++ [y]) T i - (V (h ++ [y])).1 i)|
        ≤ G.δ * (G.bound * G.δ ^ T) := mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
      _ = G.bound * G.δ ^ (T + 1) := by rw [pow_succ]; ring

theorem infiniteReturnOfBellman {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hBell : ∀ h i, (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i)
    (h : List Y) : InfiniteReturn G σ h (V h).1 := by
  intro i
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => G.bound * G.δ ^ T) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul G.bound
  have hlo : Filter.Tendsto (fun T : ℕ => (V h).1 i - G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [sub_zero] using tendsto_const_nhds.sub htail
  have hhi : Filter.Tendsto (fun T : ℕ => (V h).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [add_zero] using tendsto_const_nhds.add htail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro T
    have hb := abs_sub_le_iff.mp (absHorizonReturnSubLeOfBellman G σ V hBell T h i)
    linarith [hb.2]
  · intro T
    have hb := abs_sub_le_iff.mp (absHorizonReturnSubLeOfBellman G σ V hBell T h i)
    linarith [hb.1]

theorem bellmanOfInfiniteReturn {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hInf : ∀ h, InfiniteReturn G σ h (V h).1) (h : List Y) (i : Fin n) :
    (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i := by
  have hL : Filter.Tendsto (fun T => horizonReturn G σ h (T + 1) i)
      Filter.atTop (nhds ((V h).1 i)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (hInf h i)
  have hR : Filter.Tendsto (fun T => horizonReturn G σ h (T + 1) i)
      Filter.atTop (nhds (discountedReturn G (σ h) (fun y => V (h ++ [y])) i)) := by
    simp_rw [horizonReturnSucc]
    unfold discountedReturn
    refine tendsto_const_nhds.add ?_
    refine Filter.Tendsto.const_mul G.δ ?_
    refine tendsto_finsetSum Finset.univ fun y _ => ?_
    exact (hInf (h ++ [y]) i).const_mul ((G.sigDist (σ h)).w y)
  exact tendsto_nhds_unique hL hR

theorem horizonReturnLeOfUnilateralDev {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ σ' : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPpe : IsPublicPerfectEq G σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j) :
    ∀ (T : ℕ) (h : List Y),
      horizonReturn G σ' h T i ≤ (V h).1 i + G.bound * G.δ ^ T
  | 0, h => by
    rw [horizonReturnZero, pow_zero, mul_one]
    have hneg := (abs_le.mp ((V h).2 i)).1
    linarith
  | T + 1, h => by
    rw [horizonReturnSucc]
    have hupd : σ' h = Function.update (σ h) i (σ' h i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hdev h j hji
    have hsum :
        ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i ≤
          (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T := by
      calc ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i
          ≤ ∑ y : Y, (G.sigDist (σ' h)).w y * ((V (h ++ [y])).1 i + G.bound * G.δ ^ T) :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (horizonReturnLeOfUnilateralDev G σ σ' V hPpe i hdev T (h ++ [y]))
                ((G.sigDist (σ' h)).nonneg y)
        _ = (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) +
              (∑ y : Y, (G.sigDist (σ' h)).w y) * (G.bound * G.δ ^ T) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T := by
            rw [(G.sigDist (σ' h)).sumEqOne, one_mul]
    have hIc : discountedReturn G (σ' h) (fun y => V (h ++ [y])) i ≤ (V h).1 i := by
      rw [bellmanOfInfiniteReturn G σ V hPpe.1 h i, hupd]
      exact hPpe.2 h i (σ' h i)
    have hmul :
        G.δ * ∑ y : Y, (G.sigDist (σ' h)).w y * horizonReturn G σ' (h ++ [y]) T i ≤
          G.δ * ((∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i) + G.bound * G.δ ^ T) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt G.hδ0)
    have hev : discountedReturn G (σ' h) (fun y => V (h ++ [y])) i =
        (1 - G.δ) * G.stageReturn i (σ' h) +
          G.δ * ∑ y : Y, (G.sigDist (σ' h)).w y * (V (h ++ [y])).1 i := rfl
    have hpow : G.δ * (G.bound * G.δ ^ T) = G.bound * G.δ ^ (T + 1) := by
      rw [pow_succ]; ring
    linarith

/-- One-Shot Deviation Principle against arbitrary history-dependent unilateral deviations. -/
theorem oneShotDeviationPrinciple {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (σ σ' : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hPpe : IsPublicPerfectEq G σ V) (i : Fin n)
    (hdev : ∀ h j, j ≠ i → σ' h j = σ h j)
    (h : List Y) (v' : Fin n → ℝ) (hInf' : InfiniteReturn G σ' h v') :
    v' i ≤ (V h).1 i := by
  have hpow : Filter.Tendsto (fun T : ℕ => G.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt G.hδ0) G.hδ1
  have htail : Filter.Tendsto (fun T : ℕ => (V h).1 i + G.bound * G.δ ^ T)
      Filter.atTop (nhds ((V h).1 i)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul G.bound)
  exact le_of_tendsto_of_tendsto' (hInf' i) htail
    (fun T => horizonReturnLeOfUnilateralDev G σ σ' V hPpe i hdev T h)

theorem apsSelfGenerationExtractsCoalitionPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) {W : Set (BoxVec n G.bound)}
    (hW : W ⊆ apsOp G k W) {v₀ : BoxVec n G.bound} (hv₀ : v₀ ∈ W) :
    ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
      V [] = v₀ ∧ (∀ h, V h ∈ W) ∧ IsOnePeriodCoalitionPpe G k σ V := by
  let S := { v : BoxVec n G.bound // v ∈ W }
  let actOf : S → (∀ i, A i) := fun x => Classical.choose (hW x.2)
  let contOf : S → (Y → BoxVec n G.bound) :=
    fun x => Classical.choose (Classical.choose_spec (hW x.2))
  have hSpec : ∀ x : S,
      (∀ y, contOf x y ∈ W) ∧
      (∀ i, x.1.1 i = discountedReturn G (actOf x) (contOf x) i) ∧
      UnilateralIC G (actOf x) (contOf x) ∧
      CoalitionStrongIC G k (actOf x) (contOf x) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hW x.2))
  let stepState : S → Y → S := fun x y => ⟨contOf x y, (hSpec x).1 y⟩
  let stateAt : List Y → S := fun h => h.foldl stepState ⟨v₀, hv₀⟩
  let σ : PublicStrategy G := fun h => actOf (stateAt h)
  let V : List Y → BoxVec n G.bound := fun h => (stateAt h).1
  have hStep : ∀ h y, V (h ++ [y]) = contOf (stateAt h) y := by
    intro h y
    show ((h ++ [y]).foldl stepState ⟨v₀, hv₀⟩).1 = contOf (stateAt h) y
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hBell : ∀ h i, (V h).1 i = discountedReturn G (σ h) (fun y => V (h ++ [y])) i := by
    intro h i
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.1 i
  refine ⟨σ, V, rfl, fun h => (stateAt h).2, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact infiniteReturnOfBellman G σ V hBell h
  · intro h
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.2.1
  · intro h
    have hfun : (fun y => V (h ++ [y])) = contOf (stateAt h) := funext (hStep h)
    rw [hfun]
    exact (hSpec (stateAt h)).2.2.2

theorem coalitionPpeValuesSelfGenerating {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound)
    (hCppe : IsOnePeriodCoalitionPpe G k σ V) :
    let W : Set (BoxVec n G.bound) := { u | ∃ h : List Y, V h = u }
    W ⊆ apsOp G k W ∧ V [] ∈ SelfGenSet G k := by
  intro W
  have hW : W ⊆ apsOp G k W := by
    intro u ⟨h, hu⟩
    subst hu
    refine ⟨σ h, fun y => V (h ++ [y]), fun y => ⟨h ++ [y], rfl⟩, ?_, hCppe.1.2 h, hCppe.2 h⟩
    exact fun i => bellmanOfInfiniteReturn G σ V hCppe.1.1 h i
  refine ⟨hW, (selfGenSetIffCoreGfp G k (V [])).mpr ?_⟩
  exact gfpGreatest (K := W) (fun _ hu => hW hu) (V []) ⟨[], rfl⟩

/-- **APS Self-Generation Fixed-Point Equivalence (`memSelfGenIffPpe`, P3 construction):**
refines `Dao.Core.Kernel.Fixpoint.gfpFixed`: `v₀ ∈ SelfGenSet G k` if and only if `v₀` is realized
as the initial return vector of a one-period `k`-strong coalition Public Perfect Equilibrium `(σ, V)`. -/
@[pillar P3 construction, refines Dao.Core.Kernel.Fixpoint.gfpFixed]
theorem memSelfGenIffPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (v₀ : BoxVec n G.bound) :
    v₀ ∈ SelfGenSet G k ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ IsOnePeriodCoalitionPpe G k σ V := by
  constructor
  · intro hv₀
    let F := fun (W : Set (BoxVec n G.bound)) u => u ∈ apsOp G k W
    have hMono : MonotoneOp F :=
      fun _ _ hsub _ hu => apsOpMono G k (fun {_} hx => hsub _ hx) hu
    let W : Set (BoxVec n G.bound) := Gfp F
    have hW : W ⊆ apsOp G k W := fun {v} => (gfpFixed hMono v).mp
    have hv : v₀ ∈ W := (selfGenSetIffCoreGfp G k v₀).mp hv₀
    rcases apsSelfGenerationExtractsCoalitionPpe G k hW hv with ⟨σ, V, h0, _, hCppe⟩
    exact ⟨σ, V, h0, hCppe⟩
  · rintro ⟨σ, V, h0, hCppe⟩
    rw [← h0]
    exact (coalitionPpeValuesSelfGenerating G k σ V hCppe).2

/-- Unilateral (`k = 1`) specialization of `memSelfGenIffPpe`. -/
theorem memSelfGenIffUnilateralPpe {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (v₀ : BoxVec n G.bound) :
    v₀ ∈ SelfGenSet G 1 ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ IsPublicPerfectEq G σ V := by
  rw [memSelfGenIffPpe G 1 v₀]
  constructor
  · rintro ⟨σ, V, h0, hCppe⟩
    exact ⟨σ, V, h0, hCppe.1⟩
  · rintro ⟨σ, V, h0, hPpe⟩
    exact ⟨σ, V, h0, (isOnePeriodCoalitionPpeOneIff G σ V).mpr hPpe⟩


end Dao.Analysis.Decision.GameEquilibrium
