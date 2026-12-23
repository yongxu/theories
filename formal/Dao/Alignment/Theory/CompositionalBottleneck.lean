import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# When does a factorized channel generalize?
(`Dao.Alignment.Theory.CompositionalBottleneck`)

Modernized harvest of `archive/v1-final:experiments/integrated-correction/general-framework/
generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/CompositionalBottleneck.lean`
onto live `Dao.Core.Kernel.{Observation,FiniteLog}`.
Strictly `#[]` zero-axiom (`Init` + `Dao.Core.Kernel.*` ONLY; zero Mathlib, zero `Lean`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `funext`, zero `.injEq`,
zero `sorry`, zero `native_decide`, zero `Becoming.*` imports).

## Contents
1. **A lookup table with a chosen fallback (`|V| = |A × B|`) fails on a held-out pair:**
   `holisticTableFitsTrainFailsNovel`, `holisticMemorizationFailsNovelPair`.
2. **Too-Narrow `FiberSplit` Aliasing Wall (`|V| < |A × B|`):**
   constructive pigeonhole (`pigeonholeNat`, `pigeonholeFin`),
   `narrowChannelForcesFiberSplit`, `narrowChannelRefutesDecoder`,
   `narrowChannel3x3BottleneckWitness` (directly instantiating `Observation.FiberSplit`).
3. **A given factorized channel (`V_A × V_B`) that is exact on a covering set is exact on all
   pairs:** L-shaped spanning cover (`starSpanningList`, `starSpanningListLength`,
   `starTrainSpanningCover`), `compositionalBottleneckZeroShotGeneralization`,
   `compositionalBottleneckUniqueDecoder`, `heterogeneousCompositionalAlignment`,
   `heterogeneous7x13Witness` (`d₁ = 7 ≠ d₂ = 13`).
4. **Misaligned Factorization & Finite-Cover Boundary (`验 ⊭`):**
   `misalignedFactorSplitFails`, `misaligned3x3Witness`, and
   `finiteCoverUndecidedOutsidePremise` (directly instantiating `FiniteLog.PrefixSplit`
   and `FiniteLog.splitPassesBad`).

## Honest Scope & `DE-30` Distinction
- **Proved here:** Constructive finite-domain theorems and explicit witnesses over discrete
  `ReferentialChannel`, `FactorizedChannel`, `SpanningCover`, and `HeterogeneousAgents`.
- **Not proved here:** The factorized form of the channel is a premise; nothing shows that a narrow
  channel leads to it, or that a language forms.
  Does NOT establish empirical correspondence to neural training dynamics,
  nor does passing any finite cover certify the factorized-world premise off-cover (`验 ⊭`).
-/

namespace Dao.Alignment.Theory.CompositionalBottleneck

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog

/-! ## 0. Constructive Zero-Axiom `Nat` Helpers -/

def natBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBeq a b

theorem natBeqRefl : ∀ a : Nat, natBeq a a = true
  | 0 => rfl
  | a + 1 => natBeqRefl a

theorem natBeqEq : ∀ a b : Nat, natBeq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (natBeqEq a b h)

theorem natBeqFalseNe : ∀ a b : Nat, natBeq a b = false → a ≠ b
  | 0, 0, h, _ => Bool.noConfusion h
  | 0, _ + 1, _, hEq => Nat.noConfusion hEq
  | _ + 1, 0, _, hEq => Nat.noConfusion hEq
  | a + 1, b + 1, h, hEq => natBeqFalseNe a b h (Nat.succ.inj hEq)

def natLtBool : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLtBool a b

theorem natLtBoolTrue : ∀ a b : Nat, natLtBool a b = true → a < b
  | 0, 0, h => False.elim (Bool.noConfusion h)
  | _ + 1, 0, h => False.elim (Bool.noConfusion h)
  | 0, _ + 1, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLtBoolTrue a b h)

theorem natLtBoolFalse : ∀ a b : Nat, natLtBool a b = false → b ≤ a
  | 0, 0, _ => Nat.zero_le 0
  | _ + 1, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => False.elim (Bool.noConfusion h)
  | a + 1, b + 1, h => Nat.succ_le_succ (natLtBoolFalse a b h)

theorem natLtBoolOfLt : ∀ a b : Nat, a < b → natLtBool a b = true
  | 0, 0, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => natLtBoolOfLt a b (Nat.lt_of_succ_lt_succ h)

theorem natLtBoolOfLe : ∀ a b : Nat, b ≤ a → natLtBool a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_lt_zero _ h)
  | a + 1, b + 1, h => natLtBoolOfLe a b (Nat.le_of_succ_le_succ h)

theorem subLtOfLtAdd : ∀ (a b c : Nat), a < b + c → c ≤ a → a - c < b
  | a, _, 0, h, _ => h
  | 0, _, _ + 1, _, hca => False.elim (Nat.not_lt_zero _ hca)
  | a + 1, b, c + 1, h, hca => by
    rw [Nat.succ_sub_succ]
    have hlt : a < b + c := Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h (Nat.add_assoc b c 1).symm)
    exact subLtOfLtAdd a b c hlt (Nat.le_of_succ_le_succ hca)

theorem appendLength {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => by
    change ys.length = 0 + ys.length
    exact (Nat.zero_add ys.length).symm
  | x :: xs, ys => by
    change (x :: (xs ++ ys)).length = (x :: xs).length + ys.length
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [appendLength xs ys, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

/-! ## 1. Core Referential Channel & Observational Definitions -/

structure ReferentialChannel (A B V : Type) where
  encode : A → B → V
  decode : V → A × B

def ExactOn {A B V : Type} (ch : ReferentialChannel A B V) (S : A → B → Prop) : Prop :=
  ∀ a b, S a b → ch.decode (ch.encode a b) = (a, b)

def ZeroShotExact {A B V : Type} (ch : ReferentialChannel A B V) : Prop :=
  ∀ a b, ch.decode (ch.encode a b) = (a, b)

structure FactorizedChannel (A B V_A V_B : Type) where
  encA : A → V_A
  encB : B → V_B
  decA : V_A → A
  decB : V_B → B

def FactorizedChannel.toReferential {A B V_A V_B : Type}
    (fc : FactorizedChannel A B V_A V_B) : ReferentialChannel A B (V_A × V_B) where
  encode a b := (fc.encA a, fc.encB b)
  decode msg := (fc.decA msg.1, fc.decB msg.2)

structure SpanningCover {A B : Type} (Train : A → B → Prop) : Prop where
  coverA : ∀ a : A, ∃ b : B, Train a b
  coverB : ∀ b : B, ∃ a : A, Train a b

/-! ## 2. A lookup table with a chosen fallback (`|V| = |A × B|`) -/

def pairIndex {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have h1 : a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt (a.val * n)
    have h2 : a.val * n + n = (a.val + 1) * n := (Nat.succ_mul a.val n).symm
    have h3 : (a.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n a.isLt
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) h3⟩

def flatToPairStep (m n x : Nat) (hx : x < (m + 1) * n)
    (recFn : (y : Nat) → y < m * n → Fin m × Fin n) :
    (b : Bool) → natLtBool x n = b → Fin (m + 1) × Fin n
  | true, h => (⟨0, Nat.zero_lt_succ m⟩, ⟨x, natLtBoolTrue x n h⟩)
  | false, h =>
    have hGe : n ≤ x := natLtBoolFalse x n h
    have hx' : x - n < m * n :=
      subLtOfLtAdd x (m * n) n (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) hGe
    let p := recFn (x - n) hx'
    (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2)

def flatToPair : (m n x : Nat) → x < m * n → Fin m × Fin n
  | 0, n, x, hx =>
    False.elim (Nat.not_lt_zero x (Nat.lt_of_lt_of_eq hx (Nat.zero_mul n)))
  | m + 1, n, x, hx =>
    flatToPairStep m n x hx (flatToPair m n) (natLtBool x n) rfl

theorem flatToPairStepTrueAux (m n x : Nat) (hx : x < (m + 1) * n)
    (recFn : (y : Nat) → y < m * n → Fin m × Fin n)
    (h : natLtBool x n = true) :
    ∀ (b : Bool) (hb : natLtBool x n = b),
      flatToPairStep m n x hx recFn b hb = (⟨0, Nat.zero_lt_succ m⟩, ⟨x, natLtBoolTrue x n h⟩)
  | true, _ => rfl
  | false, hb => False.elim (Bool.noConfusion (h.symm.trans hb))

theorem flatToPairStepFalseAux (m n x : Nat) (hx : x < (m + 1) * n)
    (recFn : (y : Nat) → y < m * n → Fin m × Fin n)
    (h : natLtBool x n = false) :
    ∀ (b : Bool) (hb : natLtBool x n = b),
      flatToPairStep m n x hx recFn b hb =
        let p := recFn (x - n) (subLtOfLtAdd x (m * n) n
          (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) (natLtBoolFalse x n h))
        (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2)
  | true, hb => False.elim (Bool.noConfusion (h.symm.trans hb))
  | false, _ => rfl

theorem flatToPairStepTrue (m n x : Nat) (hx : x < (m + 1) * n) (h : natLtBool x n = true) :
    flatToPair (m + 1) n x hx = (⟨0, Nat.zero_lt_succ m⟩, ⟨x, natLtBoolTrue x n h⟩) :=
  flatToPairStepTrueAux m n x hx (flatToPair m n) h (natLtBool x n) rfl

theorem flatToPairStepFalse (m n x : Nat) (hx : x < (m + 1) * n) (h : natLtBool x n = false) :
    flatToPair (m + 1) n x hx =
      let p := flatToPair m n (x - n) (subLtOfLtAdd x (m * n) n
        (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) (natLtBoolFalse x n h))
      (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2) :=
  flatToPairStepFalseAux m n x hx (flatToPair m n) h (natLtBool x n) rfl

theorem flatToPairCongr (m n x y : Nat) (hxy : x = y) (hx : x < m * n) (hy : y < m * n) :
    flatToPair m n x hx = flatToPair m n y hy := by
  subst hxy
  rfl

theorem flatToPairAtPairIndexAux :
    ∀ (m n aVal bVal : Nat) (ha : aVal < m) (hb : bVal < n) (hLt : aVal * n + bVal < m * n),
      flatToPair m n (aVal * n + bVal) hLt = (⟨aVal, ha⟩, ⟨bVal, hb⟩)
  | 0, _, _, _, ha, _, _ => False.elim (Nat.not_lt_zero _ ha)
  | m + 1, n, 0, bVal, _, hb, hLt => by
    have hSum : 0 * n + bVal = bVal := by rw [Nat.zero_mul, Nat.zero_add]
    have hTrue : natLtBool (0 * n + bVal) n = true := by
      rw [hSum]
      exact natLtBoolOfLt bVal n hb
    rw [flatToPairStepTrue m n (0 * n + bVal) hLt hTrue]
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · exact hSum
  | m + 1, n, aVal + 1, bVal, ha, hb, hLt => by
    have hGe : n ≤ (aVal + 1) * n + bVal := by
      rw [Nat.succ_mul, Nat.add_assoc]
      exact Nat.le_trans (Nat.le_add_right n bVal) (Nat.le_add_left (n + bVal) (aVal * n))
    have hFalse : natLtBool ((aVal + 1) * n + bVal) n = false := natLtBoolOfLe _ n hGe
    rw [flatToPairStepFalse m n ((aVal + 1) * n + bVal) hLt hFalse]
    have hSub : ((aVal + 1) * n + bVal) - n = aVal * n + bVal := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm n bVal, ← Nat.add_assoc]
      exact addSubCancel (aVal * n + bVal) n
    have hLt' : aVal * n + bVal < m * n := by
      have h1 : aVal * n + bVal < aVal * n + n := Nat.add_lt_add_left hb (aVal * n)
      have h2 : aVal * n + n = (aVal + 1) * n := (Nat.succ_mul aVal n).symm
      have h3 : (aVal + 1) * n ≤ m * n := Nat.mul_le_mul_right n (Nat.lt_of_succ_lt_succ ha)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) h3
    have hEqCall :=
      flatToPairCongr m n (((aVal + 1) * n + bVal) - n) (aVal * n + bVal) hSub
        (subLtOfLtAdd ((aVal + 1) * n + bVal) (m * n) n
          (Nat.lt_of_lt_of_eq hLt (Nat.succ_mul m n)) (natLtBoolFalse _ n hFalse))
        hLt'
    have hIH := flatToPairAtPairIndexAux m n aVal bVal (Nat.lt_of_succ_lt_succ ha) hb hLt'
    dsimp only
    rw [hEqCall, hIH]

theorem flatToPairPairIndex {m n : Nat} (a : Fin m) (b : Fin n) :
    flatToPair m n (pairIndex a b).val (pairIndex a b).isLt = (a, b) :=
  flatToPairAtPairIndexAux m n a.val b.val a.isLt b.isLt (pairIndex a b).isLt

theorem pairIndexFlatToPair :
    ∀ (m n x : Nat) (hx : x < m * n),
      pairIndex (flatToPair m n x hx).1 (flatToPair m n x hx).2 = ⟨x, hx⟩
  | 0, n, x, hx =>
    False.elim (Nat.not_lt_zero x (Nat.lt_of_lt_of_eq hx (Nat.zero_mul n)))
  | m + 1, n, x, hx => by
    cases h : natLtBool x n with
    | true =>
      rw [flatToPairStepTrue m n x hx h]
      apply Fin.ext
      change 0 * n + x = x
      rw [Nat.zero_mul, Nat.zero_add]
    | false =>
      rw [flatToPairStepFalse m n x hx h]
      have hGe : n ≤ x := natLtBoolFalse x n h
      have hx' : x - n < m * n :=
        subLtOfLtAdd x (m * n) n (Nat.lt_of_lt_of_eq hx (Nat.succ_mul m n)) hGe
      have hIH := pairIndexFlatToPair m n (x - n) hx'
      have hVal : (flatToPair m n (x - n) hx').1.val * n + (flatToPair m n (x - n) hx').2.val = x - n :=
        congrArg Fin.val hIH
      apply Fin.ext
      change ((flatToPair m n (x - n) hx').1.val + 1) * n + (flatToPair m n (x - n) hx').2.val = x
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm n _, ← Nat.add_assoc, hVal]
      exact subAddCancel hGe

def holisticDecode (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n)
    (v : Fin (m * n)) : Fin m × Fin n :=
  let p := flatToPair m n v.val v.isLt
  match inTrain p.1 p.2 with
  | true => p
  | false => fallback

def holisticChannel (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n) :
    ReferentialChannel (Fin m) (Fin n) (Fin (m * n)) where
  encode := pairIndex
  decode := holisticDecode m n inTrain fallback

theorem holisticDecodePairIndex (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n)
    (a : Fin m) (b : Fin n) :
    holisticDecode m n inTrain fallback (pairIndex a b) =
      match inTrain a b with
      | true => (a, b)
      | false => fallback := by
  unfold holisticDecode
  rw [flatToPairPairIndex a b]

/-- One constructed table: `holisticChannel` has `|V| = m * n` and decodes each code it was not
trained on to a chosen `fallback`. It fits every training pair and fails on a held-out pair
`(a₀, b₀)` when `fallback ≠ (a₀, b₀)`. Other decoders of a channel this wide are not covered. -/
theorem holisticTableFitsTrainFailsNovel
    (m n : Nat)
    (inTrain : Fin m → Fin n → Bool) (fallback : Fin m × Fin n)
    (a₀ : Fin m) (b₀ : Fin n)
    (hNovel : inTrain a₀ b₀ = false)
    (hDiff : fallback ≠ (a₀, b₀)) :
    ExactOn (holisticChannel m n inTrain fallback) (fun a b => inTrain a b = true) ∧
      ¬ ZeroShotExact (holisticChannel m n inTrain fallback) := by
  constructor
  · intro a b hTrain
    change holisticDecode m n inTrain fallback (pairIndex a b) = (a, b)
    rw [holisticDecodePairIndex m n, hTrain]
  · intro hZero
    have hAt := hZero a₀ b₀
    change holisticDecode m n inTrain fallback (pairIndex a₀ b₀) = (a₀, b₀) at hAt
    rw [holisticDecodePairIndex m n, hNovel] at hAt
    exact hDiff hAt

def mask3x3Novel22 (a b : Fin 3) : Bool :=
  !(natBeq a.val 2 && natBeq b.val 2)

theorem holisticMemorizationFailsNovelPair :
    ExactOn (holisticChannel 3 3 mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩))
        (fun a b => mask3x3Novel22 a b = true) ∧
      ¬ ZeroShotExact
        (holisticChannel 3 3 mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩)) := by
  apply holisticTableFitsTrainFailsNovel 3 3
    mask3x3Novel22 (⟨0, by decide⟩, ⟨0, by decide⟩) ⟨2, by decide⟩ ⟨2, by decide⟩
  · rfl
  · intro hEq
    have hVal : (0 : Nat) = 2 := congrArg (fun p => p.1.val) hEq
    cases hVal

/-! ## 3. Too-Narrow `FiberSplit` Aliasing Wall (`|V| < |A × B|`) -/

def findHitAux (f : Nat → Nat) (target : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    match findHitAux f target k with
    | some idx => some idx
    | none =>
      match natBeq (f k) target with
      | true => some k
      | false => none

theorem findHitAuxSpec (f : Nat → Nat) (target k : Nat) :
    ∀ idx : Nat, findHitAux f target k = some idx → idx < k ∧ f idx = target := by
  induction k with
  | zero =>
    intro idx h
    cases h
  | succ k ih =>
    intro idx h
    unfold findHitAux at h
    cases hPrev : findHitAux f target k with
    | some prev =>
      rw [hPrev] at h
      cases h
      have hp := ih idx hPrev
      exact ⟨Nat.lt_succ_of_lt hp.1, hp.2⟩
    | none =>
      rw [hPrev] at h
      cases hEq : natBeq (f k) target with
      | true =>
        rw [hEq] at h
        cases h
        exact ⟨Nat.lt_succ_self k, natBeqEq (f k) target hEq⟩
      | false =>
        rw [hEq] at h
        cases h

theorem findHitAuxNoneSpec (f : Nat → Nat) (target k : Nat) :
    findHitAux f target k = none → ∀ i, i < k → f i ≠ target := by
  induction k with
  | zero =>
    intro _ i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    intro h i hi
    unfold findHitAux at h
    cases hPrev : findHitAux f target k with
    | some prev =>
      rw [hPrev] at h
      cases h
    | none =>
      rw [hPrev] at h
      cases hEq : natBeq (f k) target with
      | true =>
        rw [hEq] at h
        cases h
      | false =>
        rw [hEq] at h
        cases Nat.lt_succ_iff_lt_or_eq.mp hi with
        | inl hlt => exact ih hPrev i hlt
        | inr heq =>
          subst heq
          exact natBeqFalseNe (f i) target hEq

/-- Constructive `Nat` pigeonhole (`0` axioms). -/
theorem pigeonholeNat :
    ∀ (l k : Nat) (f : Nat → Nat),
      l < k →
      (∀ i, i < k → f i < l) →
      ∃ x y : Nat, x < k ∧ y < k ∧ x ≠ y ∧ f x = f y
  | 0, k, f, hk, hBound => False.elim (Nat.not_lt_zero (f 0) (hBound 0 hk))
  | l + 1, k, f, hk, hBound => by
    have hkPos : 0 < k := Nat.lt_trans (Nat.zero_lt_succ l) hk
    let k1 := k - 1
    have hkSucc : k1 + 1 = k := subAddCancel hkPos
    have hlk1 : l < k1 := Nat.lt_of_succ_lt_succ (show l + 1 < k1 + 1 by rw [hkSucc]; exact hk)
    cases hFirst : findHitAux f l k with
    | none =>
      have hNoL := findHitAuxNoneSpec f l k hFirst
      have hBoundSmall : ∀ i, i < k1 → f i < l := fun i hi => by
        have hiK : i < k := by rw [← hkSucc]; exact Nat.lt_succ_of_lt hi
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hBound i hiK)) (hNoL i hiK)
      obtain ⟨x, y, hx, hy, hxy, hfeq⟩ := pigeonholeNat l k1 f hlk1 hBoundSmall
      exact ⟨x, y, by rw [← hkSucc]; exact Nat.lt_succ_of_lt hx,
        by rw [← hkSucc]; exact Nat.lt_succ_of_lt hy, hxy, hfeq⟩
    | some x0 =>
      have hx0Spec := findHitAuxSpec f l k x0 hFirst
      let swapIdx : Nat → Nat := fun i =>
        match natBeq i x0 with
        | true => k1
        | false => i
      have hSwapBound : ∀ i, i < k1 → swapIdx i < k := fun i hi => by
        dsimp [swapIdx]
        cases natBeq i x0 with
        | true => rw [← hkSucc]; exact Nat.lt_succ_self k1
        | false => rw [← hkSucc]; exact Nat.lt_succ_of_lt hi
      have hSwapInj : ∀ i j, i < k1 → j < k1 → swapIdx i = swapIdx j → i = j := by
        intro i j hi hj hEq
        dsimp [swapIdx] at hEq
        cases hi0 : natBeq i x0 <;> cases hj0 : natBeq j x0
        · rw [hi0, hj0] at hEq; exact hEq
        · rw [hi0, hj0] at hEq; exact False.elim (Nat.ne_of_lt hi hEq)
        · rw [hi0, hj0] at hEq; exact False.elim (Nat.ne_of_lt hj hEq.symm)
        · exact (natBeqEq i x0 hi0).trans (natBeqEq j x0 hj0).symm
      let g : Nat → Nat := fun i => f (swapIdx i)
      cases hSecond : findHitAux g l k1 with
      | some y0 =>
        have hy0Spec := findHitAuxSpec g l k1 y0 hSecond
        have hNeq : x0 ≠ swapIdx y0 := by
          intro hSame
          dsimp [swapIdx] at hSame
          cases hy0Eq : natBeq y0 x0 with
          | true =>
            rw [hy0Eq] at hSame
            dsimp only at hSame
            have hyVal : y0 = x0 := natBeqEq y0 x0 hy0Eq
            have hyLt : y0 < k1 := hy0Spec.1
            rw [← hSame, hyVal] at hyLt
            exact Nat.lt_irrefl x0 hyLt
          | false =>
            rw [hy0Eq] at hSame
            exact natBeqFalseNe y0 x0 hy0Eq hSame.symm
        exact ⟨x0, swapIdx y0, hx0Spec.1, hSwapBound y0 hy0Spec.1, hNeq,
          hx0Spec.2.trans hy0Spec.2.symm⟩
      | none =>
        have hNoSecond := findHitAuxNoneSpec g l k1 hSecond
        have hBoundSmall : ∀ i, i < k1 → g i < l := fun i hi =>
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hBound (swapIdx i) (hSwapBound i hi)))
            (hNoSecond i hi)
        obtain ⟨x, y, hx, hy, hxy, hgeq⟩ := pigeonholeNat l k1 g hlk1 hBoundSmall
        exact ⟨swapIdx x, swapIdx y, hSwapBound x hx, hSwapBound y hy,
          fun hSwEq => hxy (hSwapInj x y hx hy hSwEq), hgeq⟩

def finToNatStep {k l : Nat} (f : Fin k → Fin l) (i : Nat) : (b : Bool) → natLtBool i k = b → Nat
  | true, h => (f ⟨i, natLtBoolTrue i k h⟩).val
  | false, _ => 0

theorem finToNatStepTrueAux {k l : Nat} (f : Fin k → Fin l) (i : Nat) (hi : i < k)
    (hTrue : natLtBool i k = true) :
    ∀ (b : Bool) (hb : natLtBool i k = b), finToNatStep f i b hb = (f ⟨i, hi⟩).val
  | true, _ => rfl
  | false, hb => False.elim (Bool.noConfusion (hTrue.symm.trans hb))

theorem finToNatStepTrue {k l : Nat} (f : Fin k → Fin l) (i : Nat) (hi : i < k) :
    finToNatStep f i (natLtBool i k) rfl = (f ⟨i, hi⟩).val :=
  finToNatStepTrueAux f i hi (natLtBoolOfLt i k hi) (natLtBool i k) rfl

/-- Constructive pigeonhole for `Fin k → Fin l` when `l < k`. -/
theorem pigeonholeFin {k l : Nat} (f : Fin k → Fin l) (hlk : l < k) :
    ∃ x y : Fin k, x ≠ y ∧ f x = f y := by
  let fn : Nat → Nat := fun i => finToNatStep f i (natLtBool i k) rfl
  have hBound : ∀ i, i < k → fn i < l := by
    intro i hi
    dsimp [fn]
    rw [finToNatStepTrue f i hi]
    exact (f ⟨i, hi⟩).isLt
  obtain ⟨x, y, hx, hy, hxy, hfn⟩ := pigeonholeNat l k fn hlk hBound
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Fin.val h), ?_⟩
  dsimp [fn] at hfn
  rw [finToNatStepTrue f x hx, finToNatStepTrue f y hy] at hfn
  exact Fin.ext hfn

/-- **Too-Narrow `FiberSplit` Aliasing Wall (`narrowChannelForcesFiberSplit`):**
whenever `c < m * n`, every encoder `Fin m → Fin n → Fin c` induces an explicit
`Observation.FiberSplit` colliding two distinct attribute–object pairs onto the same symbol. -/
theorem narrowChannelForcesFiberSplit
    (m n c : Nat) (hc : c < m * n)
    (enc : Fin m → Fin n → Fin c) :
    ∃ p₁ p₂ : Fin m × Fin n, p₁ ≠ p₂ ∧ enc p₁.1 p₁.2 = enc p₂.1 p₂.2 ∧
      FiberSplit (fun p : Fin m × Fin n => enc p.1 p.2) (fun p => p = p₁) := by
  let flatEnc : Fin (m * n) → Fin c := fun idx =>
    let p := flatToPair m n idx.val idx.isLt
    enc p.1 p.2
  obtain ⟨x, y, hxy, hEq⟩ := pigeonholeFin flatEnc hc
  let p₁ := flatToPair m n x.val x.isLt
  let p₂ := flatToPair m n y.val y.isLt
  have hNe : p₁ ≠ p₂ := by
    intro hPairEq
    apply hxy
    have hL : pairIndex p₁.1 p₁.2 = x := pairIndexFlatToPair m n x.val x.isLt
    have hR : pairIndex p₂.1 p₂.2 = y := pairIndexFlatToPair m n y.val y.isLt
    rw [← hL, ← hR, hPairEq]
  exact ⟨p₁, p₂, hNe, hEq, ⟨p₁, p₂, hEq, rfl, fun h => hNe h.symm⟩⟩

theorem narrowChannelRefutesDecoder {A B V : Type}
    (enc : A → B → V) (p₁ p₂ : A × B)
    (hSplit : p₁ ≠ p₂ ∧ enc p₁.1 p₁.2 = enc p₂.1 p₂.2) :
    ∀ dec : V → A × B, ¬ ZeroShotExact ⟨enc, dec⟩ := by
  intro dec hZero
  have h1 := hZero p₁.1 p₁.2
  have h2 := hZero p₂.1 p₂.2
  change dec (enc p₁.1 p₁.2) = (p₁.1, p₁.2) at h1
  change dec (enc p₂.1 p₂.2) = (p₂.1, p₂.2) at h2
  rw [hSplit.2] at h1
  have hEq : p₁ = p₂ := by
    cases p₁
    cases p₂
    exact h1.symm.trans h2
  exact hSplit.1 hEq

theorem narrowChannel3x3BottleneckWitness
    (enc : Fin 3 → Fin 3 → Fin 4) (dec : Fin 4 → Fin 3 × Fin 3) :
    ¬ ZeroShotExact ⟨enc, dec⟩ := by
  obtain ⟨p₁, p₂, hNe, hEq, _⟩ := narrowChannelForcesFiberSplit 3 3 4 (by decide) enc
  exact narrowChannelRefutesDecoder enc p₁ p₂ ⟨hNe, hEq⟩ dec

/-! ## 4. Factorized channels and covering training sets (`V_A × V_B`) -/

def starRowAux (m n : Nat) (hm : 0 < m) : (k : Nat) → k ≤ n → List (Fin m × Fin n)
  | 0, _ => []
  | 1, _ => []
  | k + 1, hk =>
    (⟨0, hm⟩, ⟨k, hk⟩) :: starRowAux m n hm k (Nat.le_trans (Nat.le_succ k) hk)

theorem starRowAuxLength (m n : Nat) (hm : 0 < m) :
    ∀ (k : Nat) (hk : k ≤ n), (starRowAux m n hm k hk).length = k - 1
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => by
    change (starRowAux m n hm (k + 1) (Nat.le_trans (Nat.le_succ (k + 1)) hk)).length + 1 = (k + 2) - 1
    rw [starRowAuxLength m n hm (k + 1) _]
    rfl

def starColAux (m n : Nat) (hn : 0 < n) : (k : Nat) → k ≤ m → List (Fin m × Fin n)
  | 0, _ => []
  | k + 1, hk =>
    (⟨k, hk⟩, ⟨0, hn⟩) :: starColAux m n hn k (Nat.le_trans (Nat.le_succ k) hk)

theorem starColAuxLength (m n : Nat) (hn : 0 < n) :
    ∀ (k : Nat) (hk : k ≤ m), (starColAux m n hn k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    change (starColAux m n hn k (Nat.le_trans (Nat.le_succ k) hk)).length + 1 = k + 1
    rw [starColAuxLength m n hn k _]

def starSpanningList (m n : Nat) (hm : 0 < m) (hn : 0 < n) : List (Fin m × Fin n) :=
  starColAux m n hn m (Nat.le_refl m) ++ starRowAux m n hm n (Nat.le_refl n)

theorem starSpanningListLength (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (starSpanningList m n hm hn).length + 1 = m + n := by
  unfold starSpanningList
  rw [appendLength, starColAuxLength, starRowAuxLength, Nat.add_assoc, subAddCancel hn]

theorem starTrainSpanningCover (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    SpanningCover (fun a : Fin m => fun b : Fin n => b.val = 0 ∨ a.val = 0) where
  coverA _ := ⟨⟨0, hn⟩, Or.inl rfl⟩
  coverB _ := ⟨⟨0, hm⟩, Or.inr rfl⟩

/-- **Zero-Shot Compositional Generalization (`compositionalBottleneckZeroShotGeneralization`).**
If the channel is already factorized and the training pairs show every `a` and every `b` at least
once, being exact on the training pairs implies being exact on all pairs. -/
theorem compositionalBottleneckZeroShotGeneralization
    {A B V_A V_B : Type}
    (fc : FactorizedChannel A B V_A V_B)
    (Train : A → B → Prop)
    (hCover : SpanningCover Train)
    (hFit : ExactOn fc.toReferential Train) :
    ZeroShotExact fc.toReferential := by
  intro a b
  obtain ⟨b', hb'⟩ := hCover.coverA a
  obtain ⟨a', ha'⟩ := hCover.coverB b
  have h1 := hFit a b' hb'
  have h2 := hFit a' b ha'
  change (fc.decA (fc.encA a), fc.decB (fc.encB b')) = (a, b') at h1
  change (fc.decA (fc.encA a'), fc.decB (fc.encB b)) = (a', b) at h2
  have hDecA : fc.decA (fc.encA a) = a := congrArg Prod.fst h1
  have hDecB : fc.decB (fc.encB b) = b := congrArg Prod.snd h2
  change (fc.decA (fc.encA a), fc.decB (fc.encB b)) = (a, b)
  rw [hDecA, hDecB]

theorem compositionalBottleneckUniqueDecoder
    {A B V_A V_B : Type}
    (encA : A → V_A) (encB : B → V_B)
    (decA₁ decA₂ : V_A → A) (decB₁ decB₂ : V_B → B)
    (Train : A → B → Prop)
    (hCover : SpanningCover Train)
    (hSurjA : ∀ u : V_A, ∃ a : A, encA a = u)
    (hSurjB : ∀ v : V_B, ∃ b : B, encB b = v)
    (hFit₁ : ExactOn (FactorizedChannel.toReferential ⟨encA, encB, decA₁, decB₁⟩) Train)
    (hFit₂ : ExactOn (FactorizedChannel.toReferential ⟨encA, encB, decA₂, decB₂⟩) Train) :
    (∀ u : V_A, decA₁ u = decA₂ u) ∧ (∀ v : V_B, decB₁ v = decB₂ v) := by
  have hZ₁ := compositionalBottleneckZeroShotGeneralization
    ⟨encA, encB, decA₁, decB₁⟩ Train hCover hFit₁
  have hZ₂ := compositionalBottleneckZeroShotGeneralization
    ⟨encA, encB, decA₂, decB₂⟩ Train hCover hFit₂
  constructor
  · intro u
    obtain ⟨a, rfl⟩ := hSurjA u
    obtain ⟨b, _⟩ := hCover.coverA a
    exact (congrArg Prod.fst (hZ₁ a b)).trans (congrArg Prod.fst (hZ₂ a b)).symm
  · intro v
    obtain ⟨b, rfl⟩ := hSurjB v
    obtain ⟨a, _⟩ := hCover.coverB b
    exact (congrArg Prod.snd (hZ₁ a b)).trans (congrArg Prod.snd (hZ₂ a b)).symm

structure HeterogeneousAgents (A B Z₁ Z₂ V_A V_B : Type) where
  latent₁ : A → B → Z₁
  latent₂ : A → B → Z₂
  proj₁ : Z₁ → V_A × V_B
  proj₂ : Z₂ → V_A × V_B
  fc₁ : FactorizedChannel A B V_A V_B
  fc₂ : FactorizedChannel A B V_A V_B
  factored₁ : ∀ a b, proj₁ (latent₁ a b) = (fc₁.encA a, fc₁.encB b)
  factored₂ : ∀ a b, proj₂ (latent₂ a b) = (fc₂.encA a, fc₂.encB b)

structure HeterogeneousAlignmentAt {A B Z₁ Z₂ V_A V_B : Type}
    (ha : HeterogeneousAgents A B Z₁ Z₂ V_A V_B) (a : A) (b : B) : Prop where
  exact₁ : ha.fc₁.toReferential.decode (ha.proj₁ (ha.latent₁ a b)) = (a, b)
  exact₂ : ha.fc₂.toReferential.decode (ha.proj₂ (ha.latent₂ a b)) = (a, b)
  slotAAligned : ha.fc₁.decA (ha.proj₁ (ha.latent₁ a b)).1 =
    ha.fc₂.decA (ha.proj₂ (ha.latent₂ a b)).1
  slotBAligned : ha.fc₁.decB (ha.proj₁ (ha.latent₁ a b)).2 =
    ha.fc₂.decB (ha.proj₂ (ha.latent₂ a b)).2

theorem heterogeneousCompositionalAlignment
    {A B Z₁ Z₂ V_A V_B : Type}
    (ha : HeterogeneousAgents A B Z₁ Z₂ V_A V_B)
    (Train : A → B → Prop)
    (hCover : SpanningCover Train)
    (hFit₁ : ExactOn ha.fc₁.toReferential Train)
    (hFit₂ : ExactOn ha.fc₂.toReferential Train) :
    ∀ a b, HeterogeneousAlignmentAt ha a b := by
  have hZ₁ := compositionalBottleneckZeroShotGeneralization ha.fc₁ Train hCover hFit₁
  have hZ₂ := compositionalBottleneckZeroShotGeneralization ha.fc₂ Train hCover hFit₂
  intro a b
  have p1 : ha.fc₁.toReferential.decode (ha.proj₁ (ha.latent₁ a b)) = (a, b) := by
    rw [ha.factored₁ a b]; exact hZ₁ a b
  have p2 : ha.fc₂.toReferential.decode (ha.proj₂ (ha.latent₂ a b)) = (a, b) := by
    rw [ha.factored₂ a b]; exact hZ₂ a b
  exact ⟨p1, p2,
    (congrArg Prod.fst p1).trans (congrArg Prod.fst p2).symm,
    (congrArg Prod.snd p1).trans (congrArg Prod.snd p2).symm⟩

def shift1Fin4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨0, by decide⟩

def shift3Fin4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨3, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

def shift2Fin4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨0, by decide⟩
  | _ => ⟨1, by decide⟩

theorem shift3Shift1Fin4 (x : Fin 4) : shift3Fin4 (shift1Fin4 x) = x := by
  cases x with | mk v hv =>
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 =>
      exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))))

theorem shift2Shift2Fin4 (x : Fin 4) : shift2Fin4 (shift2Fin4 x) = x := by
  cases x with | mk v hv =>
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 =>
      exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))))

def heterog7x13 : HeterogeneousAgents (Fin 4) (Fin 4) (Fin 7 → Fin 4) (Fin 13 → Fin 4) (Fin 4) (Fin 4) where
  latent₁ a b i := match i.val with | 0 => a | 1 => b | _ => ⟨0, by decide⟩
  latent₂ a b i := match i.val with | 0 => b | 1 => a | _ => ⟨1, by decide⟩
  proj₁ z := (z ⟨0, by decide⟩, z ⟨1, by decide⟩)
  proj₂ z := (shift1Fin4 (z ⟨1, by decide⟩), shift2Fin4 (z ⟨0, by decide⟩))
  fc₁ := { encA := id, encB := id, decA := id, decB := id }
  fc₂ := { encA := shift1Fin4, encB := shift2Fin4, decA := shift3Fin4, decB := shift2Fin4 }
  factored₁ _ _ := rfl
  factored₂ _ _ := rfl

/-- Concrete heterogeneous latent-dimension witness (`d₁ = 7 ≠ d₂ = 13`). -/
theorem heterogeneous7x13Witness :
    (7 : Nat) ≠ 13 ∧ (∀ a b : Fin 4, HeterogeneousAlignmentAt heterog7x13 a b) := by
  refine ⟨by decide, ?_⟩
  have hCover := starTrainSpanningCover 4 4 (by decide) (by decide)
  exact heterogeneousCompositionalAlignment heterog7x13
    (fun a : Fin 4 => fun b : Fin 4 => b.val = 0 ∨ a.val = 0) hCover
    (fun _ _ _ => rfl)
    (fun a b _ => Prod.ext (shift3Shift1Fin4 a) (shift2Shift2Fin4 b))

/-! ## 5. Misaligned Factorization & Finite-Cover Boundary (`验 ⊭`) -/

theorem misalignedFactorSplitFails
    {A B V_A V_B : Type}
    (enc : A → B → V_A × V_B)
    (decA : V_A → A) (decB : V_B → B)
    (a₁ a₂ : A) (b₁ b₂ : B)
    (hNeqA : a₁ ≠ a₂)
    (hSlot1Alias : (enc a₁ b₁).1 = (enc a₂ b₂).1) :
    ¬ ZeroShotExact ⟨enc, fun msg => (decA msg.1, decB msg.2)⟩ := by
  intro hZero
  have h1 : decA (enc a₁ b₁).1 = a₁ := congrArg Prod.fst (hZero a₁ b₁)
  have h2 : decA (enc a₂ b₂).1 = a₂ := congrArg Prod.fst (hZero a₂ b₂)
  rw [hSlot1Alias] at h1
  exact hNeqA (h1.symm.trans h2)

def addMod3 (a b : Fin 3) : Fin 3 :=
  match a.val with
  | 0 => b
  | 1 =>
    match b.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ =>
    match b.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩

def misalignedEnc3x3 (a b : Fin 3) : Fin 3 × Fin 3 := (addMod3 a b, b)

theorem addMod3ZeroRight (a b : Fin 3) (hb : b.val = 0) : addMod3 a b = a := by
  have hb0 : b = ⟨0, by decide⟩ := Fin.ext hb
  rw [hb0]
  cases a with | mk av hav =>
    match av with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 =>
      exact False.elim (Nat.not_lt_zero n
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav))))

/-- Note (`DE-30`): `misaligned3x3Witness` covers `b.val = 0` only (it does not cover `B`
marginally), so it illustrates off-cover failure under that combined setup rather than isolating
factor misalignment alone. -/
theorem misaligned3x3Witness :
    ExactOn ⟨misalignedEnc3x3, fun msg => msg⟩ (fun a b : Fin 3 => a.val < 3 ∧ b.val = 0) ∧
      ¬ ZeroShotExact ⟨misalignedEnc3x3, fun msg => msg⟩ := by
  refine ⟨fun a b hab => Prod.ext (addMod3ZeroRight a b hab.2) rfl, ?_⟩
  exact misalignedFactorSplitFails misalignedEnc3x3 id id
    ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    (fun hEq => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val hEq)))
    rfl

def rivalOffCoverChannel
    {A B V : Type}
    (eqA : A → A → Bool) (eqB : B → B → Bool)
    (ch₀ : ReferentialChannel A B V)
    (a₀ a₁ : A) (b₀ b₁ : B) : ReferentialChannel A B V where
  encode a b :=
    match eqA a a₀ with
    | true =>
      match eqB b b₀ with
      | true => ch₀.encode a₁ b₁
      | false => ch₀.encode a b
    | false => ch₀.encode a b
  decode := ch₀.decode

/-- **Finite-Cover Undecidability Outside Premise (`finiteCoverUndecidedOutsidePremise`, `验 ⊭`):**
given any training mask `inTrain` holding out `(a₀, b₀)`, `rivalOffCoverChannel` agrees identically
with exact `ch₀` on every training pair while failing on `(a₀, b₀)`. Directly instantiates
`FiniteLog.PrefixSplit` and `FiniteLog.splitPassesBad` on the training-cover observation map, so
every sound training-cover alarm passes the non-generalizing rival channel silently. -/
theorem finiteCoverUndecidedOutsidePremise
    {A B V : Type}
    (eqA : A → A → Bool) (eqB : B → B → Bool)
    (hEqA : ∀ x y, eqA x y = true → x = y)
    (hEqB : ∀ x y, eqB x y = true → x = y)
    (hReflA : ∀ x, eqA x x = true)
    (hReflB : ∀ x, eqB x x = true)
    (ch₀ : ReferentialChannel A B V)
    (hExact₀ : ZeroShotExact ch₀)
    (inTrain : A → B → Bool)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (hNovel : inTrain a₀ b₀ = false)
    (hNeq : (a₁, b₁) ≠ (a₀, b₀)) :
    let ch₁ := rivalOffCoverChannel eqA eqB ch₀ a₀ a₁ b₀ b₁
    (∀ a b, inTrain a b = true →
      ch₁.encode a b = ch₀.encode a b ∧
      ch₁.decode (ch₁.encode a b) = (a, b)) ∧
    ¬ ZeroShotExact ch₁ ∧
    (∀ (Q : Type) (coverObs : Nat → ReferentialChannel A B V → Q),
      (∀ ch ch', (∀ a b, inTrain a b = true → ch.encode a b = ch'.encode a b ∧ ch.decode (ch.encode a b) = ch'.decode (ch'.encode a b)) →
        coverObs 0 ch = coverObs 0 ch') →
      PrefixSplit coverObs (fun _ => True) ZeroShotExact 0 ∧
      (∀ alarm : Q → Bool,
        SoundAlarm coverObs (fun _ => True) ZeroShotExact 0 alarm →
        ∃ bad, True ∧ ¬ ZeroShotExact bad ∧ alarm (coverObs 0 bad) = false)) := by
  let ch₁ := rivalOffCoverChannel eqA eqB ch₀ a₀ a₁ b₀ b₁
  have hAgree : ∀ a b, inTrain a b = true →
      ch₁.encode a b = ch₀.encode a b ∧ ch₁.decode (ch₁.encode a b) = (a, b) := by
    intro a b hTr
    cases hA : eqA a a₀ with
    | false =>
      have hEnc : ch₁.encode a b = ch₀.encode a b := by
        dsimp [ch₁, rivalOffCoverChannel]; rw [hA]
      exact ⟨hEnc, hEnc ▸ hExact₀ a b⟩
    | true =>
      cases hB : eqB b b₀ with
      | false =>
        have hEnc : ch₁.encode a b = ch₀.encode a b := by
          dsimp [ch₁, rivalOffCoverChannel]; rw [hA, hB]
        exact ⟨hEnc, hEnc ▸ hExact₀ a b⟩
      | true =>
        have ha : a = a₀ := hEqA a a₀ hA
        have hb : b = b₀ := hEqB b b₀ hB
        subst ha; subst hb
        rw [hTr] at hNovel
        cases hNovel
  have hFail : ¬ ZeroShotExact ch₁ := by
    intro hZero₁
    have hAt := hZero₁ a₀ b₀
    dsimp [ch₁, rivalOffCoverChannel] at hAt
    rw [hReflA a₀, hReflB b₀] at hAt
    dsimp only at hAt
    rw [hExact₀ a₁ b₁] at hAt
    exact hNeq hAt
  refine ⟨hAgree, hFail, fun Q coverObs hObsCongr => ?_⟩
  have hObsEq : coverObs 0 ch₀ = coverObs 0 ch₁ :=
    hObsCongr ch₀ ch₁ fun a b hTr =>
      let ⟨hEnc, hDec⟩ := hAgree a b hTr
      ⟨hEnc.symm, (hExact₀ a b).trans hDec.symm⟩
  have hSplit : PrefixSplit coverObs (fun _ => True) ZeroShotExact 0 :=
    ⟨ch₀, ch₁, trivial, trivial, hObsEq, hExact₀, hFail⟩
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

end Dao.Alignment.Theory.CompositionalBottleneck
