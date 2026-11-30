import Becoming.CoreHelpers
import Becoming.EndogenousHeadroomDP
import Becoming.Viability
import Becoming.OpenComposition
import Becoming.HandoffOptionEntry
import Becoming.PulseSiteCapDiscovery
import Becoming.DynamicSiteCapDiscovery
import Becoming.Significance
import Becoming.ProjectedLaws
import Becoming.HeldForReading
import Becoming.OpenedCorrection

/-!
# Generative Viability Core (`GenerativeViability.Core`)

Stage 2A formalization, 27 November 2026 on branch `feat/generative-viability-core-20261127`.
Zero Mathlib imports (`Init` + frozen `Becoming.*` only), zero authored axioms, zero `sorry`/`admit`,
zero `MARKET_WORDS` in declaration names.

Formalizes the L1 constructive variational cone:
`floor + V_O(b) + ifaceDraw(O) ≤ reserve`
across receipt-driven online refinement (`R`), endogenous boundary interior & optimality,
compositional witness pooling & shared-reserve gates (`⊗`), Board Rule 9 bridges
(`OpenComposition`, `HandoffOptionEntry`, `PulseSiteCapDiscovery`, `DynamicSiteCapDiscovery`,
`ProjectedLaws`, `HeldForReading`), the `not_entails` firewall from an inhabited statement (`Significance`),
and concrete `C1–C3` falsifier witnesses.
-/

namespace GenerativeViability

open Becoming
open Becoming.EndogenousHeadroomDP

/-! ## 1. Core Structures, Extended Order, Pairing, and Partition Refinement -/

structure Plant (X Act : Type) where
  next : X → Act → X
  stepDraw : X → Act → Nat
  renewal : X → Act → Nat
  infeasible : X → Act → Bool
  floor : Nat

def Plant.stepDebit {X Act : Type} (P : Plant X Act) (x : X) (a : Act) : ExtNat :=
  if P.infeasible x a then .inf else .fin (P.stepDraw x a)

structure Partition (X : Type) where
  obs : X → Nat
  boundarySize : Nat

structure Probe (X : Type) where
  read : X → Nat
  probeDraw : Nat

def extLt : ExtNat → ExtNat → Bool
  | .fin a, .fin b => Nat.blt a b
  | .fin _, .inf => true
  | .inf, _ => false

abbrev ExtLt (x y : ExtNat) : Prop := extLt x y = true

theorem extLt_fin_iff (a b : Nat) : ExtLt (.fin a) (.fin b) ↔ a < b :=
  CoreHelpers.natBlt_true_iff

theorem extLe_antisymm : ∀ {x y : ExtNat}, ExtLe x y → ExtLe y x → x = y
  | .fin a, .fin b, hab, hba =>
    congrArg ExtNat.fin (Nat.le_antisymm
      ((CoreHelpers.natBle_true_iff a b).mp hab)
      ((CoreHelpers.natBle_true_iff b a).mp hba))
  | .fin _, .inf, _, hba => Bool.noConfusion hba
  | .inf, .fin _, hab, _ => Bool.noConfusion hab
  | .inf, .inf, _, _ => rfl

theorem extLt_not_le : ∀ {x y : ExtNat}, ExtLt x y → ¬ ExtLe y x
  | .fin _, .fin _, hlt, hle =>
    Nat.not_lt_of_le ((CoreHelpers.natBle_true_iff _ _).mp hle) (CoreHelpers.natBlt_true_iff.mp hlt)
  | .fin _, .inf, _, hle => Bool.noConfusion hle
  | .inf, _, hlt, _ => Bool.noConfusion hlt

theorem extLt_of_lt_le : ∀ {x y z : ExtNat}, ExtLt x y → ExtLe y z → ExtLt x z
  | .fin _, .fin _, .fin _, hab, hbc =>
    CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_lt_of_le
      (CoreHelpers.natBlt_true_iff.mp hab) ((CoreHelpers.natBle_true_iff _ _).mp hbc))
  | .fin _, .fin _, .inf, _, _ => rfl
  | .fin _, .inf, .inf, _, _ => rfl
  | .fin _, .inf, .fin _, _, hbc => Bool.noConfusion hbc
  | .inf, _, _, hab, _ => Bool.noConfusion hab

theorem extLt_of_le_lt : ∀ {x y z : ExtNat}, ExtLe x y → ExtLt y z → ExtLt x z
  | .fin _, .fin _, .fin _, hab, hbc =>
    CoreHelpers.natBlt_true_iff.mpr (Nat.lt_of_le_of_lt
      ((CoreHelpers.natBle_true_iff _ _).mp hab) (CoreHelpers.natBlt_true_iff.mp hbc))
  | .fin _, .fin _, .inf, _, _ => rfl
  | .fin _, .inf, _, _, hbc => Bool.noConfusion hbc
  | .inf, .fin _, _, hab, _ => Bool.noConfusion hab
  | .inf, .inf, _, _, hbc => Bool.noConfusion hbc

theorem extLe_fin_zero : ∀ x : ExtNat, ExtLe (.fin 0) x
  | .fin n => (CoreHelpers.natBle_true_iff 0 n).mpr (Nat.zero_le n)
  | .inf => rfl

theorem extAdd_fin_zero_left : ∀ x : ExtNat, extAdd (.fin 0) x = x
  | .fin n => congrArg ExtNat.fin (Nat.zero_add n)
  | .inf => rfl

theorem extAdd_inf_left : ∀ x : ExtNat, extAdd .inf x = .inf
  | .fin _ => rfl
  | .inf => rfl

theorem extAdd_mono : ∀ {a₁ a₂ b₁ b₂ : ExtNat},
    ExtLe a₁ a₂ → ExtLe b₁ b₂ → ExtLe (extAdd a₁ b₁) (extAdd a₂ b₂)
  | .fin _, .fin _, .fin _, .fin _, ha, hb =>
    (CoreHelpers.natBle_true_iff _ _).mpr (Nat.add_le_add
      ((CoreHelpers.natBle_true_iff _ _).mp ha)
      ((CoreHelpers.natBle_true_iff _ _).mp hb))
  | .fin _, .fin _, .fin _, .inf, _, _ => rfl
  | .fin _, .inf, .fin _, _, _, _ => by rw [extAdd_inf_left]; exact rfl
  | .fin _, _, .inf, .inf, _, _ => by cases ‹ExtNat› <;> rfl
  | .fin _, .inf, .inf, .fin _, _, _ => by rw [extAdd_inf_left]; exact rfl
  | .fin _, .fin _, .inf, .fin _, _, hb => Bool.noConfusion hb
  | .inf, .fin _, _, _, ha, _ => Bool.noConfusion ha
  | .inf, .inf, _, _, _, _ => by rw [extAdd_inf_left, extAdd_inf_left]; exact rfl

theorem extLe_add_left (a : Nat) : ∀ x : ExtNat, ExtLe (.fin a) (extAdd (.fin a) x)
  | .fin b => (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_add_right a b)
  | .inf => rfl

theorem extLe_add_right (x : ExtNat) (b : Nat) : ExtLe x (extAdd x (.fin b)) := by
  cases x with
  | fin a => exact (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_add_right a b)
  | inf => exact extLe_refl .inf

theorem extAdd_assoc : ∀ x y z : ExtNat, extAdd (extAdd x y) z = extAdd x (extAdd y z)
  | .fin a, .fin b, .fin c => congrArg ExtNat.fin (Nat.add_assoc a b c)
  | .fin _, .fin _, .inf => rfl
  | .fin _, .inf, .fin _ => rfl
  | .fin _, .inf, .inf => rfl
  | .inf, y, z => by rw [extAdd_inf_left, extAdd_inf_left, extAdd_inf_left]

theorem extAdd_fin_lt_right (v : Nat) {a b : Nat} (hlt : a < b) :
    ExtLt (extAdd (.fin v) (.fin a)) (extAdd (.fin v) (.fin b)) :=
  CoreHelpers.natBlt_true_iff.mpr (Nat.add_lt_add_left hlt v)

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

theorem memNat_true_iff {x : Nat} : ∀ {l : List Nat}, memNat x l = true ↔ x ∈ l
  | [] => ⟨fun h => Bool.noConfusion h, fun m => absurd m ListTests.not_mem_nil⟩
  | y :: ys => by
    unfold memNat
    exact ListTests.or_true_iff.trans
      ⟨fun h => h.elim (fun e => (CoreHelpers.natBeq_true_iff.mp e) ▸ .head ys)
          (fun m => .tail y (memNat_true_iff.mp m)),
       fun m => (ListTests.mem_cons_iff.mp m).elim
          (fun e => .inl (CoreHelpers.natBeq_true_iff.mpr e))
          (fun m => .inr (memNat_true_iff.mpr m))⟩

theorem memNat_false_iff {x : Nat} {l : List Nat} : memNat x l = false ↔ ¬ x ∈ l :=
  ListTests.false_iff_not.trans ⟨fun n m => n (memNat_true_iff.mpr m), fun n e => n (memNat_true_iff.mp e)⟩

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if memNat x xs then dedupNat xs else x :: dedupNat xs

theorem mem_dedupNat_iff {a : Nat} : ∀ {l : List Nat}, a ∈ dedupNat l ↔ a ∈ l
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedupNat
    cases hm : memNat x xs with
    | true =>
      rw [if_pos rfl]
      exact mem_dedupNat_iff.trans ⟨fun m => .tail x m, fun m =>
        (ListTests.mem_cons_iff.mp m).elim (fun e => e ▸ memNat_true_iff.mp hm) id⟩
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact ListTests.mem_cons_iff.trans
        ⟨fun h => h.elim (fun e => e ▸ .head xs) (fun m => .tail x (mem_dedupNat_iff.mp m)),
         fun h => (ListTests.mem_cons_iff.mp h).elim .inl (fun m => .inr (mem_dedupNat_iff.mpr m))⟩

theorem distinct_dedupNat : ∀ l : List Nat, Distinct (dedupNat l)
  | [] => trivial
  | x :: xs => by
    unfold dedupNat
    cases hm : memNat x xs with
    | true => rw [if_pos rfl]; exact distinct_dedupNat xs
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact ⟨fun m => memNat_false_iff.mp hm (mem_dedupNat_iff.mp m), distinct_dedupNat xs⟩

theorem dedupNat_length_le : ∀ l : List Nat, (dedupNat l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold dedupNat
    cases memNat x xs with
    | true => rw [if_pos rfl]; exact Nat.le_trans (dedupNat_length_le xs) (Nat.le_succ _)
    | false => rw [if_neg (fun ht => Bool.noConfusion ht)]; exact Nat.succ_le_succ (dedupNat_length_le xs)

def classCount {X : Type} (xs : List X) (O : Partition X) : Nat :=
  (dedupNat (xs.map O.obs)).length

theorem classCount_le_length {X : Type} (xs : List X) (O : Partition X) :
    classCount xs O ≤ xs.length :=
  Nat.le_trans (dedupNat_length_le (xs.map O.obs)) (Nat.le_of_eq (length_map O.obs xs))

def tri (n : Nat) : Nat := (n * (n + 1)) / 2

theorem prod_succ_even : ∀ n : Nat, ∃ k : Nat, n * (n + 1) = k * 2
  | 0 => ⟨0, rfl⟩
  | n + 1 =>
    match prod_succ_even n with
    | ⟨k, hk⟩ => ⟨k + (n + 1), by
      have h1 : (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 := by
        rw [Nat.mul_comm (n + 1) (n + 2), Nat.succ_mul (n + 1) (n + 1),
            Nat.mul_comm (n + 1) (n + 1), Nat.succ_mul n (n + 1),
            Nat.add_assoc (n * (n + 1)) (n + 1) (n + 1), ← Naturals.two_mul (n + 1),
            Nat.mul_comm 2 (n + 1)]
      rw [h1, hk, ← add_mul_split k (n + 1) 2]⟩

theorem tri_twice (n : Nat) : tri n * 2 = n * (n + 1) := by
  obtain ⟨k, hk⟩ := prod_succ_even n
  unfold tri
  rw [hk, ← Nat.add_zero (k * 2), CoreHelpers.div_mul_add_rem (by decide) (by decide) k, Nat.add_zero]

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n + 1 := by
  have h1 : tri (n + 1) * 2 = (tri n + n + 1) * 2 := by
    rw [tri_twice (n + 1)]
    have h2 : (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 := by
      rw [Nat.mul_comm (n + 1) (n + 2), Nat.succ_mul (n + 1) (n + 1),
          Nat.mul_comm (n + 1) (n + 1), Nat.succ_mul n (n + 1),
          Nat.add_assoc (n * (n + 1)) (n + 1) (n + 1), ← Naturals.two_mul (n + 1),
          Nat.mul_comm 2 (n + 1)]
    rw [h2, ← tri_twice n, add_mul_split n 1 2, Nat.one_mul, ← Nat.add_assoc (tri n * 2) (n * 2) 2,
        ← add_mul_split (tri n) n 2, ← Nat.one_mul 2, ← add_mul_split (tri n + n) 1 2]
  have h3 : tri (n + 1) * 2 / 2 = (tri n + n + 1) * 2 / 2 := congrArg (· / 2) h1
  rwa [← Nat.add_zero (tri (n + 1) * 2),
       ← Nat.add_zero ((tri n + n + 1) * 2),
       CoreHelpers.div_mul_add_rem (by decide) (by decide),
       CoreHelpers.div_mul_add_rem (by decide) (by decide)] at h3

theorem tri_mono : ∀ {m n : Nat}, m ≤ n → tri m ≤ tri n
  | _, _, .refl => Nat.le_refl _
  | _, _ + 1, .step h =>
    Nat.le_trans (tri_mono h) (by rw [tri_succ]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

def pairCode (a b : Nat) : Nat := ((a + b) * (a + b + 1)) / 2 + b

theorem pairCode_lt_of_sum_lt {a₁ b₁ a₂ b₂ : Nat} (hlt : a₁ + b₁ < a₂ + b₂) :
    pairCode a₁ b₁ < pairCode a₂ b₂ := by
  change tri (a₁ + b₁) + b₁ < tri (a₂ + b₂) + b₂
  have h1 : tri (a₁ + b₁) + b₁ < tri (a₁ + b₁ + 1) := by
    rw [tri_succ, Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left b₁ a₁) _) (Nat.lt_succ_self _)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (tri_mono hlt) (Nat.le_add_right _ _))

theorem pairCode_inj {a₁ b₁ a₂ b₂ : Nat} (heq : pairCode a₁ b₁ = pairCode a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hSum : a₁ + b₁ = a₂ + b₂ := by
    cases Nat.lt_trichotomy (a₁ + b₁) (a₂ + b₂) with
    | inl hlt => exact absurd heq (Naturals.ne_of_lt (pairCode_lt_of_sum_lt hlt))
    | inr hge =>
      cases hge with
      | inl hEq => exact hEq
      | inr hgt => exact absurd heq.symm (Naturals.ne_of_lt (pairCode_lt_of_sum_lt hgt))
  have hb : b₁ = b₂ := by
    have hTri : tri (a₁ + b₁) + b₁ = tri (a₁ + b₁) + b₂ := by
      change tri (a₁ + b₁) + b₁ = tri (a₂ + b₂) + b₂ at heq
      rwa [← hSum] at heq
    exact Naturals.add_left_cancel hTri
  subst hb
  exact ⟨add_right_cancel b₁ hSum, rfl⟩

def splitBy {X : Type} (O : Partition X) (p : Probe X) : Partition X :=
  ⟨fun y => pairCode (O.obs y) (p.read y), O.boundarySize + 1⟩

def Refines {X : Type} (xs : List X) (O' O : Partition X) : Prop :=
  ∀ x, x ∈ xs → ∀ y, y ∈ xs → O'.obs x = O'.obs y → O.obs x = O.obs y

def prodOnt {X : Type} (O₁ O₂ : Partition X) : Partition X :=
  ⟨fun y => pairCode (O₁.obs y) (O₂.obs y), O₁.boundarySize + O₂.boundarySize⟩

theorem splitBy_refines {X : Type} (xs : List X) (O : Partition X) (p : Probe X) :
    Refines xs (splitBy O p) O :=
  fun _ _ _ _ h => (pairCode_inj h).1

theorem prodOnt_refines_left {X : Type} (xs : List X) (O₁ O₂ : Partition X) :
    Refines xs (prodOnt O₁ O₂) O₁ :=
  fun _ _ _ _ h => (pairCode_inj h).1

theorem prodOnt_refines_right {X : Type} (xs : List X) (O₁ O₂ : Partition X) :
    Refines xs (prodOnt O₁ O₂) O₂ :=
  fun _ _ _ _ h => (pairCode_inj h).2

def hasSplitWitness {X : Type} (xs : List X) (O O' : Partition X) : Bool :=
  xs.any (fun x => xs.any (fun y => Nat.beq (O.obs x) (O.obs y) && !(Nat.beq (O'.obs x) (O'.obs y))))

theorem hasSplitWitness_false_refines {X : Type} {xs : List X} {O O' : Partition X}
    (hFalse : hasSplitWitness xs O O' = false) : Refines xs O O' := by
  intro x hx y hy hEq
  cases hTry : Nat.beq (O'.obs x) (O'.obs y) with
  | true => exact CoreHelpers.natBeq_true_iff.mp hTry
  | false =>
    have hMem : hasSplitWitness xs O O' = true :=
      ListTests.any_true_iff.mpr ⟨x, hx, ListTests.any_true_iff.mpr ⟨y, hy,
        ListTests.and_true_iff.mpr ⟨CoreHelpers.natBeq_true_iff.mpr hEq,
          ListTests.not_true_iff.mpr hTry⟩⟩⟩
    exact Bool.noConfusion (hMem.symm.trans hFalse)

theorem hasSplitWitness_true_exists {X : Type} {xs : List X} {O O' : Partition X}
    (hTrue : hasSplitWitness xs O O' = true) :
    ∃ x, x ∈ xs ∧ ∃ y, y ∈ xs ∧ O.obs x = O.obs y ∧ O'.obs x ≠ O'.obs y := by
  obtain ⟨x, hx, hyEx⟩ := ListTests.any_true_iff.mp hTrue
  obtain ⟨y, hy, hBoth⟩ := ListTests.any_true_iff.mp hyEx
  obtain ⟨hEqB, hNeB⟩ := ListTests.and_true_iff.mp hBoth
  exact ⟨x, hx, y, hy, CoreHelpers.natBeq_true_iff.mp hEqB,
    fun hEq' => Bool.noConfusion ((CoreHelpers.natBeq_true_iff.mpr hEq').symm.trans
      (ListTests.not_true_iff.mp hNeB))⟩

theorem classCount_le_of_refines {X : Type} {xs : List X} {O' O : Partition X}
    (hRef : Refines xs O' O) : classCount xs O ≤ classCount xs O' := by
  refine length_le_of_matched (S := fun b c => ∃ x, x ∈ xs ∧ O.obs x = b ∧ O'.obs x = c)
    (distinct_dedupNat _) ?_ ?_
  · intro b hb
    obtain ⟨x, hx, hbx⟩ := preimage_of_mem_map (mem_dedupNat_iff.mp hb)
    exact ⟨O'.obs x, mem_dedupNat_iff.mpr (ListTests.mem_map_of hx), x, hx, hbx, rfl⟩
  · intro b₁ b₂ c _ _ ⟨x₁, _, hb₁, hc₁⟩ ⟨x₂, _, hb₂, hc₂⟩
    rw [← hb₁, ← hb₂]
    exact hRef x₁ ‹_› x₂ ‹_› (hc₁.trans hc₂.symm)

theorem length_filter_erase_lt :
    ∀ {l : List Nat} {c : Nat}, c ∈ l →
      (l.filter (fun d => !(Nat.beq d c))).length + 1 ≤ l.length
  | [], _, hc => absurd hc ListTests.not_mem_nil
  | a :: as, c, hc => by
    show (match !(Nat.beq a c) with | true => a :: as.filter _ | false => as.filter _).length + 1 ≤
      as.length + 1
    cases hB : Nat.beq a c with
    | true =>
      show (as.filter _).length + 1 ≤ as.length + 1
      have hSub : ∀ l' : List Nat, (l'.filter (fun d => !(Nat.beq d c))).length ≤ l'.length := by
        intro l'
        induction l' with
        | nil => exact Nat.le_refl 0
        | cons b bs ihb =>
          show (match !(Nat.beq b c) with | true => b :: bs.filter _ | false => bs.filter _).length ≤
            bs.length + 1
          cases Nat.beq b c with
          | true => exact Nat.le_trans ihb (Nat.le_succ _)
          | false => exact Nat.succ_le_succ ihb
      exact Nat.succ_le_succ (hSub as)
    | false =>
      have hcAs : c ∈ as := (ListTests.mem_cons_iff.mp hc).elim
        (fun e => absurd (CoreHelpers.natBeq_true_iff.mpr e.symm) (by rw [hB]; decide)) id
      exact Nat.succ_le_succ (length_filter_erase_lt hcAs)

theorem classCount_lt_of_refines_split {X : Type} {xs : List X} {O' O : Partition X}
    (hRef : Refines xs O' O) {x₁ x₂ : X} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs)
    (hSame : O.obs x₁ = O.obs x₂) (hDiff : O'.obs x₁ ≠ O'.obs x₂) :
    classCount xs O < classCount xs O' := by
  let l₀ := dedupNat (xs.map O.obs)
  let l₁ := dedupNat (xs.map O'.obs)
  let c₂ := O'.obs x₂
  let l₁' := l₁.filter (fun c => !(Nat.beq c c₂))
  have hc₂Mem : c₂ ∈ l₁ := mem_dedupNat_iff.mpr (ListTests.mem_map_of hx₂)
  have hLe : l₀.length ≤ l₁'.length := by
    refine length_le_of_matched (S := fun b c => ∃ x, x ∈ xs ∧ O.obs x = b ∧ O'.obs x = c)
      (distinct_dedupNat _) ?_ ?_
    · intro b hb
      obtain ⟨x, hx, hbx⟩ := preimage_of_mem_map (mem_dedupNat_iff.mp hb)
      cases hBc : Nat.beq (O'.obs x) c₂ with
      | false =>
        refine ⟨O'.obs x, ListTests.mem_filter_iff.mpr
          ⟨mem_dedupNat_iff.mpr (ListTests.mem_map_of hx), ListTests.not_true_iff.mpr hBc⟩,
          x, hx, hbx, rfl⟩
      | true =>
        have hEqC : O'.obs x = c₂ := CoreHelpers.natBeq_true_iff.mp hBc
        have hEqO : b = O.obs x₁ := by rw [← hbx, hRef x hx x₂ hx₂ hEqC, ← hSame]
        refine ⟨O'.obs x₁, ListTests.mem_filter_iff.mpr
          ⟨mem_dedupNat_iff.mpr (ListTests.mem_map_of hx₁), ListTests.not_true_iff.mpr ?_⟩,
          x₁, hx₁, hEqO.symm, rfl⟩
        cases hB1 : Nat.beq (O'.obs x₁) c₂ with
        | false => rfl
        | true => exact absurd (CoreHelpers.natBeq_true_iff.mp hB1) hDiff
    · intro b₁ b₂ c _ _ ⟨y₁, hy₁, hb₁, hc₁⟩ ⟨y₂, hy₂, hb₂, hc₂⟩
      rw [← hb₁, ← hb₂]
      exact hRef y₁ hy₁ y₂ hy₂ (hc₁.trans hc₂.symm)
  exact Nat.lt_of_le_of_lt hLe (length_filter_erase_lt hc₂Mem)

theorem refines_of_classCount_eq {X : Type} {xs : List X} {O' O : Partition X}
    (hRef : Refines xs O' O) (hEq : classCount xs O' ≤ classCount xs O) : Refines xs O O' := by
  cases hW : hasSplitWitness xs O O' with
  | false => exact hasSplitWitness_false_refines hW
  | true =>
    obtain ⟨x₁, hx₁, x₂, hx₂, hSame, hDiff⟩ := hasSplitWitness_true_exists hW
    exact absurd (classCount_lt_of_refines_split hRef hx₁ hx₂ hSame hDiff) (Nat.not_lt_of_le hEq)

/-! ## 2. Fibers, `fiberHeadroom` (`V0`), `totalBurden`, and Monotonicity -/

def fiber {X : Type} (xs : List X) (O : Partition X) (b : Nat) : List X :=
  xs.filter (fun y => Nat.beq (O.obs y) b)

theorem mem_fiber_iff {X : Type} {xs : List X} {O : Partition X} {b : Nat} {y : X} :
    y ∈ fiber xs O b ↔ y ∈ xs ∧ O.obs y = b :=
  ListTests.mem_filter_iff.trans
    ⟨fun ⟨hy, hb⟩ => ⟨hy, CoreHelpers.natBeq_true_iff.mp hb⟩,
     fun ⟨hy, hb⟩ => ⟨hy, CoreHelpers.natBeq_true_iff.mpr hb⟩⟩

def fiberBelief {X : Type} (O : Partition X) (b : Nat) (x : X) : Option Nat :=
  if Nat.beq (O.obs x) b then some 0 else none

def fiberHeadroom {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (O : Partition X) (b : Nat) : ExtNat :=
  V0 acts xs (fun a x => stepDebit x a) (fiberBelief O b)

def totalBurden {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (O : Partition X) (b : Nat) : ExtNat :=
  extAdd (fiberHeadroom xs acts stepDebit O b) (.fin (ifaceDraw O))

def worstTotalBurden {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (O : Partition X) : ExtNat :=
  foldExtMax xs (fun x => totalBurden xs acts stepDebit ifaceDraw O (O.obs x))

def FiberViable {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (resMap : X → Nat) (O : Partition X) (b : Nat) : Prop :=
  ∃ a, a ∈ acts ∧ ∀ y, y ∈ fiber xs O b →
    P.infeasible y a = false ∧ P.floor + P.stepDraw y a + ifaceDraw O ≤ resMap y

theorem remedyDraw_fiberBelief_eq_foldExtMax_fiber {X Act : Type}
    (xs : List X) (stepDebit : X → Act → ExtNat) (O : Partition X) (b : Nat) (a : Act) :
    remedyDraw xs (fun act x => stepDebit x act) a (fiberBelief O b) =
      foldExtMax (fiber xs O b) (fun y => stepDebit y a) := by
  apply extLe_antisymm
  · refine foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy => ?_
    dsimp only [stateRemDraw, fiberBelief]
    cases hEq : Nat.beq (O.obs y) b with
    | false => exact fin_zero_le_foldExtMax _ _
    | true =>
      show ExtLe (extAdd (.fin 0) (stepDebit y a)) (foldExtMax (fiber xs O b) (fun y => stepDebit y a))
      rw [extAdd_fin_zero_left]
      exact le_foldExtMax_of_mem (f := fun y => stepDebit y a)
        (mem_fiber_iff.mpr ⟨hy, CoreHelpers.natBeq_true_iff.mp hEq⟩)
  · refine foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy => ?_
    obtain ⟨hyXs, hyB⟩ := mem_fiber_iff.mp hy
    have hEq : stateRemDraw (fun act x => stepDebit x act) a (fiberBelief O b) y = stepDebit y a := by
      dsimp only [stateRemDraw, fiberBelief]
      rw [CoreHelpers.natBeq_true_iff.mpr hyB]
      exact extAdd_fin_zero_left (stepDebit y a)
    rw [← hEq]
    exact le_foldExtMax_of_mem (f := stateRemDraw (fun act x => stepDebit x act) a (fiberBelief O b)) hyXs

theorem fiberHeadroom_eq_foldExtMin {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat) (O : Partition X) (b : Nat) :
    fiberHeadroom xs acts stepDebit O b =
      foldExtMin acts (fun a => foldExtMax (fiber xs O b) (fun y => stepDebit y a)) := by
  induction acts with
  | nil => rfl
  | cons a rest ih =>
    unfold fiberHeadroom V0
    dsimp only [foldExtMin]
    change extMin (remedyDraw xs (fun act x => stepDebit x act) a (fiberBelief O b))
      (fiberHeadroom xs rest stepDebit O b) =
      extMin (foldExtMax (fiber xs O b) (fun y => stepDebit y a))
        (foldExtMin rest (fun act => foldExtMax (fiber xs O b) (fun y => stepDebit y act)))
    rw [remedyDraw_fiberBelief_eq_foldExtMax_fiber, ih]

theorem foldExtMin_mono_on {α : Type} {f g : α → ExtNat} :
    ∀ {l : List α}, (∀ a, a ∈ l → ExtLe (f a) (g a)) →
      ExtLe (foldExtMin l f) (foldExtMin l g)
  | [], _ => extLe_refl .inf
  | a :: rest, hle =>
    extMin_le_iff.mpr (by
      cases hCmp : extLe (g a) (foldExtMin rest g) with
      | true =>
        exact .inl (extLe_trans (hle a (.head _)) (by
          show ExtLe (g a) (extMin (g a) (foldExtMin rest g))
          unfold extMin; rw [hCmp]; exact extLe_refl _))
      | false =>
        exact .inr (extLe_trans (foldExtMin_mono_on (fun x mx => hle x (.tail a mx))) (by
          show ExtLe (foldExtMin rest g) (extMin (g a) (foldExtMin rest g))
          unfold extMin; rw [hCmp]; exact extLe_refl _)))

theorem fiberHeadroom_mono_of_subset {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    {O O' : Partition X} {b' b : Nat}
    (hSub : ∀ y, y ∈ fiber xs O' b' → y ∈ fiber xs O b) :
    ExtLe (fiberHeadroom xs acts stepDebit O' b')
          (fiberHeadroom xs acts stepDebit O b) := by
  rw [fiberHeadroom_eq_foldExtMin, fiberHeadroom_eq_foldExtMin]
  refine foldExtMin_mono_on fun a _ =>
    foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy =>
      le_foldExtMax_of_mem (f := fun y => stepDebit y a) (hSub y hy)

theorem fiberHeadroom_mono_of_refines {X Act : Type}
    (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (O O' : Partition X)
    (hRef : Refines xs O' O) (x : X) (hx : x ∈ xs) :
    ExtLe (fiberHeadroom xs acts stepDebit O' (O'.obs x))
          (fiberHeadroom xs acts stepDebit O (O.obs x)) :=
  fiberHeadroom_mono_of_subset xs acts stepDebit fun y hy =>
    let ⟨hyXs, hyEq⟩ := mem_fiber_iff.mp hy
    mem_fiber_iff.mpr ⟨hyXs, hRef y hyXs x hx hyEq⟩

theorem noise_split_weakly_worsens_and_strict_of_fin {X Act : Type}
    (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (O O' : Partition X) (hRef : Refines xs O' O)
    (hNoise : ∀ x, x ∈ xs → ∀ y, y ∈ xs → O.obs x = O.obs y → ∀ a, a ∈ acts → stepDebit x a = stepDebit y a)
    (hIface : ifaceDraw O ≤ ifaceDraw O') (x : X) (hx : x ∈ xs) :
    ExtLe (totalBurden xs acts stepDebit ifaceDraw O (O.obs x))
          (totalBurden xs acts stepDebit ifaceDraw O' (O'.obs x)) ∧
    (∀ v : Nat, fiberHeadroom xs acts stepDebit O (O.obs x) = .fin v →
      ifaceDraw O < ifaceDraw O' →
      ExtLt (totalBurden xs acts stepDebit ifaceDraw O (O.obs x))
            (totalBurden xs acts stepDebit ifaceDraw O' (O'.obs x))) := by
  have hHeadLe : ExtLe (fiberHeadroom xs acts stepDebit O (O.obs x))
      (fiberHeadroom xs acts stepDebit O' (O'.obs x)) := by
    rw [fiberHeadroom_eq_foldExtMin, fiberHeadroom_eq_foldExtMin]
    refine foldExtMin_mono_on fun a ha =>
      foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy => ?_
    obtain ⟨hyXs, hyEq⟩ := mem_fiber_iff.mp hy
    rw [hNoise y hyXs x hx hyEq a ha]
    exact le_foldExtMax_of_mem (f := fun y => stepDebit y a) (mem_fiber_iff.mpr ⟨hx, rfl⟩)
  have hHeadEq : fiberHeadroom xs acts stepDebit O' (O'.obs x) =
      fiberHeadroom xs acts stepDebit O (O.obs x) :=
    extLe_antisymm (fiberHeadroom_mono_of_refines xs acts stepDebit O O' hRef x hx) hHeadLe
  refine ⟨?_, ?_⟩
  · unfold totalBurden
    rw [hHeadEq]
    exact extAdd_mono (extLe_refl _) ((CoreHelpers.natBle_true_iff _ _).mpr hIface)
  · intro v hv hLt
    unfold totalBurden
    rw [hHeadEq, hv]
    exact extAdd_fin_lt_right v hLt

/-! ## 3. Receipt-Driven Online Refinement `R` & Inductive Floor Safety -/

def probeDebitOf {X : Type} : Option (Nat × Probe X) → Nat
  | none => 0
  | some (_, p) => p.probeDraw

def stepReserve (res d renew : Nat) : Nat := (res - d) + renew

structure ReceiptEntry where
  obsClass : Nat
  obsRes : Nat
  probeRead : Option (Nat × Nat)

abbrev ReceiptHistory := List ReceiptEntry

def latestObsClass : ReceiptHistory → Nat
  | [] => 0
  | e :: _ => e.obsClass

def resLB : ReceiptHistory → Nat
  | [] => 0
  | e :: _ => e.obsRes

structure ClosedState (X : Type) where
  x : X
  res : Nat
  O : Partition X
  hist : ReceiptHistory
  splitsTaken : Nat

def initClosedState {X : Type} (O₀ : Partition X) (x₀ : X) (res₀ : Nat) : ClosedState X :=
  ⟨x₀, res₀, O₀, [⟨O₀.obs x₀, res₀, none⟩], 0⟩

def compatible {X : Type} (xs : List X) (O : Partition X) (hist : ReceiptHistory) : List X :=
  fiber xs O (latestObsClass hist)

def RefineAdmissible {X Act : Type} (dom : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (O : Partition X) (resBound : Nat) (p : Probe X) : Prop :=
  classCount dom O < classCount dom (splitBy O p) ∧
  ExtLt (worstTotalBurden dom acts stepDebit ifaceDraw (splitBy O p))
        (worstTotalBurden dom acts stepDebit ifaceDraw O) ∧
  ExtLe (extAdd (.fin (floor + p.probeDraw))
                (worstTotalBurden dom acts stepDebit ifaceDraw (splitBy O p)))
        (.fin resBound)

def refineAdmissibleBool {X Act : Type} (dom : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (O : Partition X) (resBound : Nat) (p : Probe X) : Bool :=
  Nat.blt (classCount dom O) (classCount dom (splitBy O p)) &&
  extLt (worstTotalBurden dom acts stepDebit ifaceDraw (splitBy O p))
        (worstTotalBurden dom acts stepDebit ifaceDraw O) &&
  extLe (extAdd (.fin (floor + p.probeDraw))
                (worstTotalBurden dom acts stepDebit ifaceDraw (splitBy O p)))
        (.fin resBound)

theorem refineAdmissibleBool_true_iff {X Act : Type} (dom : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (O : Partition X) (resBound : Nat) (p : Probe X) :
    refineAdmissibleBool dom acts stepDebit ifaceDraw floor O resBound p = true ↔
      RefineAdmissible dom acts stepDebit ifaceDraw floor O resBound p := by
  unfold refineAdmissibleBool RefineAdmissible
  refine ListTests.and_true_iff.trans ?_
  refine ⟨fun ⟨h12, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := ListTests.and_true_iff.mp h12
    exact ⟨CoreHelpers.natBlt_true_iff.mp h1, h2, h3⟩
  · exact ⟨ListTests.and_true_iff.mpr ⟨CoreHelpers.natBlt_true_iff.mpr h1, h2⟩, h3⟩

def selectProbeAux {X Act : Type} (dom : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (O : Partition X) (resBound : Nat) :
    Nat → List (Probe X) → Option (Nat × Probe X)
  | _, [] => none
  | idx, p :: ps =>
    if refineAdmissibleBool dom acts stepDebit ifaceDraw floor O resBound p then
      some (idx, p)
    else
      selectProbeAux dom acts stepDebit ifaceDraw floor O resBound (idx + 1) ps

def selectProbe {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (O : Partition X) (probes : List (Probe X))
    (hist : ReceiptHistory) : Option (Nat × Probe X) :=
  selectProbeAux (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) 0 probes

theorem selectProbeAux_some {X Act : Type} (dom : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (O : Partition X) (resBound : Nat) :
    ∀ (idx : Nat) (probes : List (Probe X)) {k : Nat} {p : Probe X},
      selectProbeAux dom acts stepDebit ifaceDraw floor O resBound idx probes = some (k, p) →
      p ∈ probes ∧ RefineAdmissible dom acts stepDebit ifaceDraw floor O resBound p
  | _, [], _, _, h => nomatch h
  | idx, q :: qs, k, p, h => by
    unfold selectProbeAux at h
    cases hB : refineAdmissibleBool dom acts stepDebit ifaceDraw floor O resBound q with
    | true =>
      rw [hB, if_pos rfl] at h
      have hEq : (idx, q) = (k, p) := Option.some.inj h
      have hq : q = p := congrArg Prod.snd hEq
      subst hq
      exact ⟨.head _, (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp hB⟩
    | false =>
      rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
      have hRec := selectProbeAux_some dom acts stepDebit ifaceDraw floor O resBound (idx + 1) qs h
      exact ⟨.tail q hRec.1, hRec.2⟩

theorem selectProbeAux_none {X Act : Type} (dom : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (O : Partition X) (resBound : Nat) :
    ∀ (idx : Nat) (probes : List (Probe X)),
      selectProbeAux dom acts stepDebit ifaceDraw floor O resBound idx probes = none →
      ∀ p, p ∈ probes → ¬ RefineAdmissible dom acts stepDebit ifaceDraw floor O resBound p
  | _, [], _, _, hp => absurd hp ListTests.not_mem_nil
  | idx, q :: qs, h, p, hp => by
    unfold selectProbeAux at h
    cases hB : refineAdmissibleBool dom acts stepDebit ifaceDraw floor O resBound q with
    | true =>
      rw [hB, if_pos rfl] at h
      exact nomatch h
    | false =>
      rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
      cases hp with
      | head =>
        intro hAdm
        have hT := (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mpr hAdm
        exact Bool.noConfusion (hT.symm.trans hB)
      | tail _ mTail =>
        exact selectProbeAux_none dom acts stepDebit ifaceDraw floor O resBound (idx + 1) qs h p mTail

def selectAction {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (O : Partition X) (b : Nat) (fallback : Act) : Act :=
  pickMin (fun a => foldExtMax (fiber xs O b) (fun y => stepDebit y a)) fallback acts

def executedAction {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) (probes : List (Probe X)) (fallback : Act) (st : ClosedState X) : Act :=
  match selectProbe xs acts stepDebit ifaceDraw floor st.O probes st.hist with
  | some (idx, p) =>
    let O' := splitBy st.O p
    let b' := pairCode (latestObsClass st.hist) (p.read st.x)
    let hist_post : ReceiptHistory := ⟨b', st.res - p.probeDraw, some (idx, p.read st.x)⟩ :: st.hist
    selectAction xs acts stepDebit O' (latestObsClass hist_post) fallback
  | none =>
    selectAction xs acts stepDebit st.O (latestObsClass st.hist) fallback

def closedLoopStep {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (st : ClosedState X) : ClosedState X :=
  match selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist with
  | some (idx, p) =>
    let O' := splitBy st.O p
    let b' := pairCode (latestObsClass st.hist) (p.read st.x)
    let hist_post : ReceiptHistory := ⟨b', st.res - p.probeDraw, some (idx, p.read st.x)⟩ :: st.hist
    let a := selectAction xs acts P.stepDebit O' (latestObsClass hist_post) fallback
    let x' := P.next st.x a
    let res' := stepReserve st.res (p.probeDraw + P.stepDraw st.x a + ifaceDraw O') (P.renewal st.x a)
    ⟨x', res', O', ⟨O'.obs x', res', none⟩ :: hist_post, st.splitsTaken + 1⟩
  | none =>
    let a := selectAction xs acts P.stepDebit st.O (latestObsClass st.hist) fallback
    let x' := P.next st.x a
    let res' := stepReserve st.res (P.stepDraw st.x a + ifaceDraw st.O) (P.renewal st.x a)
    ⟨x', res', st.O, ⟨st.O.obs x', res', none⟩ :: st.hist, st.splitsTaken⟩

def closedLoopProcess {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act) :
    Generative.Process (ClosedState X) Unit :=
  Viability.disturbed (fun st (_ : Unit) => closedLoopStep P xs acts ifaceDraw probes fallback st)
    (fun _ => True)

def closedLoopTrace {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (O₀ : Partition X) (x₀ : X) (res₀ : Nat) : Nat → ClosedState X
  | 0 => initClosedState O₀ x₀ res₀
  | t + 1 => closedLoopStep P xs acts ifaceDraw probes fallback
      (closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t)

def SafeConfigSet {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (st : ClosedState X) : Prop :=
  st.x ∈ xs ∧
  latestObsClass st.hist = st.O.obs st.x ∧
  resLB st.hist = st.res ∧
  ExtLe (extAdd (.fin P.floor) (totalBurden xs acts P.stepDebit ifaceDraw st.O (st.O.obs st.x)))
        (.fin st.res)

structure InductiveRenewSafe {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (Inv : ClosedState X → Prop) : Prop where
  inSafe : ∀ st, Inv st → SafeConfigSet P xs acts ifaceDraw st
  preSafe : ∀ st, Inv st →
    let pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist
    let O' := match pOpt with | none => st.O | some (_, p) => splitBy st.O p
    let b' := match pOpt with
      | none => latestObsClass st.hist
      | some (_, p) => pairCode (latestObsClass st.hist) (p.read st.x)
    let a := selectAction xs acts P.stepDebit O' b' fallback
    P.infeasible st.x a = false ∧
    P.floor + P.stepDraw st.x a + ifaceDraw O' + probeDebitOf pOpt ≤ st.res
  preserve : ∀ st, Inv st → Inv (closedLoopStep P xs acts ifaceDraw probes fallback st)

theorem preSafe_implies_postStep_floor {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (st : ClosedState X)
    (hPre :
      let pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist
      let O' := match pOpt with | none => st.O | some (_, p) => splitBy st.O p
      let b' := match pOpt with
        | none => latestObsClass st.hist
        | some (_, p) => pairCode (latestObsClass st.hist) (p.read st.x)
      let a := selectAction xs acts P.stepDebit O' b' fallback
      P.infeasible st.x a = false ∧
      P.floor + P.stepDraw st.x a + ifaceDraw O' + probeDebitOf pOpt ≤ st.res) :
    P.floor ≤ (closedLoopStep P xs acts ifaceDraw probes fallback st).res := by
  dsimp only at hPre
  unfold closedLoopStep stepReserve
  cases hSel : selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist with
  | none =>
    rw [hSel] at hPre
    dsimp only [probeDebitOf] at hPre
    have hLe : P.floor +
        (P.stepDraw st.x (selectAction xs acts P.stepDebit st.O (latestObsClass st.hist) fallback) +
          ifaceDraw st.O) ≤ st.res := by
      have h2 := hPre.2
      rw [Nat.add_zero, Nat.add_assoc] at h2
      exact h2
    exact Nat.le_trans (Naturals.le_sub_of_add_le (Nat.add_comm P.floor _ ▸ hLe))
      (Nat.le_add_right _ _)
  | some ip =>
    obtain ⟨idx, p⟩ := ip
    rw [hSel] at hPre
    dsimp only [probeDebitOf, latestObsClass] at hPre ⊢
    have hLe : P.floor +
        (p.probeDraw +
          P.stepDraw st.x (selectAction xs acts P.stepDebit (splitBy st.O p)
            (pairCode (latestObsClass st.hist) (p.read st.x)) fallback) +
          ifaceDraw (splitBy st.O p)) ≤ st.res := by
      have h2 := hPre.2
      rw [Nat.add_assoc P.floor, Nat.add_assoc P.floor,
          Nat.add_comm _ p.probeDraw, ← Nat.add_assoc p.probeDraw] at h2
      exact h2
    exact Nat.le_trans (Naturals.le_sub_of_add_le (Nat.add_comm P.floor _ ▸ hLe))
      (Nat.le_add_right _ _)

theorem inductiveRenewSafe_gives_certificate {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (Inv : ClosedState X → Prop)
    (hRenew : InductiveRenewSafe P xs acts ifaceDraw probes fallback Inv) :
    Viability.Certificate (closedLoopProcess P xs acts ifaceDraw probes fallback)
      (fun st => P.floor ≤ st.res) Inv ∧
    (∀ st, Inv st → P.floor ≤ (closedLoopStep P xs acts ifaceDraw probes fallback st).res) :=
  ⟨Viability.certificate_disturbed_iff.mpr
    ⟨fun st hInv =>
      let hSafe := (hRenew.inSafe st hInv).2.2.2
      (CoreHelpers.natBle_true_iff _ _).mp (extLe_trans (extLe_add_left P.floor _) hSafe),
     fun st _ _ hInv => hRenew.preserve st hInv⟩,
   fun st hInv =>
     preSafe_implies_postStep_floor P xs acts ifaceDraw probes fallback st (hRenew.preSafe st hInv)⟩

theorem classCount_splitBy_gt_of_dom {X : Type} (xs : List X) (O : Partition X) (p : Probe X)
    (b : Nat) (hLt : classCount (fiber xs O b) O < classCount (fiber xs O b) (splitBy O p)) :
    classCount xs O < classCount xs (splitBy O p) := by
  let dom := fiber xs O b
  cases hW : hasSplitWitness dom O (splitBy O p) with
  | false =>
    have hRef : Refines dom O (splitBy O p) := hasSplitWitness_false_refines hW
    exact absurd (classCount_le_of_refines hRef) (Nat.not_le_of_lt hLt)
  | true =>
    obtain ⟨y₁, hy₁, y₂, hy₂, hSame, hDiff⟩ := hasSplitWitness_true_exists hW
    exact classCount_lt_of_refines_split (splitBy_refines xs O p)
      (mem_fiber_iff.mp hy₁).1 (mem_fiber_iff.mp hy₂).1 hSame hDiff

theorem headroom_gated_refinement_bound_and_kernel {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (O₀ : Partition X)
    (x₀ : X) (res₀ : Nat) (fallback : Act) (Inv : ClosedState X → Prop)
    (hRenew : InductiveRenewSafe P xs acts ifaceDraw probes fallback Inv)
    (hInitSafe : Inv (initClosedState O₀ x₀ res₀)) :
    (∀ t : Nat,
      (closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t).splitsTaken ≤
        xs.length - classCount xs O₀) ∧
    (∀ t : Nat,
      let st := closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t
      selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist = none →
      ∀ p, p ∈ probes →
        ¬ RefineAdmissible (compatible xs st.O st.hist) acts P.stepDebit ifaceDraw P.floor st.O (resLB st.hist) p) ∧
    Viability.Kernel (closedLoopProcess P xs acts ifaceDraw probes fallback)
      (fun st => P.floor ≤ st.res) (initClosedState O₀ x₀ res₀) := by
  have hInvSplits : ∀ t : Nat,
      Inv (closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t) ∧
      classCount xs O₀ +
        (closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t).splitsTaken ≤
      classCount xs (closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t).O := by
    intro t
    induction t with
    | zero => exact ⟨hInitSafe, Nat.le_refl _⟩
    | succ t ih =>
      obtain ⟨hInv, hCount⟩ := ih
      refine ⟨hRenew.preserve _ hInv, ?_⟩
      let st := closedLoopTrace P xs acts ifaceDraw probes fallback O₀ x₀ res₀ t
      change classCount xs O₀ + (closedLoopStep P xs acts ifaceDraw probes fallback st).splitsTaken ≤
        classCount xs (closedLoopStep P xs acts ifaceDraw probes fallback st).O
      unfold closedLoopStep
      cases hSel : selectProbe xs acts P.stepDebit ifaceDraw P.floor st.O probes st.hist with
      | none => exact hCount
      | some ip =>
        obtain ⟨idx, p⟩ := ip
        have hAdm := (selectProbeAux_some (compatible xs st.O st.hist) acts P.stepDebit
          ifaceDraw P.floor st.O (resLB st.hist) 0 probes hSel).2
        have hInc := classCount_splitBy_gt_of_dom xs st.O p (latestObsClass st.hist) hAdm.1
        show classCount xs O₀ + (st.splitsTaken + 1) ≤ classCount xs (splitBy st.O p)
        rw [← Nat.add_assoc]
        exact Nat.le_trans (Nat.succ_le_succ hCount) hInc
  refine ⟨fun t => ?_, fun t hNone p hp => ?_, ?_⟩
  · exact Naturals.le_sub_of_add_le
      (Nat.le_trans (hInvSplits t).2 (classCount_le_length xs _))
  · exact selectProbeAux_none _ acts P.stepDebit ifaceDraw P.floor _ _ 0 probes hNone p hp
  · exact (inductiveRenewSafe_gives_certificate P xs acts ifaceDraw probes fallback Inv
      hRenew).1.kernel hInitSafe

theorem two_runs_same_post_history_agree {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (ifaceDraw : Partition X → Nat) (floor : Nat) (probes : List (Probe X)) (fallback : Act)
    (st₁ st₂ : ClosedState X) (hO : st₁.O = st₂.O) (hH : st₁.hist = st₂.hist)
    (hProbeOut : ∀ idx p,
      selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist = some (idx, p) →
      p.read st₁.x = p.read st₂.x) :
    selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist =
      selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist ∧
    executedAction xs acts stepDebit ifaceDraw floor probes fallback st₁ =
      executedAction xs acts stepDebit ifaceDraw floor probes fallback st₂ := by
  have hSel : selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist =
      selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist := by
    rw [hO, hH]
  refine ⟨hSel, ?_⟩
  unfold executedAction
  cases h1 : selectProbe xs acts stepDebit ifaceDraw floor st₁.O probes st₁.hist with
  | none =>
    have h2 : selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist = none :=
      hSel.symm.trans h1
    rw [h2, hO, hH]
  | some ip =>
    obtain ⟨idx, p⟩ := ip
    have h2 : selectProbe xs acts stepDebit ifaceDraw floor st₂.O probes st₂.hist = some (idx, p) :=
      hSel.symm.trans h1
    have hRead := hProbeOut idx p h1
    rw [h2]
    dsimp only [latestObsClass]
    rw [hO, hH, hRead]

def CandidateSplitProposal {X : Type} (O : Partition X) (p : Probe X) (x₁ x₂ : X) : Prop :=
  O.obs x₁ = O.obs x₂ ∧ p.read x₁ ≠ p.read x₂

/-- Causal one-step residual trigger (`closedLoopStep`, equivalently `closedLoopTrace ... 1`):
from two initial states `x₁, x₂ ∈ fiber xs O₀ b₀` with identical initial reserve `res₀`
(and hence identical initial observation `O₀.obs x₁ = b₀ = O₀.obs x₂` and initial receipt history),
observed post-step reserve divergence (`resLB st₁.hist ≠ resLB st₂.hist`) first proves `x₁ ≠ x₂`
with zero probe hypotheses; fiber probe completeness then yields a probe `p ∈ probes` that
witnesses a candidate split proposal and strictly increases `classCount`. -/
theorem empirical_residual_triggers_split_proposal {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (O₀ : Partition X) (b₀ res₀ : Nat) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ fiber xs O₀ b₀) (hx₂ : x₂ ∈ fiber xs O₀ b₀)
    (hDiffObsRes :
      let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₁ res₀)
      let st₂ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₂ res₀)
      resLB st₁.hist ≠ resLB st₂.hist)
    (hProbeBank : ∀ y₁ ∈ fiber xs O₀ b₀, ∀ y₂ ∈ fiber xs O₀ b₀, y₁ ≠ y₂ →
      ∃ p ∈ probes, p.read y₁ ≠ p.read y₂) :
    x₁ ≠ x₂ ∧
    ∃ p ∈ probes,
      CandidateSplitProposal O₀ p x₁ x₂ ∧
      classCount xs O₀ < classCount xs (splitBy O₀ p) := by
  have hNe : x₁ ≠ x₂ := fun hEq => hDiffObsRes (by rw [hEq])
  obtain ⟨hx₁Xs, hx₁Obs⟩ := mem_fiber_iff.mp hx₁
  obtain ⟨hx₂Xs, hx₂Obs⟩ := mem_fiber_iff.mp hx₂
  have hSameObs : O₀.obs x₁ = O₀.obs x₂ := hx₁Obs.trans hx₂Obs.symm
  obtain ⟨p, hpMem, hpSep⟩ := hProbeBank x₁ hx₁ x₂ hx₂ hNe
  have hDiffO : (splitBy O₀ p).obs x₁ ≠ (splitBy O₀ p).obs x₂ := fun hEq =>
    hpSep (pairCode_inj hEq).2
  exact ⟨hNe, p, hpMem, ⟨hSameObs, hpSep⟩,
    classCount_lt_of_refines_split (splitBy_refines xs O₀ p) hx₁Xs hx₂Xs hSameObs hDiffO⟩

/-- When `selectProbe` returns `none` or a probe whose reading agrees on `x₁, x₂ ∈ fiber xs O₀ b₀`,
both one-step runs execute the same action, while post-step reserve divergence still triggers
a split proposal from `probes`. -/
theorem closedLoop_equal_probe_residual_triggers_split {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (probes : List (Probe X)) (fallback : Act)
    (O₀ : Partition X) (b₀ res₀ : Nat) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ fiber xs O₀ b₀) (hx₂ : x₂ ∈ fiber xs O₀ b₀)
    (hProbeAgree : ∀ idx p',
      selectProbe xs acts P.stepDebit ifaceDraw P.floor O₀ probes [⟨b₀, res₀, none⟩] = some (idx, p') →
      p'.read x₁ = p'.read x₂)
    (hDiffObsRes :
      let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₁ res₀)
      let st₂ := closedLoopStep P xs acts ifaceDraw probes fallback (initClosedState O₀ x₂ res₀)
      resLB st₁.hist ≠ resLB st₂.hist)
    (hProbeBank : ∀ y₁ ∈ fiber xs O₀ b₀, ∀ y₂ ∈ fiber xs O₀ b₀, y₁ ≠ y₂ →
      ∃ p ∈ probes, p.read y₁ ≠ p.read y₂) :
    executedAction xs acts P.stepDebit ifaceDraw P.floor probes fallback
        (initClosedState O₀ x₁ res₀) =
      executedAction xs acts P.stepDebit ifaceDraw P.floor probes fallback
        (initClosedState O₀ x₂ res₀) ∧
    x₁ ≠ x₂ ∧
    ∃ p ∈ probes,
      CandidateSplitProposal O₀ p x₁ x₂ ∧
      classCount xs O₀ < classCount xs (splitBy O₀ p) := by
  have hObs₁ : O₀.obs x₁ = b₀ := (mem_fiber_iff.mp hx₁).2
  have hObs₂ : O₀.obs x₂ = b₀ := (mem_fiber_iff.mp hx₂).2
  have hHist : (initClosedState O₀ x₁ res₀).hist = (initClosedState O₀ x₂ res₀).hist := by
    unfold initClosedState
    rw [hObs₁, hObs₂]
  have hAgree := (two_runs_same_post_history_agree xs acts P.stepDebit ifaceDraw P.floor
    probes fallback (initClosedState O₀ x₁ res₀) (initClosedState O₀ x₂ res₀)
    rfl hHist (fun idx p' hSel => by
      unfold initClosedState at hSel
      rw [hObs₁] at hSel
      exact hProbeAgree idx p' hSel)).2
  exact ⟨hAgree, empirical_residual_triggers_split_proposal P xs acts ifaceDraw probes fallback
    O₀ b₀ res₀ hx₁ hx₂ hDiffObsRes hProbeBank⟩

def synthesizeResidualProbe {X Act : Type} (P : Plant X Act) (O : Partition X)
    (a : Act) (probeDraw : Nat) : Probe X :=
  ⟨fun x => pairCode (O.obs (P.next x a)) (P.stepDraw x a), probeDraw⟩

theorem synthesizeResidualProbe_separates {X Act : Type}
    (P : Plant X Act) (xs : List X) (O₀ : Partition X) (a : Act) (probeDraw : Nat)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs)
    (hSameObs : O₀.obs x₁ = O₀.obs x₂)
    (hBehavDiv : O₀.obs (P.next x₁ a) ≠ O₀.obs (P.next x₂ a) ∨
      P.stepDraw x₁ a ≠ P.stepDraw x₂ a) :
    let p := synthesizeResidualProbe P O₀ a probeDraw
    CandidateSplitProposal O₀ p x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ p) := by
  let p := synthesizeResidualProbe P O₀ a probeDraw
  have hSep : p.read x₁ ≠ p.read x₂ := by
    intro hEq
    obtain ⟨hN, hD⟩ := pairCode_inj hEq
    exact hBehavDiv.elim (fun h => h hN) (fun h => h hD)
  have hDiffO : (splitBy O₀ p).obs x₁ ≠ (splitBy O₀ p).obs x₂ :=
    fun hEq => hSep (pairCode_inj hEq).2
  exact ⟨⟨hSameObs, hSep⟩,
    classCount_lt_of_refines_split (splitBy_refines xs O₀ p) hx₁ hx₂ hSameObs hDiffO⟩

theorem selectProbe_some_of_mem_unique {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (ifaceDraw : Partition X → Nat) (floor : Nat) (O : Partition X)
    (probes : List (Probe X)) (hist : ReceiptHistory) (p : Probe X)
    (hpMem : p ∈ probes)
    (hAdm : RefineAdmissible (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) p)
    (hFirst : ∀ q, q ∈ probes →
      RefineAdmissible (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) q →
      q = p) :
    ∃ idx : Nat, selectProbe xs acts stepDebit ifaceDraw floor O probes hist = some (idx, p) := by
  unfold selectProbe
  cases hSel : selectProbeAux (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) 0 probes with
  | none =>
    exact absurd hAdm
      (selectProbeAux_none (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist) 0 probes
        hSel p hpMem)
  | some ip =>
    obtain ⟨idx, q⟩ := ip
    have hSub := selectProbeAux_some (compatible xs O hist) acts stepDebit ifaceDraw floor O (resLB hist)
      0 probes hSel
    have hEq : q = p := hFirst q hSub.1 hSub.2
    subst hEq
    exact ⟨idx, rfl⟩

theorem universal_tension_split_opens_correction {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (O₀ : Partition X)
    (probes : List (Probe X)) (fallback : Act)
    (x₀ : X) (res₀ : Nat) (p : Probe X)
    (acceptable : X → Act → Prop)
    (hx₀ : x₀ ∈ xs) (hActs : acts ≠ [])
    (hpMem : p ∈ probes)
    (hAdm : RefineAdmissible (compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
      acts P.stepDebit ifaceDraw P.floor O₀ res₀ p)
    (hFirst : ∀ q, q ∈ probes →
      RefineAdmissible (compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
        acts P.stepDebit ifaceDraw P.floor O₀ res₀ q → q = p)
    (hIncompat : ∃ y₁ y₂ : X, O₀.obs y₁ = O₀.obs y₂ ∧
      ∀ a : Act, ¬ (acceptable y₁ a ∧ acceptable y₂ a))
    (hPostPolicy : ∃ π : Nat → Act, ∀ s : X, acceptable s (π ((splitBy O₀ p).obs s))) :
    let st₀ := initClosedState O₀ x₀ res₀
    let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback st₀
    st₁.O = splitBy O₀ p ∧
    classCount xs O₀ < classCount xs st₁.O ∧
    P.floor ≤ st₁.res ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess P xs acts ifaceDraw probes fallback)
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₀ st₁ := by
  let st₀ := initClosedState O₀ x₀ res₀
  let st₁ := closedLoopStep P xs acts ifaceDraw probes fallback st₀
  obtain ⟨idx, hSel⟩ := selectProbe_some_of_mem_unique xs acts P.stepDebit ifaceDraw P.floor O₀
    probes st₀.hist p hpMem hAdm hFirst
  have hO1 : st₁.O = splitBy O₀ p := by
    change (closedLoopStep P xs acts ifaceDraw probes fallback st₀).O = splitBy O₀ p
    unfold closedLoopStep
    dsimp only [st₀, initClosedState] at hSel ⊢
    rw [hSel]
  have hClass : classCount xs O₀ < classCount xs st₁.O := by
    rw [hO1]
    exact classCount_splitBy_gt_of_dom xs O₀ p (O₀.obs x₀) hAdm.1
  let O' := splitBy O₀ p
  let dom := compatible xs O₀ st₀.hist
  let a := selectAction xs acts P.stepDebit O' (O'.obs x₀) fallback
  have hx₀Dom : x₀ ∈ dom := mem_fiber_iff.mpr ⟨hx₀, rfl⟩
  have hFiberHeadEq : fiberHeadroom dom acts P.stepDebit O' (O'.obs x₀) =
      fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀) := by
    apply extLe_antisymm
    · rw [fiberHeadroom_eq_foldExtMin, fiberHeadroom_eq_foldExtMin]
      refine foldExtMin_mono_on fun act _ =>
        foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy => ?_
      obtain ⟨hyDom, hyObs⟩ := mem_fiber_iff.mp hy
      exact le_foldExtMax_of_mem (f := fun y => P.stepDebit y act)
        (mem_fiber_iff.mpr ⟨(mem_fiber_iff.mp hyDom).1, hyObs⟩)
    · rw [fiberHeadroom_eq_foldExtMin, fiberHeadroom_eq_foldExtMin]
      refine foldExtMin_mono_on fun act _ =>
        foldExtMax_le_of_all (fin_zero_le_foldExtMax _ _) fun y hy => ?_
      obtain ⟨hyXs, hyObs⟩ := mem_fiber_iff.mp hy
      have hyObs0 : O₀.obs y = O₀.obs x₀ := splitBy_refines xs O₀ p y hyXs x₀ hx₀ hyObs
      exact le_foldExtMax_of_mem (f := fun y => P.stepDebit y act)
        (mem_fiber_iff.mpr ⟨mem_fiber_iff.mpr ⟨hyXs, hyObs0⟩, hyObs⟩)
  have hStepDebitLe : ExtLe (P.stepDebit x₀ a) (fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀)) := by
    have hPick : ExtLe (foldExtMax (fiber xs O' (O'.obs x₀)) (fun y => P.stepDebit y a))
        (fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀)) := by
      rw [fiberHeadroom_eq_foldExtMin]
      exact pickMin_le (fun act => foldExtMax (fiber xs O' (O'.obs x₀)) (fun y => P.stepDebit y act))
        fallback hActs
    exact extLe_trans (le_foldExtMax_of_mem (f := fun y => P.stepDebit y a)
      (mem_fiber_iff.mpr ⟨hx₀, rfl⟩)) hPick
  have hBurdenLe : ExtLe (extAdd (P.stepDebit x₀ a) (.fin (ifaceDraw O')))
      (worstTotalBurden dom acts P.stepDebit ifaceDraw O') := by
    have hTb : ExtLe (extAdd (P.stepDebit x₀ a) (.fin (ifaceDraw O')))
        (totalBurden dom acts P.stepDebit ifaceDraw O' (O'.obs x₀)) := by
      unfold totalBurden
      rw [hFiberHeadEq]
      exact extAdd_mono hStepDebitLe (extLe_refl _)
    exact extLe_trans hTb
      (le_foldExtMax_of_mem (f := fun y => totalBurden dom acts P.stepDebit ifaceDraw O' (O'.obs y))
        hx₀Dom)
  have hTotalExtLe : ExtLe (extAdd (.fin (P.floor + p.probeDraw))
      (extAdd (P.stepDebit x₀ a) (.fin (ifaceDraw O')))) (.fin res₀) :=
    extLe_trans (extAdd_mono (extLe_refl _) hBurdenLe) hAdm.2.2
  have hPre :
      let pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor st₀.O probes st₀.hist
      let O_sel := match pOpt with | none => st₀.O | some (_, p) => splitBy st₀.O p
      let b' := match pOpt with
        | none => latestObsClass st₀.hist
        | some (_, p) => pairCode (latestObsClass st₀.hist) (p.read st₀.x)
      let a_sel := selectAction xs acts P.stepDebit O_sel b' fallback
      P.infeasible st₀.x a_sel = false ∧
      P.floor + P.stepDraw st₀.x a_sel + ifaceDraw O_sel + probeDebitOf pOpt ≤ st₀.res := by
    dsimp only
    change let pOpt := selectProbe xs acts P.stepDebit ifaceDraw P.floor O₀ probes st₀.hist
      let O_sel := match pOpt with | none => O₀ | some (_, p) => splitBy O₀ p
      let b' := match pOpt with
        | none => latestObsClass st₀.hist
        | some (_, p) => pairCode (latestObsClass st₀.hist) (p.read x₀)
      let a_sel := selectAction xs acts P.stepDebit O_sel b' fallback
      P.infeasible x₀ a_sel = false ∧
      P.floor + P.stepDraw x₀ a_sel + ifaceDraw O_sel + probeDebitOf pOpt ≤ res₀
    rw [hSel]
    dsimp only [probeDebitOf, latestObsClass]
    have hInf : P.infeasible x₀ a = false := by
      cases hB : P.infeasible x₀ a with
      | false => rfl
      | true =>
        have hSD : P.stepDebit x₀ a = .inf := by
          unfold Plant.stepDebit
          rw [hB, if_pos rfl]
        rw [hSD, extAdd_inf_left] at hTotalExtLe
        exact Bool.noConfusion hTotalExtLe
    have hSD : P.stepDebit x₀ a = .fin (P.stepDraw x₀ a) := by
      unfold Plant.stepDebit
      rw [hInf, if_neg (fun ht => Bool.noConfusion ht)]
    rw [hSD] at hTotalExtLe
    have hNat : P.floor + p.probeDraw + (P.stepDraw x₀ a + ifaceDraw O') ≤ res₀ :=
      (CoreHelpers.natBle_true_iff _ _).mp hTotalExtLe
    have hNat' : P.floor + P.stepDraw x₀ a + ifaceDraw O' + p.probeDraw ≤ res₀ := by
      have hEq : P.floor + p.probeDraw + (P.stepDraw x₀ a + ifaceDraw O') =
          P.floor + P.stepDraw x₀ a + ifaceDraw O' + p.probeDraw := by
        rw [Nat.add_assoc P.floor p.probeDraw _,
            Nat.add_comm p.probeDraw (P.stepDraw x₀ a + ifaceDraw O'),
            ← Nat.add_assoc P.floor (P.stepDraw x₀ a + ifaceDraw O') p.probeDraw,
            ← Nat.add_assoc P.floor (P.stepDraw x₀ a) (ifaceDraw O')]
      exact hEq ▸ hNat
    exact ⟨hInf, hNat'⟩
  have hFloor : P.floor ≤ st₁.res :=
    preSafe_implies_postStep_floor P xs acts ifaceDraw probes fallback st₀ hPre
  have hUncorr : ¬ OpenedCorrection.Correctable
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₀ := by
    intro ⟨π, hFits⟩
    obtain ⟨y₁, y₂, hSame, hNo⟩ := hIncompat
    have h1 := (hFits y₁).1
    have h2 : acceptable y₂ (π (O₀.obs y₁)) := by
      have hObs2 := (hFits y₂).1
      change acceptable y₂ (π (O₀.obs y₂)) at hObs2
      rw [← hSame] at hObs2
      exact hObs2
    exact hNo (π (O₀.obs y₁)) ⟨h1, h2⟩
  have hCorr : OpenedCorrection.Correctable
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₁ := by
    obtain ⟨π, hπ⟩ := hPostPolicy
    refine ⟨π, fun s => ⟨?_, hFloor⟩⟩
    change acceptable s (π (st₁.O.obs s))
    rw [hO1]
    exact hπ s
  have hTrace : Generative.Trace
      (closedLoopProcess P xs acts ifaceDraw probes fallback) st₀ [()] st₁ :=
    .cons ⟨trivial, rfl⟩ (.nil st₁)
  exact ⟨hO1, hClass, hFloor, ⟨[()], hTrace⟩, hUncorr, hCorr⟩

theorem universal_residual_synthesis_opens_correction {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (O₀ : Partition X)
    (a_synth : Act) (probeDraw : Nat) (fallback : Act)
    (x₀ : X) (res₀ : Nat) {x₁ x₂ : X}
    (acceptable : X → Act → Prop)
    (hx₀ : x₀ ∈ xs) (hActs : acts ≠ [])
    (hx₁ : x₁ ∈ compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
    (hx₂ : x₂ ∈ compatible xs O₀ (initClosedState O₀ x₀ res₀).hist)
    (hBehavDiv : O₀.obs (P.next x₁ a_synth) ≠ O₀.obs (P.next x₂ a_synth) ∨
      P.stepDraw x₁ a_synth ≠ P.stepDraw x₂ a_synth)
    (hBurdenLt :
      let p := synthesizeResidualProbe P O₀ a_synth probeDraw
      let dom := compatible xs O₀ (initClosedState O₀ x₀ res₀).hist
      ExtLt (worstTotalBurden dom acts P.stepDebit ifaceDraw (splitBy O₀ p))
            (worstTotalBurden dom acts P.stepDebit ifaceDraw O₀))
    (hResLe :
      let p := synthesizeResidualProbe P O₀ a_synth probeDraw
      let dom := compatible xs O₀ (initClosedState O₀ x₀ res₀).hist
      ExtLe (extAdd (.fin (P.floor + probeDraw))
                    (worstTotalBurden dom acts P.stepDebit ifaceDraw (splitBy O₀ p)))
            (.fin res₀))
    (hIncompat : ∃ y₁ y₂ : X, O₀.obs y₁ = O₀.obs y₂ ∧
      ∀ a : Act, ¬ (acceptable y₁ a ∧ acceptable y₂ a))
    (hPostPolicy :
      let p := synthesizeResidualProbe P O₀ a_synth probeDraw
      ∃ π : Nat → Act, ∀ s : X, acceptable s (π ((splitBy O₀ p).obs s))) :
    let p := synthesizeResidualProbe P O₀ a_synth probeDraw
    let st₀ := initClosedState O₀ x₀ res₀
    let st₁ := closedLoopStep P xs acts ifaceDraw [p] fallback st₀
    CandidateSplitProposal O₀ p x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ p) ∧
    RefineAdmissible (compatible xs O₀ st₀.hist) acts P.stepDebit ifaceDraw P.floor O₀ res₀ p ∧
    st₁.O = splitBy O₀ p ∧
    P.floor ≤ st₁.res ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess P xs acts ifaceDraw [p] fallback)
      (fun st s => st.O.obs s) acceptable (fun st _ => P.floor ≤ st.res) st₀ st₁ := by
  let p := synthesizeResidualProbe P O₀ a_synth probeDraw
  let st₀ := initClosedState O₀ x₀ res₀
  let dom := compatible xs O₀ st₀.hist
  have hx₁Xs : x₁ ∈ xs := (mem_fiber_iff.mp hx₁).1
  have hx₂Xs : x₂ ∈ xs := (mem_fiber_iff.mp hx₂).1
  have hSameObs : O₀.obs x₁ = O₀.obs x₂ :=
    (mem_fiber_iff.mp hx₁).2.trans (mem_fiber_iff.mp hx₂).2.symm
  have hSepXs := synthesizeResidualProbe_separates P xs O₀ a_synth probeDraw
    hx₁Xs hx₂Xs hSameObs hBehavDiv
  have hSepDom := synthesizeResidualProbe_separates P dom O₀ a_synth probeDraw
    hx₁ hx₂ hSameObs hBehavDiv
  have hAdm : RefineAdmissible dom acts P.stepDebit ifaceDraw P.floor O₀ res₀ p :=
    ⟨hSepDom.2, hBurdenLt, hResLe⟩
  have hOpen := universal_tension_split_opens_correction P xs acts ifaceDraw O₀ [p] fallback
    x₀ res₀ p acceptable hx₀ hActs (.head []) hAdm
    (fun q hq _ => ListTests.mem_singleton_iff.mp hq) hIncompat hPostPolicy
  exact ⟨hSepXs.1, hSepXs.2, hAdm, hOpen.1, hOpen.2.2.1, hOpen.2.2.2⟩

/-! ### XOR Greedy Single-Probe Stall & `k = 2` Multi-Probe DP Resolution -/

section XorWitness

def xsXor : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def actsXor : List Bool := [false, true]

def xorDebit (w : Bool × Bool) (a : Bool) : ExtNat :=
  if Bool.xor (Bool.xor w.1 w.2) a then .fin 4 else .fin 0

def pXor1 : Probe (Bool × Bool) := ⟨fun w => if w.1 then 1 else 0, 1⟩
def pXor2 : Probe (Bool × Bool) := ⟨fun w => if w.2 then 1 else 0, 1⟩
def oConstXor : Partition (Bool × Bool) := ⟨fun _ => 0, 0⟩
def ifaceZeroXor : Partition (Bool × Bool) → Nat := fun _ => 0

def eqW4 (a b : Bool × Bool) : Bool :=
  CoreHelpers.boolEq a.1 b.1 && CoreHelpers.boolEq a.2 b.2

def eqBool2 : Bool → Bool → Bool := CoreHelpers.boolEq

def xorTrans (pDraw : Nat) : List (TransEntry (Bool × Bool) Bool Bool) :=
  [ ((false, false), false, false, pDraw, (false, false)),
    ((false, true),  false, false, pDraw, (false, true)),
    ((true, false),  false, true,  pDraw, (true, false)),
    ((true, true),   false, true,  pDraw, (true, true)),
    ((false, false), true,  false, pDraw, (false, false)),
    ((false, true),  true,  true,  pDraw, (false, true)),
    ((true, false),  true,  false, pDraw, (true, false)),
    ((true, true),   true,  true,  pDraw, (true, true)) ]

def xorBRem (a : Bool) (w : Bool × Bool) : ExtNat := xorDebit w a

def dInitXor : Bool × Bool → Option Nat := fun _ => some 0

theorem xor_greedy_single_probe_stalls :
    worstTotalBurden xsXor actsXor xorDebit ifaceZeroXor oConstXor = .fin 4 ∧
    worstTotalBurden xsXor actsXor xorDebit ifaceZeroXor (splitBy oConstXor pXor1) = .fin 4 ∧
    worstTotalBurden xsXor actsXor xorDebit ifaceZeroXor (splitBy oConstXor pXor2) = .fin 4 ∧
    selectProbe xsXor actsXor xorDebit ifaceZeroXor 1 oConstXor [pXor1, pXor2] [⟨0, 10, none⟩] = none ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 1 dInitXor = .fin 4 ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 0 ∧
    (∃ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ ∧
      ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 0)) ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 1 dInitXor = .fin 4 ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 2 ∧
    (∃ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ ∧
      ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 2)) ∧
    (∀ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ →
      ¬ ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 1)) := by
  have h0 : V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 0 := rfl
  have h1 : V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 2 := rfl
  have hEx0 := (minHeadroom_le_iff_exists_strategy actsXor [false, true] actsXor xsXor
    xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 false false (by decide) (by decide) 2 dInitXor 0).mp
    (by rw [h0]; rfl)
  have hEx2 := (minHeadroom_le_iff_exists_strategy actsXor [false, true] actsXor xsXor
    xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 false false (by decide) (by decide) 2 dInitXor 2).mp
    (by rw [h1]; rfl)
  have hNo1 : ∀ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ →
      ¬ ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 1) := by
    intro σ hVal hLe
    have hLeV := (minHeadroom_le_iff_exists_strategy actsXor [false, true] actsXor xsXor
      xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 false false (by decide) (by decide) 2 dInitXor 1).mpr
      ⟨σ, hVal, hLe⟩
    rw [h1] at hLeV
    exact Bool.noConfusion hLeV
  exact ⟨rfl, rfl, rfl, rfl, rfl, h0, hEx0, rfl, h1, hEx2, hNo1⟩

end XorWitness

/-! ### Congruence & `HeldForReading` Joins -/

theorem distinct_to_pairwise_ne {α : Type} :
    ∀ {l : List α}, Distinct l → List.Pairwise (fun a b => a ≠ b) l
  | [], _ => .nil
  | _ :: _, ⟨hFresh, hDist⟩ =>
    .cons (fun _ hb hEq => hFresh (hEq ▸ hb)) (distinct_to_pairwise_ne hDist)

/-- Canonical section choosing an element from each nonempty `O`-fiber in `xs`
(returning `x₀` only on empty fibers). -/
def occupiedSection {X : Type} (xs : List X) (O : Partition X) (x₀ : X) (b : Nat) : X :=
  match fiber xs O b with
  | [] => x₀
  | y :: _ => y

/-- `occupiedSection xs O x₀` canonically satisfies the nonempty-fiber section hypothesis
`hBack` of `fibreConsistent_commutes_and_headroom`. -/
theorem occupiedSection_mem {X : Type} (xs : List X) (O : Partition X) (x₀ : X) :
    ∀ b : Nat, fiber xs O b ≠ [] → ∃ y ∈ fiber xs O b, occupiedSection xs O x₀ b = y := by
  intro b hNe
  unfold occupiedSection
  cases hFib : fiber xs O b with
  | nil => exact absurd hFib hNe
  | cons y ys => exact ⟨y, .head ys, rfl⟩

/-- Holds for any section `s : Nat → X` satisfying `hBack`; in particular, `occupiedSection xs O x₀`
satisfies `hBack` canonically via `occupiedSection_mem`. -/
theorem fibreConsistent_commutes_and_headroom {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act) (O : Partition X)
    (s : Nat → X) (hBack : ∀ b : Nat, fiber xs O b ≠ [] → ∃ y ∈ fiber xs O b, s b = y)
    (hFib : ProjectedLaws.FibreConsistent (fun x a => P.next x a) O.obs)
    (hConst : ∀ x, x ∈ xs → ∀ y, y ∈ xs → O.obs x = O.obs y →
      ∀ a, a ∈ acts → P.stepDebit x a = P.stepDebit y a)
    {x : X} (hx : x ∈ xs) :
    (∃ reduced : Nat → Act → Nat,
      (∀ y, y ∈ xs → ∀ a, O.obs (P.next y a) = reduced (O.obs y) a) ∧
      ((∀ y, y ∈ xs) → ProjectedLaws.Commuting (fun x a => P.next x a) reduced O.obs)) ∧
    fiberHeadroom xs acts P.stepDebit O (O.obs x) =
      foldExtMin acts (fun a => P.stepDebit x a) := by
  have hCommOn : ∀ y, y ∈ xs → ∀ a, O.obs (P.next y a) = O.obs (P.next (s (O.obs y)) a) := by
    intro y hy a
    have hyFib : y ∈ fiber xs O (O.obs y) := mem_fiber_iff.mpr ⟨hy, rfl⟩
    have hNe : fiber xs O (O.obs y) ≠ [] := fun hEmpty => by
      rw [hEmpty] at hyFib
      exact ListTests.not_mem_nil hyFib
    obtain ⟨z, hzFib, hEqS⟩ := hBack (O.obs y) hNe
    have hzObs : O.obs (s (O.obs y)) = O.obs y := by
      rw [hEqS]
      exact (mem_fiber_iff.mp hzFib).2
    exact hFib y (s (O.obs y)) hzObs.symm a
  refine ⟨⟨fun b a => O.obs (P.next (s b) a), hCommOn, fun hCover y a => hCommOn y (hCover y) a⟩, ?_⟩
  rw [fiberHeadroom_eq_foldExtMin]
  apply extLe_antisymm
  · refine foldExtMin_mono_on fun a ha =>
      foldExtMax_le_of_all (extLe_fin_zero (P.stepDebit x a)) fun y hy => ?_
    obtain ⟨hyXs, hyEq⟩ := mem_fiber_iff.mp hy
    rw [hConst y hyXs x hx hyEq a ha]
    exact extLe_refl _
  · refine foldExtMin_mono_on fun a _ =>
      le_foldExtMax_of_mem (f := fun y => P.stepDebit y a) (mem_fiber_iff.mpr ⟨hx, rfl⟩)

theorem partition_leastThrough_optimal_and_monotone {X : Type}
    (m : HeldForReading.Model X) (gain loss : X → Nat)
    (O O' : Partition X) (hRef : Refines m.listed O' O) :
    (∀ s : Nat → Bool,
      HeldForReading.shortfall m gain loss (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) ≤
      HeldForReading.shortfall m gain loss (fun c => s (O.obs c))) ∧
    HeldForReading.shortfall m gain loss (fun c => HeldForReading.leastThrough m gain loss O'.obs (O'.obs c)) ≤
      HeldForReading.shortfall m gain loss (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) := by
  let zs := dedupNat (m.listed.map O.obs)
  have hOnce : List.Pairwise (fun a b => a ≠ b) zs := distinct_to_pairwise_ne (distinct_dedupNat _)
  have hCov : ∀ c, c ∈ m.listed → O.obs c ∈ zs :=
    fun c hc => mem_dedupNat_iff.mpr (ListTests.mem_map_of hc)
  let zs' := dedupNat (m.listed.map O'.obs)
  have hOnce' : List.Pairwise (fun a b => a ≠ b) zs' := distinct_to_pairwise_ne (distinct_dedupNat _)
  have hCov' : ∀ c, c ∈ m.listed → O'.obs c ∈ zs' :=
    fun c hc => mem_dedupNat_iff.mpr (ListTests.mem_map_of hc)
  let proj : Nat → Nat := fun z =>
    match m.listed.find? (fun y => Nat.beq (O'.obs y) z) with
    | none => 0
    | some y => O.obs y
  have hProj : ∀ c, c ∈ m.listed → proj (O'.obs c) = O.obs c := by
    intro c hc
    dsimp only [proj]
    cases hFind : m.listed.find? (fun y => Nat.beq (O'.obs y) (O'.obs c)) with
    | none =>
      have hF := ListTests.find_none_iff.mp hFind c hc
      exact absurd (CoreHelpers.natBeq_true_iff.mpr rfl) (by rw [hF]; decide)
    | some y =>
      have hyMem := ListTests.mem_of_find_some hFind
      have hyEq := CoreHelpers.natBeq_true_iff.mp
        (ListTests.find_some (p := fun y => Nat.beq (O'.obs y) (O'.obs c)) hFind)
      exact hRef y hyMem c hc hyEq
  have hFiner := HeldForReading.finer_least_le m gain loss O'.obs hOnce' hCov' proj
    (HeldForReading.leastThrough m gain loss O.obs)
  have hCongr : HeldForReading.shortfall m gain loss
        (fun c => HeldForReading.leastThrough m gain loss O.obs (proj (O'.obs c))) =
      HeldForReading.shortfall m gain loss
        (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) := by
    unfold HeldForReading.shortfall
    refine total_congr_on fun c hc => ?_
    dsimp only
    rw [hProj c hc]
  exact ⟨fun s => HeldForReading.least_through m gain loss O.obs hOnce hCov s, hCongr ▸ hFiner⟩

/-! ## 4. Endogenous Boundary Interior & Optimality -/

theorem boundary_sweet_spot_sandwich {X Act : Type}
    (xs : List X) (hNe : xs ≠ []) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (hIfaceMono : ∀ O₁ O₂, classCount xs O₁ ≤ classCount xs O₂ → ifaceDraw O₁ ≤ ifaceDraw O₂)
    (O_coarse O_star O_fine : Partition X) (floor R_max : Nat)
    (hCoarseFail : ∃ x, x ∈ xs ∧ ExtLt (.fin R_max) (extAdd (.fin floor) (fiberHeadroom xs acts stepDebit O_coarse (O_coarse.obs x))))
    (hFineFail : R_max < floor + ifaceDraw O_fine)
    (hViable : ExtLe (extAdd (.fin floor) (worstTotalBurden xs acts stepDebit ifaceDraw O_star)) (.fin R_max))
    (hRefCoarse : Refines xs O_star O_coarse) :
    (∃ x, x ∈ xs ∧ ExtLt (.fin R_max) (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_coarse (O_coarse.obs x)))) ∧
    (∀ x, x ∈ xs → ExtLt (.fin R_max) (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x)))) ∧
    classCount xs O_coarse < classCount xs O_star ∧
    classCount xs O_star < classCount xs O_fine := by
  obtain ⟨xC, hxC, hFailC⟩ := hCoarseFail
  have hCoarseBurden : ∃ x, x ∈ xs ∧ ExtLt (.fin R_max)
      (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_coarse (O_coarse.obs x))) :=
    ⟨xC, hxC, extLt_of_lt_le hFailC
      (extAdd_mono (extLe_refl _) (extLe_add_right _ _))⟩
  have hFineBurden : ∀ x, x ∈ xs → ExtLt (.fin R_max)
      (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x))) := by
    intro x _
    have hGe : ExtLe (.fin (floor + ifaceDraw O_fine))
        (extAdd (.fin floor) (totalBurden xs acts stepDebit ifaceDraw O_fine (O_fine.obs x))) := by
      unfold totalBurden
      rw [← extAdd_assoc]
      change ExtLe (extAdd (.fin floor) (.fin (ifaceDraw O_fine))) _
      exact extAdd_mono (extLe_add_left floor _) (extLe_refl _)
    have hLtFine : ExtLt (.fin R_max) (.fin (floor + ifaceDraw O_fine)) :=
      CoreHelpers.natBlt_true_iff.mpr hFineFail
    exact extLt_of_lt_le hLtFine hGe
  have hStarLtFine : classCount xs O_star < classCount xs O_fine := by
    cases xs with
    | nil => exact absurd rfl hNe
    | cons x₀ rest =>
      have hx₀ : x₀ ∈ x₀ :: rest := .head _
      have hMax : ExtLe (totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x₀))
          (worstTotalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star) :=
        le_foldExtMax_of_mem
          (f := fun x => totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x)) hx₀
      have hLeR : ExtLe (extAdd (.fin floor) (totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x₀)))
          (.fin R_max) :=
        extLe_trans (extAdd_mono (extLe_refl _) hMax) hViable
      have hGeIface : ExtLe (.fin (floor + ifaceDraw O_star))
          (extAdd (.fin floor) (totalBurden (x₀ :: rest) acts stepDebit ifaceDraw O_star (O_star.obs x₀))) := by
        unfold totalBurden
        rw [← extAdd_assoc]
        change ExtLe (extAdd (.fin floor) (.fin (ifaceDraw O_star))) _
        exact extAdd_mono (extLe_add_left floor _) (extLe_refl _)
      have hFloorStar : floor + ifaceDraw O_star ≤ R_max :=
        (CoreHelpers.natBle_true_iff _ _).mp (extLe_trans hGeIface hLeR)
      have hIfaceLt : ifaceDraw O_star < ifaceDraw O_fine :=
        Naturals.le_of_add_le_add_left (k := floor)
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hFloorStar hFineFail))
      cases Nat.lt_or_ge (classCount (x₀ :: rest) O_star) (classCount (x₀ :: rest) O_fine) with
      | inl hlt => exact hlt
      | inr hge => exact absurd (hIfaceMono O_fine O_star hge) (Nat.not_le_of_lt hIfaceLt)
  have hCoarseLtStar : classCount xs O_coarse < classCount xs O_star := by
    cases Nat.lt_or_ge (classCount xs O_coarse) (classCount xs O_star) with
    | inl hlt => exact hlt
    | inr hge =>
      have hRefStar : Refines xs O_coarse O_star := refines_of_classCount_eq hRefCoarse hge
      have hMono := fiberHeadroom_mono_of_refines xs acts stepDebit O_star O_coarse hRefStar xC hxC
      have hStarViable : ExtLe (extAdd (.fin floor) (fiberHeadroom xs acts stepDebit O_star (O_star.obs xC)))
          (.fin R_max) :=
        extLe_trans (extAdd_mono (extLe_refl _)
          (extLe_trans (extLe_add_right _ (ifaceDraw O_star))
            (le_foldExtMax_of_mem
              (f := fun x => totalBurden xs acts stepDebit ifaceDraw O_star (O_star.obs x)) hxC))) hViable
      have hCoarseViable : ExtLe (extAdd (.fin floor) (fiberHeadroom xs acts stepDebit O_coarse (O_coarse.obs xC)))
          (.fin R_max) :=
        extLe_trans (extAdd_mono (extLe_refl _) hMono) hStarViable
      exact absurd hCoarseViable (extLt_not_le hFailC)
  exact ⟨hCoarseBurden, hFineBurden, hCoarseLtStar, hStarLtFine⟩

theorem pickMin_partition_optimal {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (cands : List (Partition X)) (hCands : cands ≠ []) (fallbackO : Partition X) :
    let O_opt := pickMin (worstTotalBurden xs acts stepDebit ifaceDraw) fallbackO cands
    O_opt ∈ cands ∧
    ∀ O, O ∈ cands →
      ExtLe (worstTotalBurden xs acts stepDebit ifaceDraw O_opt)
            (worstTotalBurden xs acts stepDebit ifaceDraw O) :=
  ⟨pickMin_mem _ fallbackO hCands, fun _ hO =>
    extLe_trans (pickMin_le _ fallbackO hCands) (foldExtMin_le_of_mem hO)⟩

/-! ## 5. Compositional Witness Pooling, `OpenComposition`, Rule 9 Bridges, & Shared-Reserve Gates -/

theorem prodOnt_jointFiberGain_nonneg {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (O₁ O₂ : Partition X) (x : X) (hx : x ∈ xs) :
    ExtLe (fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x))
          (fiberHeadroom xs acts stepDebit O₁ (O₁.obs x)) ∧
    (∀ v₁ v₁₂ : Nat,
      fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) = .fin v₁ →
      fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) = .fin v₁₂ →
      ∃ gain : Nat, v₁₂ + gain = v₁) := by
  have hLe := fiberHeadroom_mono_of_refines xs acts stepDebit O₁ (prodOnt O₁ O₂)
    (prodOnt_refines_left xs O₁ O₂) x hx
  refine ⟨hLe, fun v₁ v₁₂ hv₁ hv₁₂ => ?_⟩
  rw [hv₁, hv₁₂] at hLe
  obtain ⟨g, hg⟩ := le_dest ((CoreHelpers.natBle_true_iff v₁₂ v₁).mp hLe)
  exact ⟨g, hg.symm⟩

theorem redundant_witness_worsens_burden {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (ifaceDraw : Partition X → Nat) (coordDraw : Nat)
    (O₁ O₂ : Partition X) (hRedundant : Refines xs O₁ O₂) (x : X) (hx : x ∈ xs) :
    fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) =
      fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) ∧
    ExtLe (totalBurden xs acts stepDebit ifaceDraw O₁ (O₁.obs x))
          (totalBurden xs acts stepDebit (fun _ => ifaceDraw O₁ + coordDraw)
            (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x)) ∧
    (∀ v₁ : Nat, fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) = .fin v₁ →
      0 < coordDraw →
      ExtLt (totalBurden xs acts stepDebit ifaceDraw O₁ (O₁.obs x))
            (totalBurden xs acts stepDebit (fun _ => ifaceDraw O₁ + coordDraw)
              (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x))) := by
  have hSub : ∀ y, y ∈ fiber xs O₁ (O₁.obs x) →
      y ∈ fiber xs (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) := by
    intro y hy
    obtain ⟨hyXs, hy1⟩ := mem_fiber_iff.mp hy
    have hy2 : O₂.obs y = O₂.obs x := hRedundant y hyXs x hx hy1
    exact mem_fiber_iff.mpr ⟨hyXs, (congrArg (fun a => pairCode a (O₂.obs y)) hy1).trans
      (congrArg (pairCode (O₁.obs x)) hy2)⟩
  have hSame : fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) =
      fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) :=
    extLe_antisymm
      (fiberHeadroom_mono_of_refines xs acts stepDebit O₁ (prodOnt O₁ O₂)
        (prodOnt_refines_left xs O₁ O₂) x hx)
      (fiberHeadroom_mono_of_subset xs acts stepDebit hSub)
  refine ⟨hSame, ?_, ?_⟩
  · unfold totalBurden
    rw [hSame]
    exact extAdd_mono (extLe_refl _) ((CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_add_right _ _))
  · intro v₁ hv₁ hPos
    unfold totalBurden
    rw [hSame, hv₁]
    exact extAdd_fin_lt_right v₁ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) (Nat.le_refl _))

theorem complementary_xor_strict_gain_witness :
    let O₁ : Partition (Bool × Bool) := ⟨fun w => if w.1 then 1 else 0, 1⟩
    let O₂ : Partition (Bool × Bool) := ⟨fun w => if w.2 then 1 else 0, 1⟩
    fiberHeadroom xsXor actsXor xorDebit O₁ (O₁.obs (false, false)) = .fin 4 ∧
    fiberHeadroom xsXor actsXor xorDebit O₂ (O₂.obs (false, false)) = .fin 4 ∧
    fiberHeadroom xsXor actsXor xorDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs (false, false)) = .fin 0 ∧
    (∀ v₁₂ v₁ iface₁ coordDraw : Nat, v₁₂ ≤ v₁ →
      (v₁₂ + (iface₁ + coordDraw) < v₁ + iface₁ ↔ coordDraw < v₁ - v₁₂)) := by
  refine ⟨rfl, rfl, rfl, fun v₁₂ v₁ iface₁ coordDraw hLe => ?_⟩
  obtain ⟨g, hg⟩ := le_dest hLe
  subst hg
  have hSub : v₁₂ + g - v₁₂ = g := Naturals.add_sub_cancel_left v₁₂ g
  rw [hSub]
  have hEqL : v₁₂ + (iface₁ + coordDraw) = (v₁₂ + iface₁) + coordDraw :=
    (Nat.add_assoc v₁₂ iface₁ coordDraw).symm
  have hEqR : v₁₂ + g + iface₁ = (v₁₂ + iface₁) + g := by
    rw [Nat.add_assoc v₁₂ g iface₁, Nat.add_comm g iface₁, ← Nat.add_assoc]
  rw [hEqL, hEqR]
  exact Naturals.add_lt_add_left_iff

theorem openComponents_compose_preserves_kernel
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext Env : Type}
    (C₁ : OpenComposition.OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (C₂ : OpenComposition.OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext)
    {init₁ : S₁} {init₂ : S₂}
    (K₁ : OpenComposition.InterfaceContract C₁ init₁)
    (K₂ : OpenComposition.InterfaceContract C₂ init₂)
    (obs₁ : (Ext → Nat) → Obs₁) (obs₂ : (Ext → Nat) → Obs₂)
    (channel : Bool → Nat → Env → Bool)
    (G : Ext → (Ext → Nat) → Nat)
    (envDraw : Env → Ext → Nat) (envCap poolRenewal : Ext → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ k, envDraw env k ≤ envCap k)
    (x_crit warnLevel H_safe x₀ : Ext → Nat)
    (obs_detects : ∀ x k, x k < warnLevel k → K₁.warnObs (obs₁ x) ∨ K₂.warnObs (obs₂ x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ K₁.maxSilence + K₂.maxSilence →
      channel true load env = true)
    (G_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G k))
    (post_viable : ∀ k, x_crit k ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit k)
    (hPostWithin : ∀ k, (K₁.postBudgetExt k + K₂.postBudgetExt k) + envCap k ≤ poolRenewal k)
    (hPoolSafe : ∀ k, poolRenewal k ≤ H_safe k)
    (warn_margin : ∀ k, x_crit k +
      (CoreHelpers.natMax K₁.maxLag K₂.maxLag + 1) *
        ((K₁.preCapExt k + K₂.preCapExt k) + envCap k) ≤ warnLevel k)
    (init_margin : ∀ k, x_crit k +
      CoreHelpers.natMax (K₁.eta init₁) (K₂.eta init₂) *
        ((K₁.preCapExt k + K₂.preCapExt k) + envCap k) ≤ x₀ k) :
    (∀ s₁ s₂ e, K₁.K s₁ → K₂.K s₂ →
      (OpenComposition.OpenComponent.compose C₁ C₂).drawExt (s₁, s₂) e ≤
        K₁.preCapExt e + K₂.preCapExt e) ∧
    Viability.Kernel
      (OpenComposition.closedProcess (OpenComposition.OpenComponent.compose C₁ C₂)
        (OpenComposition.composeContract K₁ K₂) (fun x => (obs₁ x, obs₂ x)) channel G envDraw jointAdm)
      (OpenComposition.closedGuard (OpenComposition.OpenComponent.compose C₁ C₂)
        (OpenComposition.composeContract K₁ K₂) x_crit)
      (x₀, (init₁, init₂)) :=
  ⟨fun s₁ s₂ e h₁ h₂ =>
    ((OpenComposition.composeContract K₁ K₂).cert.within (s₁, s₂) ⟨h₁, h₂⟩).2.1 e,
   OpenComposition.compose_close_interchange C₁ C₂ K₁ K₂ obs₁ obs₂ channel G envDraw envCap
     jointAdm env_within x_crit warnLevel H_safe x₀ obs_detects channel_fires G_rises post_viable
     (fun k => Nat.le_trans (hPostWithin k) (hPoolSafe k)) warn_margin init_margin⟩

/-! ### Board Rule 9 Bridges (`PulseSiteCapDiscovery` & `DynamicSiteCapDiscovery`) -/

def pulseProbe {Handle Site : Type} (eqS : Site → Site → Bool)
    (route : Handle → Site) (q : Site → Nat) (p₀ : Handle) (probeDraw : Nat) : Probe Handle :=
  ⟨fun h => PulseSiteCapDiscovery.pulseDelta eqS route q p₀ h, probeDraw⟩

theorem pulseProbe_separates_iff {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (p₀ h : Handle) (probeDraw : Nat) :
    (pulseProbe eqS route q p₀ probeDraw).read h = 1 ↔ route p₀ = route h :=
  PulseSiteCapDiscovery.pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p₀ h

theorem pulseProbe_admissible_on_coevolution :
    let dom := [PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4.hA,
                PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4.hB_new]
    let O₀ : Partition PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4 := ⟨fun _ => 0, 0⟩
    let p := pulseProbe PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3 .hA 1
    let handleDebit : PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Handle4 → Bool → ExtNat
      | .hA, false => .fin 0 | .hA, true => .fin 4
      | .hB_old, _ => .fin 4
      | .hB_new, false => .fin 4 | .hB_new, true => .fin 0
      | .hAux, _ => .fin 4
    RefineAdmissible dom [false, true] handleDebit (fun _ => 0) 1 O₀ 2 p ∧
    (PulseSiteCapDiscovery.inferredClass PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.postHandles .hA ≠
     PulseSiteCapDiscovery.inferredClass PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3
      PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.postHandles .hB_new) := by
  refine ⟨⟨Nat.lt_succ_self 1, rfl, rfl⟩, fun hEq => ?_⟩
  have hR := (PulseSiteCapDiscovery.inferredClass_eq_iff_route_eq
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.eqSite3_iff
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.route4
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.baseQ3
    PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.postHandles
    (.head _) (.tail _ (.tail _ (.head _)))).mp hEq
  exact PulseSiteCapDiscovery.TwoPoolCoevolutionWitness.Site3.noConfusion hR

def jointLoadProbeAsProbe {Handle Site Pool : Type} (eqS : Site → Site → Bool)
    (bank : DynamicSiteCapDiscovery.MultiResourceBank Site Pool)
    (r : Handle → Site) (probeDraw : Nat) : Probe (List Handle) :=
  ⟨fun cand => if DynamicSiteCapDiscovery.jointLoadProbe eqS bank r cand then 1 else 0, probeDraw⟩

theorem dynamicProbe_admissible_and_discovers_shared_cap :
    let candOk : List DynamicSiteCapDiscovery.DynHandle := [.hA, .hAux]
    let candOver : List DynamicSiteCapDiscovery.DynHandle := [.hA, .hB_new, .hAux]
    let dom := [candOk, candOver]
    let O₀ : Partition (List DynamicSiteCapDiscovery.DynHandle) := ⟨fun _ => 0, 0⟩
    let p := jointLoadProbeAsProbe DynamicSiteCapDiscovery.eqDynSite
      DynamicSiteCapDiscovery.bankShared DynamicSiteCapDiscovery.routeStatic3 1
    let batchDebit (c : List DynamicSiteCapDiscovery.DynHandle) (useOk : Bool) : ExtNat :=
      if useOk then
        if Nat.ble c.length 2 then .fin 0 else .inf
      else
        if Nat.ble c.length 2 then .fin 4 else .fin 0
    RefineAdmissible dom [false, true] batchDebit (fun _ => 0) 1 O₀ 2 p ∧
    DynamicSiteCapDiscovery.MultiResourceAdmits DynamicSiteCapDiscovery.bankShared
      (DynamicSiteCapDiscovery.handleLoadAt DynamicSiteCapDiscovery.eqDynSite
        DynamicSiteCapDiscovery.routeStatic3 candOk) ∧
    ¬ DynamicSiteCapDiscovery.MultiResourceAdmits DynamicSiteCapDiscovery.bankShared
      (DynamicSiteCapDiscovery.handleLoadAt DynamicSiteCapDiscovery.eqDynSite
        DynamicSiteCapDiscovery.routeStatic3 candOver) ∧
    (∀ switchDraw, DynamicSiteCapDiscovery.DrawInInterval
      DynamicSiteCapDiscovery.dynDrawLo DynamicSiteCapDiscovery.dynDrawHi switchDraw false true →
      Viability.Kernel
        (OpenEndedComposition.switchoverClosedProcess DynamicSiteCapDiscovery.dynFamily
          DynamicSiteCapDiscovery.dynAllow switchDraw)
        (OpenEndedComposition.epochClosedGuard DynamicSiteCapDiscovery.dynFamily true)
        (OpenEndedComposition.switchoverReserve switchDraw false true (fun _ => 8), ⟨true, ⟨(), (1 : Nat)⟩⟩)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · exact (DynamicSiteCapDiscovery.jointLoadProbe_true_iff_multiResourceAdmits
      DynamicSiteCapDiscovery.eqDynSite_iff DynamicSiteCapDiscovery.bankShared
      DynamicSiteCapDiscovery.routeStatic3 [.hA, .hAux]).mp
      (DynamicSiteCapDiscovery.dynamicDiscovery_discharges_minimax_switchover_kernel).2.2.1
  · intro hAdm
    have hT := (DynamicSiteCapDiscovery.jointLoadProbe_true_iff_multiResourceAdmits
      DynamicSiteCapDiscovery.eqDynSite_iff DynamicSiteCapDiscovery.bankShared
      DynamicSiteCapDiscovery.routeStatic3 [.hA, .hB_new, .hAux]).mpr hAdm
    exact Bool.noConfusion (hT.symm.trans
      (DynamicSiteCapDiscovery.dynamicDiscovery_discharges_minimax_switchover_kernel).2.2.2.1)
  · intro switchDraw hIn
    exact (DynamicSiteCapDiscovery.dynamicDiscovery_discharges_minimax_switchover_kernel.2.2.2.2.2
      switchDraw hIn).2.1

/-! ### Renewal-First Shared-Reserve Process (`SharedPoolProcess`) -/

structure SharedPoolParams where
  floor : Nat
  R₀ : Nat
  Y : Nat
  d₁ : Nat
  d₂ : Nat
  c₂ : Nat

def SharedPoolProcess (step : Nat → Nat) : Generative.Process Nat Unit :=
  Viability.disturbed (fun R (_ : Unit) => step R) (fun _ => True)

abbrev postProposalHeadroomGate (R floor Y d₁ d₂ c₂ : Nat) : Bool :=
  HandoffOptionEntry.postProposalGateAccept (R + Y + c₂) floor d₁ d₂

def sharedOrbitUncond (sp : SharedPoolParams) : Nat → Nat
  | 0 => sp.R₀
  | t + 1 => (sharedOrbitUncond sp t + sp.Y + sp.c₂) - (sp.d₁ + sp.d₂)

def sharedOrbitUncond_shift (sp : SharedPoolParams) : ∀ t : Nat,
    sharedOrbitUncond sp (t + 1) =
      sharedOrbitUncond { sp with R₀ := (sp.R₀ + sp.Y + sp.c₂) - (sp.d₁ + sp.d₂) } t
  | 0 => rfl
  | t + 1 => congrArg (fun r => (r + sp.Y + sp.c₂) - (sp.d₁ + sp.d₂))
      (sharedOrbitUncond_shift sp t)

theorem sharedPool_uncond_breaches_aux (floor Y d₁ d₂ c₂ : Nat)
    (hFloor : 0 < floor) (hDrain : Y + c₂ < d₁ + d₂) :
    ∀ (m R : Nat), R < floor + m * ((d₁ + d₂) - (Y + c₂)) →
      ∃ t : Nat, t ≤ m ∧
        sharedOrbitUncond ⟨floor, R, Y, d₁, d₂, c₂⟩ t < floor
  | 0, R, hLt => by
    rw [Nat.zero_mul, Nat.add_zero] at hLt
    exact ⟨0, Nat.le_refl 0, hLt⟩
  | m + 1, R, hLt => by
    cases Nat.lt_or_ge R floor with
    | inl hNow => exact ⟨0, Nat.zero_le _, hNow⟩
    | inr hGe =>
      let R₁ := (R + Y + c₂) - (d₁ + d₂)
      cases Nat.lt_or_ge R₁ floor with
      | inl hNext => exact ⟨1, Nat.succ_le_succ (Nat.zero_le m), hNext⟩
      | inr hNextGe =>
        let Δ := (d₁ + d₂) - (Y + c₂)
        have hPosR₁ : 0 < R₁ := Nat.lt_of_lt_of_le hFloor hNextGe
        have hSumLe : d₁ + d₂ ≤ R + Y + c₂ := by
          cases Nat.lt_or_ge (R + Y + c₂) (d₁ + d₂) with
          | inl hSmall =>
            have hZ : R₁ = 0 := sub_eq_zero_of_le (Nat.le_of_lt hSmall)
            rw [hZ] at hPosR₁
            exact absurd hPosR₁ (Nat.lt_irrefl 0)
          | inr hOk => exact hOk
        have hStepEq : R₁ + Δ = R := by
          have h1 : R₁ + (d₁ + d₂) = R + (Y + c₂) := by
            dsimp only [R₁]
            rw [Nat.add_assoc R Y c₂] at hSumLe ⊢
            exact Naturals.sub_add_cancel hSumLe
          have h2 : (R₁ + Δ) + (Y + c₂) = R + (Y + c₂) := by
            rw [Nat.add_right_comm R₁ Δ (Y + c₂), Nat.add_assoc,
                Naturals.add_sub_of_le (Nat.le_of_lt hDrain)]
            exact h1
          exact add_right_cancel (Y + c₂) h2
        have hLtNext : R₁ < floor + m * Δ := by
          have hRhs : floor + (m + 1) * Δ = (floor + m * Δ) + Δ := by
            rw [Nat.succ_mul, Nat.add_assoc]
          rw [hRhs, ← hStepEq] at hLt
          exact le_of_add_le_add_right Δ (Nat.add_right_comm R₁ Δ 1 ▸ hLt)
        obtain ⟨t, htLe, htBreach⟩ := sharedPool_uncond_breaches_aux floor Y d₁ d₂ c₂ hFloor hDrain m R₁ hLtNext
        refine ⟨t + 1, Nat.succ_le_succ htLe, ?_⟩
        rw [sharedOrbitUncond_shift]
        exact htBreach

theorem sharedPool_uncond_breaches (sp : SharedPoolParams)
    (hFloor : 0 < sp.floor) (hDrain : sp.Y + sp.c₂ < sp.d₁ + sp.d₂) :
    ∃ t : Nat, t ≤ (sp.R₀ - sp.floor) / ((sp.d₁ + sp.d₂) - (sp.Y + sp.c₂)) + 1 ∧
      sharedOrbitUncond sp t < sp.floor := by
  let Δ := (sp.d₁ + sp.d₂) - (sp.Y + sp.c₂)
  have hΔ : 0 < Δ := SupportGated.sub_pos_of_lt hDrain
  let q := (sp.R₀ - sp.floor) / Δ
  have hDecomp := CoreHelpers.div_mod_decomp hΔ (sp.R₀ - sp.floor)
  have hDiffLt : sp.R₀ - sp.floor < (q + 1) * Δ := by
    have h1 : q * Δ + (sp.R₀ - sp.floor) % Δ < q * Δ + Δ := Nat.add_lt_add_left hDecomp.2 (q * Δ)
    rw [← hDecomp.1, ← Nat.succ_mul q Δ] at h1
    exact h1
  have hLt : sp.R₀ < sp.floor + (q + 1) * Δ := by
    cases Nat.lt_or_ge sp.R₀ sp.floor with
    | inl h => exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    | inr hGe =>
      have hAdd := Nat.add_lt_add_left hDiffLt sp.floor
      rwa [Naturals.add_sub_of_le hGe] at hAdd
  exact sharedPool_uncond_breaches_aux sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ hFloor hDrain (q + 1) sp.R₀ hLt

def postProposalPoolStep (floor Y d₁ d₂ c₂ R : Nat) : Nat :=
  if postProposalHeadroomGate R floor Y d₁ d₂ c₂ then
    (R + Y + c₂) - (d₁ + d₂)
  else
    (R + Y) - d₁

def postProposalOrbit (sp : SharedPoolParams) : Nat → Nat
  | 0 => sp.R₀
  | t + 1 => postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ (postProposalOrbit sp t)

theorem postProposalHeadroomGate_preserves_floor (sp : SharedPoolParams)
    (hInit : sp.floor ≤ sp.R₀) (hSolo : sp.d₁ ≤ sp.Y) :
    (∀ R, postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
      sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂) ∧
    Viability.Kernel
      (SharedPoolProcess (postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.floor ≤ R) sp.R₀ ∧
    (∀ t : Nat, sp.floor ≤ postProposalOrbit sp t) := by
  have hGateIff : ∀ R,
      postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
        sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂ :=
    fun R => HandoffOptionEntry.post_proposal_revocable_gate_retains_all (R + sp.Y + sp.c₂) sp.floor sp.d₁ sp.d₂
  have hCert : Viability.Certificate
      (SharedPoolProcess (postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.floor ≤ R) (fun R => sp.floor ≤ R) := by
    refine Viability.certificate_disturbed_iff.mpr ⟨fun _ h => h, fun R _ _ hR => ?_⟩
    unfold postProposalPoolStep
    cases hG : postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ with
    | true =>
      rw [if_pos rfl]
      have hSum := (hGateIff R).mp hG
      rw [Nat.add_assoc sp.floor sp.d₁ sp.d₂] at hSum
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor (sp.d₁ + sp.d₂) ▸ hSum)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      have h1 : sp.floor + sp.d₁ ≤ R + sp.Y := Nat.add_le_add hR hSolo
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor sp.d₁ ▸ h1)
  have hKern := hCert.kernel hInit
  have hOrb : ∀ t, sp.floor ≤ postProposalOrbit sp t := by
    intro t
    induction t with
    | zero => exact hInit
    | succ t ih =>
      unfold postProposalOrbit postProposalPoolStep
      cases hG : postProposalHeadroomGate (postProposalOrbit sp t) sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ with
      | true =>
        rw [if_pos rfl]
        have hSum := (hGateIff (postProposalOrbit sp t)).mp hG
        rw [Nat.add_assoc sp.floor sp.d₁ sp.d₂] at hSum
        exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor (sp.d₁ + sp.d₂) ▸ hSum)
      | false =>
        rw [if_neg (fun ht => Bool.noConfusion ht)]
        exact Naturals.le_sub_of_add_le (Nat.add_comm sp.floor sp.d₁ ▸ Nat.add_le_add ih hSolo)
  exact ⟨hGateIff, hKern, hOrb⟩

theorem openComponents_sharedPool_gate_bridge
    {S₁ S₂ Obs₁ Obs₂ Dist₁ Dist₂ Int₁ Int₂ Ext : Type}
    (C₁ : OpenComposition.OpenComponent S₁ Obs₁ Dist₁ Int₁ Ext)
    (C₂ : OpenComposition.OpenComponent S₂ Obs₂ Dist₂ Int₂ Ext)
    {init₁ : S₁} {init₂ : S₂}
    (K₁ : OpenComposition.InterfaceContract C₁ init₁)
    (K₂ : OpenComposition.InterfaceContract C₂ init₂)
    (e : Ext) (floor R₀ Y c₂ : Nat)
    (hInit : floor ≤ R₀) (hSolo : K₁.preCapExt e ≤ Y) :
    let sp : SharedPoolParams := ⟨floor, R₀, Y, K₁.preCapExt e, K₂.preCapExt e, c₂⟩
    Viability.Kernel
      (SharedPoolProcess (postProposalPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => floor ≤ R) R₀ ∧
    (∀ R s₁ s₂, K₁.K s₁ → K₂.K s₂ →
      postProposalHeadroomGate R floor Y (K₁.preCapExt e) (K₂.preCapExt e) c₂ = true →
      floor ≤ (R + Y + c₂) - (OpenComposition.OpenComponent.compose C₁ C₂).drawExt (s₁, s₂) e) ∧
    (∀ R s₁, K₁.K s₁ → floor ≤ R → floor ≤ (R + Y) - C₁.drawExt s₁ e) := by
  let sp : SharedPoolParams := ⟨floor, R₀, Y, K₁.preCapExt e, K₂.preCapExt e, c₂⟩
  have hPost := postProposalHeadroomGate_preserves_floor sp hInit hSolo
  refine ⟨hPost.2.1, fun R s₁ s₂ h₁ h₂ hGate => ?_, fun R s₁ h₁ hR => ?_⟩
  · have hSum : floor + (K₁.preCapExt e + K₂.preCapExt e) ≤ R + Y + c₂ := by
      have hG := (hPost.1 R).mp hGate
      dsimp only [sp] at hG
      rw [Nat.add_assoc] at hG
      exact hG
    have hDraw : (OpenComposition.OpenComponent.compose C₁ C₂).drawExt (s₁, s₂) e ≤
        K₁.preCapExt e + K₂.preCapExt e :=
      ((OpenComposition.composeContract K₁ K₂).cert.within (s₁, s₂) ⟨h₁, h₂⟩).2.1 e
    exact Naturals.le_sub_of_add_le
      (Nat.add_comm floor _ ▸ Nat.le_trans (Nat.add_le_add_left hDraw floor) hSum)
  · have hDraw₁ : C₁.drawExt s₁ e ≤ Y := Nat.le_trans ((K₁.cert.within s₁ h₁).2.1 e) hSolo
    exact Naturals.le_sub_of_add_le (Nat.add_comm floor _ ▸ Nat.add_le_add hR hDraw₁)

def strictNonDrainGate (R floor Y d₁ d₂ c₂ : Nat) : Bool :=
  postProposalHeadroomGate R floor Y d₁ d₂ c₂ && Nat.ble d₂ c₂

def strictNonDrainPoolStep (floor Y d₁ d₂ c₂ R : Nat) : Nat :=
  if strictNonDrainGate R floor Y d₁ d₂ c₂ then
    (R + Y + c₂) - (d₁ + d₂)
  else
    (R + Y) - d₁

def strictNonDrainOrbit (sp : SharedPoolParams) : Nat → Nat
  | 0 => sp.R₀
  | t + 1 => strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ (strictNonDrainOrbit sp t)

theorem strictNonDrainGate_rejects_net_drain (sp : SharedPoolParams)
    (hInit : sp.floor ≤ sp.R₀) (hSolo : sp.d₁ ≤ sp.Y) :
    (∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
      sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂ ∧ sp.d₂ ≤ sp.c₂) ∧
    (sp.c₂ < sp.d₂ → ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false ∧
      strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ R = (R + sp.Y) - sp.d₁) ∧
    Viability.Kernel
      (SharedPoolProcess (strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) sp.R₀ ∧
    (∀ t : Nat, sp.R₀ ≤ strictNonDrainOrbit sp t ∧ sp.floor ≤ strictNonDrainOrbit sp t) := by
  have hIff : ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = true ↔
      sp.floor + sp.d₁ + sp.d₂ ≤ R + sp.Y + sp.c₂ ∧ sp.d₂ ≤ sp.c₂ := by
    intro R
    unfold strictNonDrainGate
    exact ListTests.and_true_iff.trans
      (and_congr (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _)
        (CoreHelpers.natBle_true_iff _ _))
  have hRej : sp.c₂ < sp.d₂ → ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false ∧
      strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ R = (R + sp.Y) - sp.d₁ := by
    intro hDrain R
    have hF : strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false := by
      unfold strictNonDrainGate
      rw [(CoreHelpers.natBle_false_iff sp.d₂ sp.c₂).mpr hDrain]
      cases postProposalHeadroomGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ <;> rfl
    refine ⟨hF, ?_⟩
    unfold strictNonDrainPoolStep
    rw [hF, if_neg (fun ht => Bool.noConfusion ht)]
  have hStepMono : ∀ R, sp.R₀ ≤ R → sp.R₀ ≤ strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ R := by
    intro R hR
    unfold strictNonDrainPoolStep
    cases hG : strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ with
    | true =>
      rw [if_pos rfl]
      have hd2 := ((hIff R).mp hG).2
      have hSum : sp.R₀ + (sp.d₁ + sp.d₂) ≤ R + (sp.Y + sp.c₂) :=
        Nat.add_le_add hR (Nat.add_le_add hSolo hd2)
      rw [← Nat.add_assoc R sp.Y sp.c₂] at hSum
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.R₀ (sp.d₁ + sp.d₂) ▸ hSum)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact Naturals.le_sub_of_add_le (Nat.add_comm sp.R₀ sp.d₁ ▸ Nat.add_le_add hR hSolo)
  have hCert : Viability.Certificate
      (SharedPoolProcess (strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
      (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun R _ _ ⟨hR, _⟩ =>
        have hNext := hStepMono R hR
        ⟨hNext, Nat.le_trans hInit hNext⟩⟩
  have hOrb : ∀ t, sp.R₀ ≤ strictNonDrainOrbit sp t ∧ sp.floor ≤ strictNonDrainOrbit sp t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl _, hInit⟩
    | succ t ih =>
      have hNext := hStepMono (strictNonDrainOrbit sp t) ih.1
      exact ⟨hNext, Nat.le_trans hInit hNext⟩
  exact ⟨hIff, hRej, hCert.kernel ⟨Nat.le_refl _, hInit⟩, hOrb⟩

/-! ## 6. `not_entails` Firewall from an Inhabited Statement -/


structure GenViabilitySystem (X Act : Type) where
  P : Plant X Act
  xs : List X
  acts : List Act
  ifaceDraw : Partition X → Nat
  probes : List (Probe X)
  fallback : Act
  O₀ : Partition X
  x₀ : X
  res₀ : Nat

def ClosedLoopKeepsFloorAndSplits {X Act : Type} (sys : GenViabilitySystem X Act) : Prop :=
  sys.xs ≠ [] ∧
  sys.acts ≠ [] ∧
  sys.fallback ∈ sys.acts ∧
  sys.x₀ ∈ sys.xs ∧
  (∀ x, x ∈ sys.xs → ∀ a, a ∈ sys.acts → sys.P.next x a ∈ sys.xs) ∧
  (∃ Inv : ClosedState X → Prop,
    InductiveRenewSafe sys.P sys.xs sys.acts sys.ifaceDraw sys.probes sys.fallback Inv ∧
    Inv (initClosedState sys.O₀ sys.x₀ sys.res₀)) ∧
  Viability.Kernel
    (closedLoopProcess sys.P sys.xs sys.acts sys.ifaceDraw sys.probes sys.fallback)
    (fun st => sys.P.floor ≤ st.res)
    (initClosedState sys.O₀ sys.x₀ sys.res₀) ∧
  (∃ t : Nat,
    1 ≤ (closedLoopTrace sys.P sys.xs sys.acts sys.ifaceDraw sys.probes sys.fallback sys.O₀ sys.x₀ sys.res₀ t).splitsTaken)

section FirewallWitness

def f3_0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def f3_1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def f3_2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

def xs3 : List (Fin 3) := [f3_0, f3_1, f3_2]
def acts2 : List Bool := [false, true]

def phasePlant : Plant (Fin 3) Bool where
  next x _ := match x.val with | 0 => f3_2 | 1 => f3_1 | _ => f3_2
  stepDraw x a := match x.val, a with
    | 0, _ => 0
    | 1, false => 0
    | 1, true => 5
    | _, false => 5
    | _, true => 0
  renewal x a := match x.val, a with
    | 0, false => 3
    | 0, true => 0
    | 1, false => 4
    | 1, true => 0
    | _, false => 0
    | _, true => 4
  infeasible x a := match x.val with
    | 0 => a
    | _ => false
  floor := 1

def phaseIface (O : Partition (Fin 3)) : Nat :=
  if Nat.ble (classCount xs3 O) 2 then 0 else 4

def phaseO₀ : Partition (Fin 3) :=
  ⟨fun x => match x.val with | 0 => 0 | 1 => 1 | _ => 1, 2⟩

def phaseProbe : Probe (Fin 3) :=
  ⟨fun x => match x.val with | 2 => 1 | _ => 0, 1⟩

def phaseOFine : Partition (Fin 3) := splitBy phaseO₀ phaseProbe

def phaseInv (st : ClosedState (Fin 3)) : Prop :=
  (st.x = f3_0 ∧ st.O = phaseO₀ ∧ 4 ≤ st.res ∧
    st.hist = [⟨0, st.res, none⟩]) ∨
  ((st.x = f3_1 ∨ st.x = f3_2) ∧ st.O = phaseO₀ ∧ 7 ≤ st.res ∧
    ∃ tail, st.hist = ⟨1, st.res, none⟩ :: tail) ∨
  ((st.x = f3_1 ∨ st.x = f3_2) ∧ st.O = phaseOFine ∧ 6 ≤ st.res ∧
    ∃ tail, st.hist = ⟨phaseOFine.obs st.x, st.res, none⟩ :: tail)

def phaseSys : GenViabilitySystem (Fin 3) Bool where
  P := phasePlant
  xs := xs3
  acts := acts2
  ifaceDraw := phaseIface
  probes := [phaseProbe]
  fallback := false
  O₀ := phaseO₀
  x₀ := f3_0
  res₀ := 4

theorem phase_probe_none_at_0 (r : Nat) :
    selectProbe xs3 acts2 phasePlant.stepDebit phaseIface 1 phaseO₀ [phaseProbe] [⟨0, r, none⟩] = none :=
  rfl

theorem phase_probe_some_at_1 (r : Nat) (hr : 6 ≤ r) (tail : ReceiptHistory) :
    selectProbe xs3 acts2 phasePlant.stepDebit phaseIface 1 phaseO₀ [phaseProbe] (⟨1, r, none⟩ :: tail) =
      some (0, phaseProbe) := by
  have hBle : Nat.ble 6 r = true := (CoreHelpers.natBle_true_iff 6 r).mpr hr
  show (if true && true && Nat.ble (1 + 1 + (0 + 4)) r then some (0, phaseProbe) else none) =
    some (0, phaseProbe)
  change (if true && true && Nat.ble 6 r then some (0, phaseProbe) else none) = some (0, phaseProbe)
  rw [hBle]
  rfl

theorem phase_probe_none_at_fine (x : Fin 3) (hx : x = f3_1 ∨ x = f3_2) (r : Nat) (tail : ReceiptHistory) :
    selectProbe xs3 acts2 phasePlant.stepDebit phaseIface 1 phaseOFine [phaseProbe]
      (⟨phaseOFine.obs x, r, none⟩ :: tail) = none := by
  rcases hx with rfl | rfl <;> rfl

theorem phaseInv_inductive :
    InductiveRenewSafe phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseInv := by
  have hIface0 : phaseIface phaseO₀ = 0 := rfl
  have hIfaceFine : phaseIface phaseOFine = 4 := rfl
  have hAct0 : selectAction xs3 acts2 phasePlant.stepDebit phaseO₀ 0 false = false := rfl
  have hAct1 : selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (phaseOFine.obs f3_1) false = false := rfl
  have hAct2 : selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (phaseOFine.obs f3_2) false = true := rfl
  have hSplit : splitBy phaseO₀ phaseProbe = phaseOFine := rfl
  have hCode1 : pairCode 1 (phaseProbe.read f3_1) = phaseOFine.obs f3_1 := rfl
  have hCode2 : pairCode 1 (phaseProbe.read f3_2) = phaseOFine.obs f3_2 := rfl
  refine ⟨fun st hInv => ?_, fun st hInv => ?_, fun st hInv => ?_⟩
  · rcases hInv with ⟨hx, hO, hRes, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩
    · unfold SafeConfigSet
      rw [hx, hO, hH]
      exact ⟨.head _, rfl, rfl, (CoreHelpers.natBle_true_iff 1 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      rcases hx with hx1 | hx2
      · rw [hx1]; exact ⟨.tail _ (.head _), rfl, rfl, (CoreHelpers.natBle_true_iff 6 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
      · rw [hx2]; exact ⟨.tail _ (.tail _ (.head _)), rfl, rfl, (CoreHelpers.natBle_true_iff 6 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      rcases hx with hx1 | hx2
      · rw [hx1]; exact ⟨.tail _ (.head _), rfl, rfl, (CoreHelpers.natBle_true_iff 5 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
      · rw [hx2]; exact ⟨.tail _ (.tail _ (.head _)), rfl, rfl, (CoreHelpers.natBle_true_iff 5 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
  · rcases hInv with ⟨hx, hO, hRes, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_0 st.res
      dsimp only
      rw [hSel, hx, hO, hH]
      dsimp only [latestObsClass, probeDebitOf]
      rw [hAct0, hIface0]
      exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
    · have h6 : 6 ≤ st.res := Nat.le_trans (by decide) hRes
      have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist =
          some (0, phaseProbe) := by
        rw [hO, hH]; exact phase_probe_some_at_1 st.res h6 tail
      dsimp only
      rw [hSel, hO, hH]
      dsimp only [latestObsClass, probeDebitOf]
      change phasePlant.infeasible st.x (selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (pairCode 1 (phaseProbe.read st.x)) false) = false ∧
        phasePlant.floor + phasePlant.stepDraw st.x (selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (pairCode 1 (phaseProbe.read st.x)) false) +
          phaseIface phaseOFine + phaseProbe.probeDraw ≤ st.res
      rcases hx with hx1 | hx2
      · rw [hx1, hCode1, hAct1, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
      · rw [hx2, hCode2, hAct2, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_fine st.x hx st.res tail
      dsimp only
      rw [hSel, hO, hH]
      dsimp only [latestObsClass, probeDebitOf]
      rcases hx with hx1 | hx2
      · rw [hx1, hAct1, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
      · rw [hx2, hAct2, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
  · rcases hInv with ⟨hx, hO, hRes, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_0 st.res
      unfold closedLoopStep
      rw [hSel, hx, hO, hH]
      dsimp only [latestObsClass]
      rw [hAct0, hIface0]
      refine .inr (.inl ⟨.inr rfl, rfl, ?_, _, rfl⟩)
      change 7 ≤ (st.res - (0 + 0)) + 3
      exact Nat.add_le_add_right hRes 3
    · have h6 : 6 ≤ st.res := Nat.le_trans (by decide) hRes
      have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist =
          some (0, phaseProbe) := by
        rw [hO, hH]; exact phase_probe_some_at_1 st.res h6 tail
      unfold closedLoopStep
      rw [hSel, hO, hH]
      dsimp only [latestObsClass]
      rcases hx with hx1 | hx2
      · rw [hx1, hSplit, hCode1, hAct1, hIfaceFine]
        refine .inr (.inr ⟨.inl rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (1 + 0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4
      · rw [hx2, hSplit, hCode2, hAct2, hIfaceFine]
        refine .inr (.inr ⟨.inr rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (1 + 0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_fine st.x hx st.res tail
      unfold closedLoopStep
      rw [hSel, hO, hH]
      dsimp only [latestObsClass]
      rcases hx with hx1 | hx2
      · rw [hx1, hAct1, hIfaceFine]
        refine .inr (.inr ⟨.inl rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4
      · rw [hx2, hAct2, hIfaceFine]
        refine .inr (.inr ⟨.inr rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4

theorem closedLoopKeepsFloorAndSplits_phaseSys :
    ClosedLoopKeepsFloorAndSplits phaseSys ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [] false phaseO₀ f3_0 4 3).res < phasePlant.floor := by
  have hInit : phaseInv (initClosedState phaseO₀ f3_0 4) := .inl ⟨rfl, rfl, Nat.le_refl 4, rfl⟩
  have hClosed : ∀ x, x ∈ xs3 → ∀ a, a ∈ acts2 → phasePlant.next x a ∈ xs3 := by
    intro x _ a _
    dsimp only [phasePlant]
    cases hx : x.val with
    | zero => exact .tail _ (.tail _ (.head _))
    | succ k => cases k with
      | zero => exact .tail _ (.head _)
      | succ _ => exact .tail _ (.tail _ (.head _))
  have hRes := headroom_gated_refinement_bound_and_kernel phasePlant xs3
    acts2 phaseIface [phaseProbe] phaseO₀ f3_0 4 false
    phaseInv phaseInv_inductive hInit
  have hLaw : ClosedLoopKeepsFloorAndSplits phaseSys :=
    ⟨by decide, by decide, .head _, .head _, hClosed, ⟨phaseInv, phaseInv_inductive, hInit⟩,
     hRes.2.2, ⟨2, by decide⟩⟩
  exact ⟨hLaw, by decide⟩

theorem generative_viability_not_entails {F Pos : Type}
    (p : Pos) (f : F) (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f') :
    (ClosedLoopKeepsFloorAndSplits phaseSys ∧
      Rival (Pos := Pos) (F := F) (bounded region) ∧
      ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) ∧
    ¬ (∀ sys' : GenViabilitySystem (Fin 3) Bool,
        ClosedLoopKeepsFloorAndSplits sys' → ∀ sig : Pos → Nat → F → Prop, Unrestricted sig) :=
  ⟨Becoming.dynamicsLaw_admits_rival closedLoopKeepsFloorAndSplits_phaseSys.1 outside,
   Becoming.dynamicsLaw_cannot_entail_unrestricted closedLoopKeepsFloorAndSplits_phaseSys.1 p f⟩

end FirewallWitness

/-! ## 7. Concrete Falsifier Witnesses (`C1–C3`) -/

section ConcreteFalsifiers

def f2_0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def f2_1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
def xs2 : List (Fin 2) := [f2_0, f2_1]

def c1Debit (x : Fin 3) (a : Bool) : ExtNat :=
  match x.val, a with
  | 0, false => .fin 1 | 0, true => .fin 5
  | 1, false => .fin 1 | 1, true => .fin 5
  | _, false => .fin 5 | _, true => .fin 1

def c1Iface (O : Partition (Fin 3)) : Nat :=
  let k := classCount xs3 O
  if Nat.ble k 1 then 0 else if Nat.ble k 2 then 1 else 4

def c1OCoarse : Partition (Fin 3) := ⟨fun _ => 0, 1⟩
def c1OStar : Partition (Fin 3) := ⟨fun x => match x.val with | 0 => 0 | 1 => 0 | _ => 1, 2⟩
def c1OFine : Partition (Fin 3) := ⟨fun x => match x.val with | 0 => 0 | 1 => 1 | _ => 2, 3⟩

theorem c1_coarse_viable_fine_sandwich :
    (∃ x, x ∈ xs3 ∧ ExtLt (.fin 4) (extAdd (.fin 1) (totalBurden xs3 acts2 c1Debit c1Iface c1OCoarse (c1OCoarse.obs x)))) ∧
    (∀ x, x ∈ xs3 → ExtLt (.fin 4) (extAdd (.fin 1) (totalBurden xs3 acts2 c1Debit c1Iface c1OFine (c1OFine.obs x)))) ∧
    classCount xs3 c1OCoarse < classCount xs3 c1OStar ∧
    classCount xs3 c1OStar < classCount xs3 c1OFine ∧
    extAdd (.fin 1) (worstTotalBurden xs3 acts2 c1Debit c1Iface c1OStar) = .fin 3 := by
  have hMono : ∀ O₁ O₂, classCount xs3 O₁ ≤ classCount xs3 O₂ → c1Iface O₁ ≤ c1Iface O₂ := by
    intro O₁ O₂ hLe
    unfold c1Iface
    dsimp only
    cases h1a : Nat.ble (classCount xs3 O₁) 1 with
    | true => exact Nat.zero_le _
    | false =>
      cases h1b : Nat.ble (classCount xs3 O₂) 1 with
      | true =>
        have hA := (CoreHelpers.natBle_false_iff _ _).mp h1a
        have hB := (CoreHelpers.natBle_true_iff _ _).mp h1b
        exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
      | false =>
        cases h2a : Nat.ble (classCount xs3 O₁) 2 with
        | true =>
          cases Nat.ble (classCount xs3 O₂) 2 with
          | true => exact Nat.le_refl 1
          | false => exact Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_refl 4)
        | false =>
          cases h2b : Nat.ble (classCount xs3 O₂) 2 with
          | true =>
            have hA := (CoreHelpers.natBle_false_iff _ _).mp h2a
            have hB := (CoreHelpers.natBle_true_iff _ _).mp h2b
            exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
          | false => exact Nat.le_refl 4
  have hSw := boundary_sweet_spot_sandwich xs3 (by decide) acts2 c1Debit c1Iface hMono
    c1OCoarse c1OStar c1OFine 1 4
    ⟨f3_0, .head _, rfl⟩ (Nat.lt_succ_self 4) rfl
    (fun x hx y hy h => by
      rcases ListTests.mem_cons_iff.mp hx with rfl | hx1
      · rcases ListTests.mem_cons_iff.mp hy with rfl | hy1
        · rfl
        · rcases ListTests.mem_cons_iff.mp hy1 with rfl | hy2
          · rfl
          · rw [ListTests.mem_singleton_iff.mp hy2] at h; exact absurd h (by decide)
      · rcases ListTests.mem_cons_iff.mp hx1 with rfl | hx2
        · rcases ListTests.mem_cons_iff.mp hy with rfl | hy1
          · rfl
          · rcases ListTests.mem_cons_iff.mp hy1 with rfl | hy2
            · rfl
            · rw [ListTests.mem_singleton_iff.mp hy2] at h; exact absurd h (by decide)
        · rw [ListTests.mem_singleton_iff.mp hx2] at h ⊢
          rcases ListTests.mem_cons_iff.mp hy with rfl | hy1
          · exact absurd h (by decide)
          · rcases ListTests.mem_cons_iff.mp hy1 with rfl | hy2
            · exact absurd h (by decide)
            · rw [ListTests.mem_singleton_iff.mp hy2])
  exact ⟨hSw.1, hSw.2.1, hSw.2.2.1, hSw.2.2.2, rfl⟩

def c2Probe : Probe (Fin 2) := ⟨fun x => match x.val with | 0 => 0 | _ => 1, 2⟩
def c2O₀ : Partition (Fin 2) := ⟨fun _ => 0, 1⟩
def c2Debit (x : Fin 2) (a : Bool) : ExtNat :=
  match x.val, a with
  | 0, false => .fin 1 | 0, true => .fin 5
  | _, false => .fin 5 | _, true => .fin 1
def c2Iface (O : Partition (Fin 2)) : Nat := if Nat.ble (classCount xs2 O) 1 then 0 else 2

theorem c2_floor_aware_gate_separates_reserves :
    selectProbe xs2 acts2 c2Debit c2Iface 1 c2O₀ [c2Probe] [⟨0, 6, none⟩] = some (0, c2Probe) ∧
    selectProbe xs2 acts2 c2Debit c2Iface 1 c2O₀ [c2Probe] [⟨0, 5, none⟩] = none ∧
    selectProbe xs2 acts2 c2Debit c2Iface 1 c2O₀ [c2Probe] [⟨0, 4, none⟩] = none :=
  ⟨rfl, rfl, rfl⟩

def c3Pool : SharedPoolParams := ⟨2, 5, 3, 2, 2, 0⟩

theorem c3_duplicate_vs_complementary_and_shared_pool_gates :
    let O₁ : Partition (Fin 2) := ⟨fun x => match x.val with | 0 => 0 | _ => 1, 1⟩
    let O_dup : Partition (Fin 2) := ⟨fun x => match x.val with | 0 => 10 | _ => 20, 1⟩
    let dupDebit : Fin 2 → Unit → ExtNat := fun _ _ => .fin 1
    (totalBurden xs2 [()] dupDebit (fun _ => 1) O₁ 0 = .fin 2 ∧
     totalBurden xs2 [()] dupDebit (fun _ => 1 + 1) (prodOnt O₁ O_dup) ((prodOnt O₁ O_dup).obs f2_0) = .fin 3) ∧
    (sharedOrbitUncond c3Pool 0 = 5 ∧ sharedOrbitUncond c3Pool 1 = 4 ∧
     sharedOrbitUncond c3Pool 2 = 3 ∧ sharedOrbitUncond c3Pool 3 = 2 ∧
     sharedOrbitUncond c3Pool 4 = 1 ∧ sharedOrbitUncond c3Pool 4 < c3Pool.floor) ∧
    (postProposalOrbit c3Pool 0 = 5 ∧ postProposalOrbit c3Pool 3 = 2 ∧
     postProposalOrbit c3Pool 4 = 3 ∧ postProposalOrbit c3Pool 5 = 2 ∧
     ∀ t, c3Pool.floor ≤ postProposalOrbit c3Pool t) ∧
    (strictNonDrainOrbit c3Pool 0 = 5 ∧ strictNonDrainOrbit c3Pool 1 = 6 ∧
     ∀ t, c3Pool.R₀ ≤ strictNonDrainOrbit c3Pool t) := by
  have hPost := (postProposalHeadroomGate_preserves_floor c3Pool (by decide) (by decide)).2.2
  have hStrict := (strictNonDrainGate_rejects_net_drain c3Pool (by decide) (by decide)).2.2.2
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩,
    ⟨rfl, rfl, rfl, rfl, hPost⟩, ⟨rfl, rfl, fun t => (hStrict t).1⟩⟩

end ConcreteFalsifiers

end GenerativeViability
