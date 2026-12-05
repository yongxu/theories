import Becoming.CoreHelpers
import Becoming.LegacyPrelude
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
`ProjectedLaws`, `HeldForReading`), an inhabited statement (`closedLoopKeepsFloorAndSplits_phaseSys`) for the
core `not_entails` schemas of `Significance`,
and concrete `C1–C3` falsifier witnesses.
-/

namespace GenerativeViability.Core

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


end GenerativeViability.Core
