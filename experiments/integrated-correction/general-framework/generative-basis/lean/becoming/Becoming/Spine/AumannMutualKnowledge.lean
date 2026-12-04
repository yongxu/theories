import Becoming.Kernel.Modal

/-!
# Aumann Mutual Knowledge & Finite Theory-of-Mind Separation (`Becoming.Spine.AumannMutualKnowledge`)

Promoted from `SeeingTheWay.MindAndContext` (Stage 1C): strictly `0`-axiom, `Init`-only
formalization depending solely on `Becoming.Kernel.Modal` (zero Mathlib, zero `Std` imports).

## Core Results & Terminology Mapping
- `groupBox` / `groupGuardOp` / `finiteTom` (`k`-order Theory of Mind) / `CommonSight` (`Gfp (groupGuardOp obs P)`).
- `commonSight_iff_all_finiteTom`: exact `0`-axiom characterization of `CommonSight` as all finite orders `k : Nat` of `finiteTom`.
- `individual_seeing_implies_commonSight`: derives `CommonSight` from shared individual accuracy and observation-compatible epistemic accessibility.
- `halfNat`, `alternatingObs`, `alternatingObsRel`, `finite_tom_insufficient_for_commonSight` (glossary historical CJK alias: `«有限重测不足共见»`): constructs two genuine symmetric observation-equivalence partitions (`n / 2` vs. `(n + 1) / 2`) proving that for every finite `k : Nat`, `k`-order ToM holds at `0` for `(· ≤ k)` while `(k + 1)`-order ToM and `CommonSight` fail.

## Scope & Limitations (Rule 2)
- Models finite-order and coinductive (`Gfp`) mutual knowledge over arbitrary state carriers and symmetric observation equivalence relations without probability weights or stochastic updating.
- Does not formalize probabilistic Aumann agreement of posteriors (`Pr[E | Πᵢ]`), dynamic belief revision, or empirical correspondence of an agent's observation map (Rule 2).
-/

namespace Becoming.Spine.AumannMutualKnowledge

open Becoming.Kernel.Modal

universe u v

/-- Reflexive, symmetric, transitive observation equivalence relation (`Init`-only). -/
structure IsObsEquiv {S : Type u} (R : S → S → Prop) : Prop where
  refl : ∀ x, R x x
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z

/-- Group modal box: every agent's accessibility relation preserves `P`. -/
def groupBox {S : Type u} {Agent : Type v} (obs : Agent → S → S → Prop)
    (P : S → Prop) (x : S) : Prop :=
  ∀ i : Agent, Box (obs i) P x

/-- Group guard operator for common sight (`Gfp`). -/
def groupGuardOp {S : Type u} {Agent : Type v} (obs : Agent → S → S → Prop)
    (P : S → Prop) : (S → Prop) → (S → Prop) :=
  fun I x => P x ∧ groupBox obs I x

/-- Recursive `k`-order Theory-of-Mind operator (`finiteTom`). -/
def finiteTom {S : Type u} {Agent : Type v} (obs : Agent → S → S → Prop) :
    Nat → (S → Prop) → (S → Prop)
  | 0, P => P
  | k + 1, P => fun x => P x ∧ groupBox obs (finiteTom obs k P) x

/-- Common sight (`CommonSight`): `0`-axiom Knaster–Tarski greatest fixed point of `groupGuardOp obs P`. -/
def CommonSight {S : Type u} {Agent : Type v} (obs : Agent → S → S → Prop)
    (P : S → Prop) : S → Prop :=
  Gfp (groupGuardOp obs P)

/-- `groupGuardOp obs P` is monotone. -/
theorem groupGuardOp_mono {S : Type u} {Agent : Type v} (obs : Agent → S → S → Prop)
    (P : S → Prop) : MonotoneOp (groupGuardOp obs P) :=
  fun _ _ hSub _ ⟨hP, hBox⟩ => ⟨hP, fun i y hxy => hSub y (hBox i y hxy)⟩

/-- Fixed-point characterization of `CommonSight`. -/
theorem commonSight_fixed {S : Type u} {Agent : Type v} (obs : Agent → S → S → Prop)
    (P : S → Prop) (x : S) :
    CommonSight obs P x ↔ P x ∧ groupBox obs (CommonSight obs P) x :=
  gfp_fixed (groupGuardOp_mono obs P) x

/-- `CommonSight` implies `finiteTom` at every finite order `k : Nat`. -/
theorem commonSight_implies_all_finiteTom {S : Type u} {Agent : Type v}
    (obs : Agent → S → S → Prop) (P : S → Prop) :
    ∀ k x, CommonSight obs P x → finiteTom obs k P x
  | 0, x, hC => ((commonSight_fixed obs P x).mp hC).1
  | k + 1, x, hC =>
    let ⟨hP, hBox⟩ := (commonSight_fixed obs P x).mp hC
    ⟨hP, fun i y hxy => commonSight_implies_all_finiteTom obs P k y (hBox i y hxy)⟩

/-- `CommonSight` holds iff there exists a jointly closed invariant `I ⊆ P` containing `x`. -/
theorem commonSight_iff_joint_closed {S : Type u} {Agent : Type v}
    (obs : Agent → S → S → Prop) (P : S → Prop) (x : S) :
    CommonSight obs P x ↔ ∃ I : S → Prop, I x ∧ (∀ y, I y → P y) ∧ (∀ i, Closed (obs i) I) := by
  constructor
  · intro hC
    refine ⟨CommonSight obs P, hC, fun y hy => ((commonSight_fixed obs P y).mp hy).1, ?_⟩
    intro i y hy z hyz
    exact ((commonSight_fixed obs P y).mp hy).2 i z hyz
  · intro ⟨I, hx, hImp, hCl⟩
    exact gfp_greatest (F := groupGuardOp obs P)
      (fun y hy => ⟨hImp y hy, fun i z hyz => hCl i y hy z hyz⟩) x hx

/-- **`CommonSight` iff All Finite ToM Orders (`0`-axiom characterization):**
`CommonSight obs P x ↔ ∀ k : Nat, finiteTom obs k P x`. -/
theorem commonSight_iff_all_finiteTom {S : Type u} {Agent : Type v}
    (obs : Agent → S → S → Prop) (P : S → Prop) (x : S) :
    CommonSight obs P x ↔ ∀ k : Nat, finiteTom obs k P x := by
  constructor
  · intro hC k
    exact commonSight_implies_all_finiteTom obs P k x hC
  · intro hAll
    apply (commonSight_iff_joint_closed obs P x).mpr
    refine ⟨fun y => ∀ k, finiteTom obs k P y, hAll, fun y hy => hy 0, ?_⟩
    intro i y hy z hyz k
    exact (hy (k + 1)).2 i z hyz

/-- **Individual Seeing Implies Common Sight (`0`-axiom bridge):**
If every agent's closed domain `domain i` accurately tracks `Target`, and each agent's epistemic
relation `obs i` respects `agree i`, then `Target x ↔ CommonSight obs Target x` follows without
assuming common knowledge upfront. -/
theorem individual_seeing_implies_commonSight {S : Type u} {Agent : Type v}
    (Target : S → Prop) (domain : Agent → S → Prop)
    (agree : Agent → S → S → Prop) (obs : Agent → S → S → Prop)
    (hAllAccurate : ∀ i x, domain i x ↔ Target x)
    (hClosed : ∀ i, Closed (agree i) (domain i))
    (hCompat : ∀ i x y, obs i x y → agree i x y)
    (x : S) :
    Target x ↔ CommonSight obs Target x := by
  constructor
  · intro hx
    apply (commonSight_iff_joint_closed obs Target x).mpr
    refine ⟨Target, hx, fun _ h => h, ?_⟩
    intro i y hy z hyz
    have hDomY : domain i y := (hAllAccurate i y).mpr hy
    have hDomZ : domain i z := hClosed i y hDomY z (hCompat i y z hyz)
    exact (hAllAccurate i z).mp hDomZ
  · intro hC
    exact ((commonSight_fixed obs Target x).mp hC).1

/-! ## Symmetric Alternating Observation Partitions (Aumann / Kripke Separation) -/

/-- Zero-axiom integer halving `⌊s / 2⌋` by structural recursion (without `Nat.div` or `propext`). -/
def halfNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfNat n + 1

/-- Alternating two-agent observation map: `true` groups `{2m, 2m+1}`; `false` groups `{0}, {2m+1, 2m+2}`. -/
def alternatingObs : Bool → Nat → Nat
  | true, s => halfNat s
  | false, s => halfNat (s + 1)

/-- Symmetric, reflexive, transitive observation equivalence relation induced by `alternatingObs`. -/
def alternatingObsRel : Bool → Nat → Nat → Prop :=
  fun i s t => alternatingObs i s = alternatingObs i t

/-- `alternatingObsRel i` is an equivalence relation for both agents. -/
theorem alternatingObs_equiv (i : Bool) : IsObsEquiv (alternatingObsRel i) :=
  { refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h1 h2 => h1.trans h2 }

/-- Exact two-sided arithmetic bounds on `halfNat`: `2 * halfNat s ≤ s ∧ s ≤ 2 * halfNat s + 1`. -/
theorem halfNat_bounds : ∀ s : Nat, 2 * halfNat s ≤ s ∧ s ≤ 2 * halfNat s + 1
  | 0 => ⟨Nat.le_refl 0, Nat.zero_le 1⟩
  | 1 => ⟨Nat.zero_le 1, Nat.le_refl 1⟩
  | n + 2 => by
    have ih := halfNat_bounds n
    have hMul : 2 * (halfNat n + 1) = 2 * halfNat n + 2 := Nat.mul_succ 2 (halfNat n)
    have hLow : 2 * (halfNat n + 1) ≤ n + 2 := hMul.symm ▸ Nat.add_le_add_right ih.1 2
    have hHi : n + 2 ≤ 2 * (halfNat n + 1) + 1 := by
      have h1 : n + 2 ≤ (2 * halfNat n + 1) + 2 := Nat.add_le_add_right ih.2 2
      have h2 : (2 * halfNat n + 1) + 2 = (2 * halfNat n + 2) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 2, ← Nat.add_assoc]
      have h3 : (2 * halfNat n + 2) + 1 = 2 * (halfNat n + 1) + 1 := congrArg (· + 1) hMul.symm
      exact (h2.trans h3) ▸ h1
    exact ⟨hLow, hHi⟩

/-- Arithmetic helper: `halfNat s = halfNat t → t ≤ s + 1`. -/
theorem same_halfNat_le_succ {s t : Nat} (h : halfNat s = halfNat t) : t ≤ s + 1 := by
  have hs := (halfNat_bounds s).1
  have ht := (halfNat_bounds t).2
  have hEq : 2 * halfNat t + 1 = 2 * halfNat s + 1 := congrArg (fun m => 2 * m + 1) h.symm
  exact Nat.le_trans (hEq ▸ ht) (Nat.add_le_add_right hs 1)

/-- Arithmetic helper: `halfNat (s + 1) = halfNat (t + 1) → t ≤ s + 1`. -/
theorem shifted_halfNat_le_succ {s t : Nat} (h : halfNat (s + 1) = halfNat (t + 1)) : t ≤ s + 1 :=
  Nat.le_of_succ_le_succ (same_halfNat_le_succ h)

/-- One step in `alternatingObsRel` increases state index by at most `1`. -/
theorem alternatingObsRel_step_le_succ {i : Bool} {s t : Nat} (h : alternatingObsRel i s t) :
    t ≤ s + 1 := by
  cases i with
  | true => exact same_halfNat_le_succ h
  | false => exact shifted_halfNat_le_succ h

/-- At every `s : Nat`, at least one agent conflates `s` with `s + 1`. -/
theorem alternatingObsRel_has_step : ∀ s : Nat, ∃ i : Bool, alternatingObsRel i s (s + 1)
  | 0 => ⟨true, rfl⟩
  | 1 => ⟨false, rfl⟩
  | n + 2 => by
    obtain ⟨i, hi⟩ := alternatingObsRel_has_step n
    cases i with
    | true => exact ⟨true, congrArg Nat.succ hi⟩
    | false => exact ⟨false, congrArg Nat.succ hi⟩

/-- `s + k ≤ n` suffices for `k`-order `finiteTom` on `(· ≤ n)`. -/
theorem alternatingObsRel_finiteTom_of_add_le (n : Nat) :
    ∀ k s, s + k ≤ n → finiteTom alternatingObsRel k (fun u => u ≤ n) s
  | 0, s, hLe => hLe
  | k + 1, s, hLe => by
    refine ⟨Nat.le_trans (Nat.le_add_right s (k + 1)) hLe, ?_⟩
    intro i t ht
    have hTLe : t ≤ s + 1 := alternatingObsRel_step_le_succ ht
    have hStep : (s + 1) + k = s + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact alternatingObsRel_finiteTom_of_add_le n k t
      (Nat.le_trans (Nat.add_le_add_right hTLe k) (hStep.symm ▸ hLe))

/-- `finiteTom alternatingObsRel k (· ≤ n) s` forces `s + k ≤ n`. -/
theorem alternatingObsRel_finiteTom_bound (n : Nat) :
    ∀ k s, finiteTom alternatingObsRel k (fun u => u ≤ n) s → s + k ≤ n
  | 0, s, h => h
  | k + 1, s, ⟨_, hBox⟩ => by
    obtain ⟨i, hi⟩ := alternatingObsRel_has_step s
    have hBound := alternatingObsRel_finiteTom_bound n k (s + 1) (hBox i (s + 1) hi)
    have hStep : (s + 1) + k = s + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact hStep ▸ hBound

/-- **Finite Theory of Mind Is Insufficient for Common Sight (`finite_tom_insufficient_for_commonSight`):**
Historical glossary alias: `«有限重测不足共见»`.
On the two distinct symmetric observation partitions `alternatingObsRel` (`n / 2` vs. `(n + 1) / 2`),
for every finite order `k : Nat`, state `0` satisfies `k`-order `finiteTom` for `(· ≤ k)`, yet
strictly violates `(k + 1)`-order `finiteTom` and `CommonSight`. -/
theorem finite_tom_insufficient_for_commonSight (k : Nat) :
    (∀ i, IsObsEquiv (alternatingObsRel i)) ∧
    (alternatingObsRel true 0 1 ∧ ¬ alternatingObsRel false 0 1) ∧
    finiteTom alternatingObsRel k (fun u => u ≤ k) 0 ∧
    ¬ finiteTom alternatingObsRel (k + 1) (fun u => u ≤ k) 0 ∧
    ¬ CommonSight alternatingObsRel (fun u => u ≤ k) 0 := by
  have hDiff : alternatingObsRel true 0 1 ∧ ¬ alternatingObsRel false 0 1 :=
    ⟨rfl, fun h => Nat.noConfusion h⟩
  have hK : finiteTom alternatingObsRel k (fun u => u ≤ k) 0 := by
    apply alternatingObsRel_finiteTom_of_add_le k k 0
    rw [Nat.zero_add]
    exact Nat.le_refl k
  have hNotSucc : ¬ finiteTom alternatingObsRel (k + 1) (fun u => u ≤ k) 0 := by
    intro hBad
    have hLe := alternatingObsRel_finiteTom_bound k (k + 1) 0 hBad
    rw [Nat.zero_add] at hLe
    exact Nat.not_succ_le_self k hLe
  have hNotCommon : ¬ CommonSight alternatingObsRel (fun u => u ≤ k) 0 :=
    fun hCom => hNotSucc (commonSight_implies_all_finiteTom alternatingObsRel (fun u => u ≤ k) (k + 1) 0 hCom)
  exact ⟨alternatingObs_equiv, hDiff, hK, hNotSucc, hNotCommon⟩

end Becoming.Spine.AumannMutualKnowledge
