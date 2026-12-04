import SeeingTheWay.Glyphs
import Becoming.Spine.AumannMutualKnowledge

/-!
# Seeing the Way · Mind, Context, Capacity & Mutual Knowledge (`SeeingTheWay.MindAndContext`)

`0`-axiom (`[]`, zero Mathlib / zero L2–L3) formalization of:
1. Situational wisdom on a `DaoField` (`daofield_situational_not_scalar`, `complementary_liangzhi_not_scalar`).
2. 4-state, 2-context dynamic world (`fourStateField`) and operational representation capacity
   (`operational_capacity_orthogonal_to_seeing`: `Fin 1` always blind, `Fin 2` sees, `Fin (k + 3)`
   surjective proxy still blind).
3. Symmetric two-agent observation-partition Theory of Mind re-exported from
   `Becoming.Spine.AumannMutualKnowledge` (`CommonSight`, `commonSight_iff_all_finiteTom`,
   `finite_tom_insufficient_for_commonSight`, plus `individual_seeing_implies_commonSight`
   specialized to `DaoField` and `Mind`).
-/

namespace SeeingTheWay

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.Spine.AumannMutualKnowledge

universe u v w

export Becoming.Spine.AumannMutualKnowledge
  (IsObsEquiv groupBox groupGuardOp finiteTom CommonSight
   groupGuardOp_mono commonSight_fixed commonSight_implies_all_finiteTom
   commonSight_iff_joint_closed commonSight_iff_all_finiteTom
   halfNat alternatingObs alternatingObsRel alternatingObs_equiv
   halfNat_bounds same_halfNat_le_succ shifted_halfNat_le_succ
   alternatingObsRel_step_le_succ alternatingObsRel_has_step
   alternatingObsRel_finiteTom_of_add_le alternatingObsRel_finiteTom_bound
   finite_tom_insufficient_for_commonSight)

/-! ## 1. Situational Wisdom Is Non-Scalar -/

/-- No total preorder can uniformly preserve viability across all contexts of a `DaoField`
whenever two contexts cross over two states. -/
theorem daofield_situational_not_scalar {World : Type u} {Context : Type v}
    (F : DaoField World Context) (le : World → World → Prop)
    (hTot : ∀ x y, le x y ∨ le y x)
    {c₁ c₂ : Context} {a₁ a₂ : World}
    (h₁₁ : F.viable c₁ a₁) (h₁₂ : ¬ F.viable c₁ a₂)
    (h₂₂ : F.viable c₂ a₂) (h₂₁ : ¬ F.viable c₂ a₁) :
    ¬ (∀ x y, le x y → ∀ c, F.viable c x → F.viable c y) :=
  total_refutes_crossed_relations F.viable le hTot h₁₁ h₁₂ h₂₂ h₂₁

/-- Complementary viability relation cannot be faithfully compressed into an upward-closed scalar score. -/
theorem complementary_liangzhi_not_scalar {World : Type u} {Score : Type v}
    (ord : TotalPreorder Score) (viab : World → World → Prop)
    {a b : World} (hComp : viab a b) (hClA : ¬ viab a a) (hClB : ¬ viab b b)
    (score : World → Score) (cert : Score → Score → Prop) (hUp : UpwardClosed ord cert) :
    ¬ ((∀ x y, viab x y → cert (score x) (score y)) ∧
       (∀ x y, cert (score x) (score y) → viab x y)) :=
  monotone_scalar_collapse ord viab hComp hClA hClB score cert hUp

/-! ## 2. Mind Structure, Seeing the Way, and Operational Capacity Separation -/

/-- A mind situated in world `World` with representation space `View`, observation map `obs`,
internal recognition predicate `recognize`, and transition action `act`. -/
structure Mind (World : Type u) (View : Type w) where
  obs : World → View
  recognize : View → Prop
  act : World → World

/-- Observation indistinguishability induced by `M`. -/
def obsEq {World : Type u} {View : Type w} (M : Mind World View) : World → World → Prop :=
  fun x y => M.obs x = M.obs y

/-- Effective recognition domain of mind `M` on world states. -/
def sightDomain {World : Type u} {View : Type w} (M : Mind World View) : World → Prop :=
  fun x => M.recognize (M.obs x)

/-- **Seeing the Way (`seesDao F M`)**:
1. Internal recognition coincides with `Dao F` (`∀ x, sightDomain M x ↔ Dao F x`);
2. Action inside `Dao F` follows valid causal steps (`∀ x, Dao F x → F.step x (M.act x)`). -/
def seesDao {World : Type u} {Context : Type v} {View : Type w}
    (F : DaoField World Context) (M : Mind World View) : Prop :=
  (∀ x, sightDomain M x ↔ Dao F x) ∧
  (∀ x, Dao F x → F.step x (M.act x))

/-- Seeing action stays in `Dao F` (`dao_closed`). -/
theorem seeing_action_stays_in_dao {World : Type u} {Context : Type v} {View : Type w}
    {F : DaoField World Context} {M : Mind World View} (hSee : seesDao F M)
    {x : World} (hx : Dao F x) : Dao F (M.act x) :=
  dao_closed F x hx (M.act x) (hSee.2 x hx)

/-- `sightDomain M` is closed under `obsEq M`. -/
theorem sightDomain_obsEq_closed {World : Type u} {View : Type w} (M : Mind World View) :
    Closed (obsEq M) (sightDomain M) := by
  intro x hx y hEq
  show M.recognize (M.obs y)
  rw [← hEq]
  exact hx

/-- Any mind seeing `Dao F` must separate `Dao F` states from non-`Dao` states under `M.obs`. -/
theorem seeing_requires_separating_dao {World : Type u} {Context : Type v} {View : Type w}
    {F : DaoField World Context} {M : Mind World View} (hSee : seesDao F M)
    {x y : World} (hx : Dao F x) (hy : ¬ Dao F y) :
    M.obs x ≠ M.obs y := by
  intro hEq
  have hRef := agree_refutes_closed_cert (Agree := obsEq M) (PropU := Dao F)
    hEq hx hy (sightDomain M) (sightDomain_obsEq_closed M)
  exact hRef.2.2 ⟨fun u hu => (hSee.1 u).mpr hu, fun u hu => (hSee.1 u).mp hu⟩

/-- Every `Fin 1` mind is necessarily blind on any `DaoField` exhibiting a `(Dao, ¬ Dao)` split. -/
theorem capacity_one_always_blind {World : Type u} {Context : Type v}
    (F : DaoField World Context) {s₁ s₂ : World} (hDao : Dao F s₁) (hNot : ¬ Dao F s₂)
    (M : Mind World (Fin 1)) : ¬ seesDao F M := by
  intro hSee
  have hEq : M.obs s₁ = M.obs s₂ := by
    apply Fin.ext
    have h1 : (M.obs s₁).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (M.obs s₁).isLt)
    have h2 : (M.obs s₂).val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (M.obs s₂).isLt)
    exact h1.trans h2.symm
  exact seeing_requires_separating_dao hSee hDao hNot hEq

/-! ### 4-State, 2-Context Dynamic World -/

/-- Two contexts: `normal` vs. `adverse`. -/
inductive TwoContext where
  | normal : TwoContext
  | adverse : TwoContext

/-- Four-state carrier:
- `flourish`, `harmony`: mutually oscillating eternal `Dao` states;
- `peril`: viable now in both contexts, yet transitions in one step to `depleted` (so `¬ Dao`);
- `depleted`: viable in `normal` yet fails in `adverse`. -/
inductive FourState where
  | flourish : FourState
  | harmony : FourState
  | peril : FourState
  | depleted : FourState

/-- Deterministic transition action on `FourState`. -/
def fourStateStep : FourState → FourState
  | .flourish => .harmony
  | .harmony => .flourish
  | .peril => .depleted
  | .depleted => .depleted

/-- Concrete 4-state, 2-context `DaoField` (`0`-axiom, no wildcard patterns). -/
def fourStateField : DaoField FourState TwoContext where
  step := fun s t => match s with
    | .flourish => match t with
      | .flourish => True
      | .harmony => True
      | .peril => False
      | .depleted => False
    | .harmony => match t with
      | .flourish => True
      | .harmony => True
      | .peril => False
      | .depleted => False
    | .peril => match t with
      | .flourish => False
      | .harmony => False
      | .peril => False
      | .depleted => True
    | .depleted => match t with
      | .flourish => False
      | .harmony => False
      | .peril => False
      | .depleted => True
  viable := fun c s => match c with
    | .normal => True
    | .adverse => match s with
      | .flourish => True
      | .harmony => True
      | .peril => True
      | .depleted => False

/-- Exact characterization: `Dao fourStateField s ↔ s = .flourish ∨ s = .harmony`. -/
theorem fourState_dao_iff (s : FourState) :
    Dao fourStateField s ↔ (s = .flourish ∨ s = .harmony) := by
  constructor
  · intro hDao
    cases s with
    | flourish => exact Or.inl rfl
    | harmony => exact Or.inr rfl
    | peril =>
      have hNext : Dao fourStateField .depleted := dao_closed fourStateField .peril hDao .depleted trivial
      exact False.elim (dao_viableAll fourStateField hNext .adverse)
    | depleted =>
      exact False.elim (dao_viableAll fourStateField hDao .adverse)
  · intro hLive
    have hS : SoundClosed fourStateField (fun u => u = .flourish ∨ u = .harmony) := by
      refine ⟨?_, ?_⟩
      · intro u hu c
        cases hu with
        | inl h => subst h; cases c <;> trivial
        | inr h => subst h; cases c <;> trivial
      · intro u hu v huv
        cases hu with
        | inl h =>
          subst h
          cases v with
          | flourish => exact Or.inl rfl
          | harmony => exact Or.inr rfl
          | peril => exact False.elim huv
          | depleted => exact False.elim huv
        | inr h =>
          subst h
          cases v with
          | flourish => exact Or.inl rfl
          | harmony => exact Or.inr rfl
          | peril => exact False.elim huv
          | depleted => exact False.elim huv
    exact dao_greatest fourStateField hS s hLive

/-- `peril` is viable now in all contexts yet strictly outside `Dao fourStateField`. -/
theorem viable_now_strictly_weaker_than_dao :
    viableAll fourStateField .peril ∧ ¬ Dao fourStateField .peril ∧
    fourStateField.viable .normal .depleted ∧ ¬ fourStateField.viable .adverse .depleted := by
  refine ⟨fun c => by cases c <;> trivial, ?_, trivial, fun h => h⟩
  intro hDao
  cases (fourState_dao_iff .peril).mp hDao with
  | inl h1 => exact FourState.noConfusion h1
  | inr h2 => exact FourState.noConfusion h2

/-- Extended 4-state field `Nat × FourState` carrying an irrelevant proxy coordinate `Nat`. -/
def extendedFourStateField : DaoField (Nat × FourState) TwoContext where
  step := fun p q => p.1 = q.1 ∧ fourStateField.step p.2 q.2
  viable := fun c p => fourStateField.viable c p.2

/-- Exact `Dao` characterization on `extendedFourStateField`. -/
theorem extendedFourState_dao_iff (p : Nat × FourState) :
    Dao extendedFourStateField p ↔ (p.2 = .flourish ∨ p.2 = .harmony) := by
  constructor
  · intro hDao
    cases h : p.2 with
    | flourish => exact Or.inl rfl
    | harmony => exact Or.inr rfl
    | peril =>
      have hStep : extendedFourStateField.step p (p.1, .depleted) :=
        ⟨rfl, by show fourStateField.step p.2 .depleted; rw [h]; trivial⟩
      have hNext : Dao extendedFourStateField (p.1, .depleted) :=
        dao_closed extendedFourStateField p hDao (p.1, .depleted) hStep
      exact False.elim (dao_viableAll extendedFourStateField hNext .adverse)
    | depleted =>
      have hV : fourStateField.viable .adverse p.2 := dao_viableAll extendedFourStateField hDao .adverse
      rw [h] at hV
      exact False.elim hV
  · intro hLive
    have hS : SoundClosed extendedFourStateField (fun u => u.2 = .flourish ∨ u.2 = .harmony) := by
      refine ⟨?_, ?_⟩
      · intro u hu c
        show fourStateField.viable c u.2
        cases hu with
        | inl h => rw [h]; cases c <;> trivial
        | inr h => rw [h]; cases c <;> trivial
      · intro u hu v huv
        have hStep : fourStateField.step u.2 v.2 := huv.2
        cases hu with
        | inl h =>
          rw [h] at hStep
          cases hv : v.2 with
          | flourish => exact Or.inl rfl
          | harmony => exact Or.inr rfl
          | peril => rw [hv] at hStep; exact False.elim hStep
          | depleted => rw [hv] at hStep; exact False.elim hStep
        | inr h =>
          rw [h] at hStep
          cases hv : v.2 with
          | flourish => exact Or.inl rfl
          | harmony => exact Or.inr rfl
          | peril => rw [hv] at hStep; exact False.elim hStep
          | depleted => rw [hv] at hStep; exact False.elim hStep
    exact dao_greatest extendedFourStateField hS p hLive

/-- `Fin 2` seeing mind separating `{flourish, harmony}` from `{peril, depleted}`. -/
def lowCapacitySeeingMind : Mind (Nat × FourState) (Fin 2) where
  obs := fun p => match p.2 with
    | .flourish => ⟨0, Nat.zero_lt_succ 1⟩
    | .harmony => ⟨0, Nat.zero_lt_succ 1⟩
    | .peril => ⟨1, Nat.lt_succ_self 1⟩
    | .depleted => ⟨1, Nat.lt_succ_self 1⟩
  recognize := fun c => c.val = 0
  act := fun p => (p.1, fourStateStep p.2)

/-- Zero-axiom clamped integer-to-`Fin (m + 1)` code map (surjective onto `Fin (m + 1)`). -/
def truncCode : (m : Nat) → Nat → Fin (m + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | m + 1, 0 => ⟨0, Nat.zero_lt_succ (m + 1)⟩
  | m + 1, n + 1 =>
    let r := truncCode m n
    ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

/-- `truncCode m` is surjective onto `Fin (m + 1)`. -/
theorem truncCode_surj : ∀ (m : Nat) (c : Fin (m + 1)), truncCode m c.val = c
  | 0, ⟨0, _⟩ => rfl
  | 0, ⟨_ + 1, hLt⟩ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hLt))
  | m + 1, ⟨0, _⟩ => rfl
  | m + 1, ⟨n + 1, hLt⟩ => by
    have hIH := truncCode_surj m ⟨n, Nat.lt_of_succ_lt_succ hLt⟩
    exact Fin.ext (congrArg (fun r : Fin (m + 1) => r.val + 1) hIH)

/-- `Fin (k + 3)` high-capacity blind mind surjectively utilizing `k + 3` proxy codes while
conflating `(0, .flourish)` with `(0, .peril)`. -/
def highCapacityBlindMind (k : Nat) : Mind (Nat × FourState) (Fin (k + 3)) where
  obs := fun p => truncCode (k + 2) p.1
  recognize := fun _ => True
  act := fun p => (p.1, fourStateStep p.2)

/-- `lowCapacitySeeingMind` sees `Dao extendedFourStateField`. -/
theorem lowCapacitySeeingMind_seesDao : seesDao extendedFourStateField lowCapacitySeeingMind := by
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · refine Iff.trans ?_ (extendedFourState_dao_iff p).symm
    cases p with
    | mk n st =>
      cases st with
      | flourish => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      | harmony => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      | peril =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
      | depleted =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
  · refine ⟨rfl, ?_⟩
    show fourStateField.step p.2 (fourStateStep p.2)
    cases (extendedFourState_dao_iff p).mp hp with
    | inl h => rw [h]; trivial
    | inr h => rw [h]; trivial

/-- Operational representation capacity is orthogonal to seeing the Way:
`Fin 1` always blind, `Fin 2` sees, and surjective `Fin (k + 3)` still blind. -/
theorem operational_capacity_orthogonal_to_seeing (k : Nat) :
    (∀ M : Mind (Nat × FourState) (Fin 1), ¬ seesDao extendedFourStateField M) ∧
    seesDao extendedFourStateField lowCapacitySeeingMind ∧
    (2 + k < k + 3) ∧
    (∀ code : Fin (k + 3), ∃ p : Nat × FourState, (highCapacityBlindMind k).obs p = code) ∧
    ¬ seesDao extendedFourStateField (highCapacityBlindMind k) := by
  have hDao : Dao extendedFourStateField (0, .flourish) :=
    (extendedFourState_dao_iff (0, .flourish)).mpr (Or.inl rfl)
  have hNot : ¬ Dao extendedFourStateField (0, .peril) := by
    intro h
    cases (extendedFourState_dao_iff (0, .peril)).mp h with
    | inl h1 => exact FourState.noConfusion h1
    | inr h2 => exact FourState.noConfusion h2
  refine ⟨fun M => capacity_one_always_blind extendedFourStateField hDao hNot M,
    lowCapacitySeeingMind_seesDao,
    Nat.lt_succ_of_le (Nat.add_comm 2 k ▸ Nat.le_refl (k + 2)),
    fun code => ⟨(code.val, .flourish), truncCode_surj (k + 2) code⟩,
    fun hSee => seeing_requires_separating_dao hSee hDao hNot rfl⟩

/-! ## 3. Individual Seeing Implies Common Sight & ToM Distortion -/

/-- Specialized bridge from `Becoming.Spine.AumannMutualKnowledge.individual_seeing_implies_commonSight`
to `DaoField` and `Mind`. -/
theorem individual_seeing_implies_commonSight {World : Type u} {Context : Type v}
    {Agent : Type w} {View : Agent → Type w}
    (F : DaoField World Context) (M : ∀ i : Agent, Mind World (View i))
    (obs : Agent → World → World → Prop)
    (hAllSee : ∀ i, seesDao F (M i))
    (hCompat : ∀ i x y, obs i x y → (M i).obs x = (M i).obs y)
    (x : World) :
    Dao F x ↔ CommonSight obs (Dao F) x :=
  Becoming.Spine.AumannMutualKnowledge.individual_seeing_implies_commonSight
    (Dao F) (fun i => sightDomain (M i)) (fun i => obsEq (M i)) obs
    (fun i => (hAllSee i).1) (fun i => sightDomain_obsEq_closed (M i)) hCompat x

/-- Misaligned Theory-of-Mind equivalence relation induces certificate blindness. -/
theorem tom_distortion_causes_blindness {World : Type u} {Context : Type v}
    (F : DaoField World Context) (tomEq : World → World → Prop)
    {x y : World} (hMix : tomEq x y) (hx : Dao F x) (hy : ¬ Dao F y)
    (cert : World → Prop) (hCl : Closed tomEq cert) :
    ((∀ u, cert u → Dao F u) → ¬ cert x) ∧
    ((∀ u, Dao F u → cert u) → cert y) ∧
    ¬ ((∀ u, Dao F u → cert u) ∧ (∀ u, cert u → Dao F u)) :=
  agree_refutes_closed_cert hMix hx hy cert hCl

end SeeingTheWay
