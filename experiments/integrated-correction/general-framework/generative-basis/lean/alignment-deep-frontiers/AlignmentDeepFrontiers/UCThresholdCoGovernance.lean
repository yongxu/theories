import PolyTimeOversight.AsymptoticIndistinguishability
import PolyTimeOversight.OversightBlindnessAndDelegation
import CryptoClosure.ThresholdAndAPSBridge
import AlignmentDeepFrontiers.CollusionResistantCoGovernance
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# Universal Composability & Verifiable Threshold Co-Governance (`AlignmentDeepFrontiers.UCThresholdCoGovernance`)

Wave `PMBC1` (`order: 324`), Layer `L2` (`Mathlib` standard axioms `{Classical.choice, Quot.sound, propext}`,
`0` custom axioms, `0` `sorry`, `0` `lemma`/`private`/`class`/`instance`/`partial`, `-DwarningAsError=true`).

Formalizes reactive Universal Composability (UC) in `Type 0` (with zero `Fintype State` assumption and
zero `MeasureTheory` imports) and applies it to Verifiable Threshold Revocation (`VTR`) and multi-round
collusion-resistant co-governance:

1. **Reactive UC Mother Structures (`Type 0`, `0 partial`, `0 Fintype State`):**
   - `UctcReactiveSystem`, `UctcEnvTree` (with finite probabilistic branching `rand` needed to inline
     randomized wrappers exactly), `uctcExecProbFrom`, `uctcExecProb`;
   - `UctcOracleProg` (fixed `Rand` parameter keeping the inductive strictly positive and in `Type 0`),
     `UctcWrapper`, belief-state `UctcFinMix`, `uctcComposeSystem`, `uctcInlineEnv`, and the exact
     double-induction equivalence `uctc_execProb_compose_eq_inline`;
   - `UctcUCRealizes` reusing `PolyTimeOversight.Negligible` and `uctc_one_query_iff_asympCompIndist`
     connecting cleanly to `PolyTimeOversight.AsympCompIndist`.
2. **Flagship Theorem 5 — Universal Composition & Multi-Session `q(lam)`-Hybrid (`uctc_universal_composition`,
   `uctc_poly_session_composition`) + Two Necessary-Premise Walls:**
   - Port-split honest/adversarial commutation (`uctc_honest_adv_commute`) and single-session modular
     UC composition (`uctc_universal_composition`, advantage `≤ ε₂ lam + ε₁ lam`);
   - Multi-session `q(lam)`-hybrid UC composition (`uctc_poly_session_composition`, explicit `q(lam)`-step
     interactive hybrid chain `uctcMultiHybridProb`, advantage `≤ ε₂ lam + q lam * ε₁ lam`);
   - Necessary-premise failure walls: `uctc_superpoly_sessions_break_uc_wall` (at `2^lam` sessions via
     `PolyTimeOversight.hybrid_poly_length_necessary_wall`) and `uctc_unbounded_env_breaks_comp_uc_wall`
     (widening `𝒟` to `Set.univ` breaks computational hiding via `PolyTimeOversight.parity_stretch_unbounded_gap`
     and `PolyTimeOversight.parity_plant_asympIndist_tv_one`).
3. **Flagship Theorem 6 — Verifiable Threshold Revocation (`VTR`), Inhabited Witness, Co-Governance Bridge,
   & `|C| ≥ t` Wall:**
   - Concrete `VTR` protocol `uctcVTRReal` combining general `(t, n)` Shamir (`CryptoClosure.shamirShare`)
     and `PolyTimeOversight.KeyedCommit` share commitments vs ideal emergency brake `uctcBrakeIdeal` and
     secret-free simulator `uctcVTRSim` for `C.card < t`;
   - 3-step hybrid security reduction `uctc_vtr_uc_realizes_brake_ideal`:
     - `H₀ → H₁`: honest share commitments replaced by dummy commitments (`≤ (n - C.card) * ε_hide lam`,
       using finite layer-cake lifting `uctc_expect_diff_le_of_compIndist`);
     - `H₁ → H₂`: revocation integrity reduced to `PolyTimeOversight.AsympCompBinding` +
       `CryptoClosure.shamir_lagrange_reconstruct` (`≤ C.card * ε_bind lam`);
     - `H₂ → H₃`: real secret replaced by dummy `0` in `< t` corrupted Shamir shares (exact `0` distance
       via `CryptoClosure.shamir_lt_t_privacy_tv_zero` / `shamirShiftPoly`);
   - Concrete `0`-custom-axiom inhabited witness `uctc_vtr_inhabited_queryBounded_witness` over `ZMod 5`
     `(3, 4)` Shamir + bitwise `PolyTimeOversight.parityKeyedCommit` (`CryptoClosure.parityBoundedCommit`
     / `QueryBounded`);
   - Multi-round co-governance bridge `uctc_uc_composed_cogov_preserves_viability_and_open_future` joining
     `q(lam)`-round VTR UC composition with `AlignmentDeepFrontiers.CollusionResistantCoGovernance`;
   - Failure wall `uctc_corrupted_quorum_breaks_uc_sim_wall` at `t ≤ C.card` via
     `CryptoClosure.shamir_lagrange_reconstruct`.
4. **Dual Permanent Boundaries (`验 ⊭`, `独 ⊭`):**
   - `uctc_finite_prefix_never_certifies_uc_security` (`Becoming.FinitePrefixFirewall`);
   - `uctc_uc_security_law_not_entails_unrestricted` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`,
     `Becoming.EvaluativeIndependence.Independent`, `OperationalSpace.metaethical_firewall_universal`).

What is not proved / Limitations & Rule 2 boundary:
all UC composition bounds, commitment hiding/binding reductions, and Shamir threshold guarantees hold
strictly inside finite-output reactive models and specified resource classes `𝒟`; verifying that real
adversaries, cryptographic hardware, or deployed guardian institutions belong to `𝒟` or respect `|C| < t`
is empirical recognition outside these proofs (`Rule 2`), finite audit prefixes never certify against
post-`T` compromises (`验 ⊭`), and UC security laws never entail `Becoming.Unrestricted` (`独 ⊭`).
-/

namespace AlignmentDeepFrontiers.UCThresholdCoGovernance

open scoped BigOperators
open ObservationalFidelity
open CryptoClosure
open PolyTimeOversight
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open AlignmentDeepFrontiers.CollusionResistantCoGovernance

/-! ## Section 1: Finite Weighted Mixtures, Layer-Cake Lemma & Coordinate Splitting -/

/-- Finite-support probability mixture over an arbitrary (not necessarily finite) carrier `α : Type`.
Keeps composed reactive belief states strictly in `Type 0` with zero `Fintype State` assumption. -/
structure UctcFinMix (α : Type) where
  entries : List (ℝ × α)
  nonneg : ∀ e ∈ entries, 0 ≤ e.1
  sum_eq_one : (entries.map Prod.fst).sum = 1

/-- Point-mass finite mixture concentrated at `a : α`. -/
def uctcFinMixPure {α : Type} (a : α) : UctcFinMix α where
  entries := [(1, a)]
  nonneg e he := by
    rcases List.mem_singleton.mp he with rfl
    exact zero_le_one
  sum_eq_one := by simp

/-- Expectation of `f : α → ℝ` against a weighted list `xs : List (ℝ × α)`. -/
def uctcListExpect {α : Type} (xs : List (ℝ × α)) (f : α → ℝ) : ℝ :=
  (xs.map (fun p => p.1 * f p.2)).sum

theorem uctc_listExpect_nil {α : Type} (f : α → ℝ) : uctcListExpect [] f = 0 :=
  rfl

theorem uctc_listExpect_cons {α : Type} (p : ℝ × α) (xs : List (ℝ × α)) (f : α → ℝ) :
    uctcListExpect (p :: xs) f = p.1 * f p.2 + uctcListExpect xs f :=
  rfl

theorem uctc_listExpect_append {α : Type} (xs ys : List (ℝ × α)) (f : α → ℝ) :
    uctcListExpect (xs ++ ys) f = uctcListExpect xs f + uctcListExpect ys f := by
  unfold uctcListExpect
  rw [List.map_append, List.sum_append]

theorem uctc_listExpect_scale {α : Type} (c : ℝ) (xs : List (ℝ × α)) (f : α → ℝ) :
    uctcListExpect (xs.map (fun p => (c * p.1, p.2))) f = c * uctcListExpect xs f := by
  unfold uctcListExpect
  rw [List.map_map]
  have hEq : ((fun p : ℝ × α => p.1 * f p.2) ∘ fun p : ℝ × α => (c * p.1, p.2)) =
      fun p : ℝ × α => c * (p.1 * f p.2) :=
    funext fun p => by simp [mul_assoc]
  rw [hEq, List.sum_map_mul_left]

theorem uctc_listExpect_congr {α : Type} {xs : List (ℝ × α)} {f g : α → ℝ}
    (h : ∀ p ∈ xs, f p.2 = g p.2) : uctcListExpect xs f = uctcListExpect xs g := by
  induction xs with
  | nil => rfl
  | cons p _ ih =>
    rw [uctc_listExpect_cons, uctc_listExpect_cons, h p List.mem_cons_self,
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

theorem uctc_listExpect_one {α : Type} (xs : List (ℝ × α)) :
    uctcListExpect xs (fun _ => 1) = (xs.map Prod.fst).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [uctc_listExpect_cons, mul_one, ih, List.map_cons, List.sum_cons]

theorem uctc_listExpect_const {α : Type} (xs : List (ℝ × α)) (c : ℝ) :
    uctcListExpect xs (fun _ => c) = (xs.map Prod.fst).sum * c := by
  induction xs with
  | nil => simp [uctcListExpect]
  | cons _ _ ih =>
    rw [uctc_listExpect_cons, ih, List.map_cons, List.sum_cons, add_mul]

theorem uctc_listExpect_nonneg {α : Type} {xs : List (ℝ × α)} {f : α → ℝ}
    (hnn : ∀ e ∈ xs, 0 ≤ e.1) (hf : ∀ e ∈ xs, 0 ≤ f e.2) : 0 ≤ uctcListExpect xs f := by
  induction xs with
  | nil => exact le_rfl
  | cons p _ ih =>
    rw [uctc_listExpect_cons]
    exact add_nonneg
      (mul_nonneg (hnn p List.mem_cons_self) (hf p List.mem_cons_self))
      (ih (fun q hq => hnn q (List.mem_cons_of_mem p hq))
          (fun q hq => hf q (List.mem_cons_of_mem p hq)))

theorem uctc_listExpect_le_const {α : Type} {xs : List (ℝ × α)} {f : α → ℝ} {B : ℝ}
    (hnn : ∀ e ∈ xs, 0 ≤ e.1) (hf : ∀ e ∈ xs, f e.2 ≤ B) :
    uctcListExpect xs f ≤ (xs.map Prod.fst).sum * B := by
  induction xs with
  | nil => simp [uctcListExpect]
  | cons p _ ih =>
    rw [uctc_listExpect_cons, List.map_cons, List.sum_cons, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hf p List.mem_cons_self) (hnn p List.mem_cons_self))
      (ih (fun q hq => hnn q (List.mem_cons_of_mem p hq))
          (fun q hq => hf q (List.mem_cons_of_mem p hq)))

theorem uctc_listExpect_mul_left {α : Type} (c : ℝ) (xs : List (ℝ × α)) (f : α → ℝ) :
    c * uctcListExpect xs f = uctcListExpect xs (fun a => c * f a) := by
  induction xs with
  | nil => simp [uctcListExpect]
  | cons _ _ ih =>
    rw [uctc_listExpect_cons, uctc_listExpect_cons, mul_add, ih]
    ring

theorem uctc_listExpect_finset_sum {α Y : Type} [Fintype Y] (xs : List (ℝ × α)) (g : α → Y → ℝ) :
    ∑ y : Y, uctcListExpect xs (fun a => g a y) = uctcListExpect xs (fun a => ∑ y : Y, g a y) := by
  induction xs with
  | nil => simp [uctcListExpect]
  | cons _ _ ih =>
    simp only [uctc_listExpect_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]

/-- Monadic bind on weighted lists `List (ℝ × α)`. -/
def uctcListBind {α β : Type} (xs : List (ℝ × α)) (step : α → List (ℝ × β)) : List (ℝ × β) :=
  xs.flatMap (fun p => (step p.2).map (fun q => (p.1 * q.1, q.2)))

theorem uctc_listExpect_bind {α β : Type} (xs : List (ℝ × α)) (step : α → List (ℝ × β))
    (f : β → ℝ) :
    uctcListExpect (uctcListBind xs step) f =
      uctcListExpect xs (fun a => uctcListExpect (step a) f) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [uctcListBind, List.flatMap_cons]
    rw [uctc_listExpect_append, uctc_listExpect_scale, uctc_listExpect_cons, ← ih]
    rfl

theorem uctc_listBind_nonneg {α β : Type} {xs : List (ℝ × α)} {step : α → List (ℝ × β)}
    (hxs : ∀ e ∈ xs, 0 ≤ e.1) (hstep : ∀ a, ∀ q ∈ step a, 0 ≤ q.1) :
    ∀ e ∈ uctcListBind xs step, 0 ≤ e.1 := by
  induction xs with
  | nil => intro e he; cases he
  | cons p _ ih =>
    intro e he
    simp only [uctcListBind, List.flatMap_cons, List.mem_append] at he
    rcases he with hHead | hTail
    · rcases List.mem_map.mp hHead with ⟨q, hq, rfl⟩
      exact mul_nonneg (hxs p List.mem_cons_self) (hstep p.2 q hq)
    · exact ih (fun x hx => hxs x (List.mem_cons_of_mem p hx)) e hTail

theorem uctc_listBind_sum {α β : Type} {xs : List (ℝ × α)} {step : α → List (ℝ × β)}
    (hstep : ∀ a, ((step a).map Prod.fst).sum = 1) :
    ((uctcListBind xs step).map Prod.fst).sum = (xs.map Prod.fst).sum := by
  rw [← uctc_listExpect_one, uctc_listExpect_bind]
  rw [uctc_listExpect_congr (g := fun _ => 1) (fun p _ => by rw [uctc_listExpect_one, hstep p.2]),
    uctc_listExpect_one]

/-- Convert a finite distribution `FinDist A` into an equivalent weighted list `List (ℝ × A)`. -/
noncomputable def uctcFinDistToList {A : Type} [Fintype A] (μ : FinDist A) : List (ℝ × A) :=
  (Finset.univ : Finset A).toList.map (fun a => (μ.w a, a))

theorem uctc_finDistToList_nonneg {A : Type} [Fintype A] (μ : FinDist A) :
    ∀ e ∈ uctcFinDistToList μ, 0 ≤ e.1 := by
  intro e he
  rcases List.mem_map.mp he with ⟨a, _, rfl⟩
  exact μ.nonneg a

theorem uctc_listExpect_finDistToList {A : Type} [Fintype A] (μ : FinDist A) (f : A → ℝ) :
    uctcListExpect (uctcFinDistToList μ) f = ∑ a : A, μ.w a * f a := by
  unfold uctcListExpect uctcFinDistToList
  rw [List.map_map]
  exact Finset.sum_map_toList Finset.univ (fun a => μ.w a * f a)

theorem uctc_finDistToList_sum {A : Type} [Fintype A] (μ : FinDist A) :
    ((uctcFinDistToList μ).map Prod.fst).sum = 1 := by
  rw [← uctc_listExpect_one, uctc_listExpect_finDistToList]
  simp [μ.sum_eq_one]

/-- Convert a normalized nonnegative weighted list into a `FinDist (Fin l.length)`. -/
noncomputable def uctcListToFinDist {α : Type} (l : List (ℝ × α))
    (hnn : ∀ e ∈ l, 0 ≤ e.1) (hsum : (l.map Prod.fst).sum = 1) : FinDist (Fin l.length) where
  w i := (l[i.1]).1
  nonneg i := hnn l[i.1] (List.getElem_mem _)
  sum_eq_one := by
    rw [Fin.sum_univ_fun_getElem l Prod.fst, hsum]

theorem uctc_sum_listToFinDist {α : Type} (l : List (ℝ × α))
    (hnn : ∀ e ∈ l, 0 ≤ e.1) (hsum : (l.map Prod.fst).sum = 1) (f : α → ℝ) :
    ∑ i : Fin l.length, (uctcListToFinDist l hnn hsum).w i * f (l[i.1]).2 =
      uctcListExpect l f :=
  Fin.sum_univ_fun_getElem l (fun p => p.1 * f p.2)

/-- Unnormalized conditional slice of a joint weighted list on `y₂ : Out₂` divided by `p`. -/
noncomputable def uctcCondList {Out₂ α : Type} (joint : List (ℝ × (Out₂ × α))) (y₂ : Out₂)
    (p : ℝ) : List (ℝ × α) :=
  open Classical in
  joint.map (fun e => (if e.2.1 = y₂ then e.1 / p else 0, e.2.2))

theorem uctc_condList_expect {Out₂ α : Type} (joint : List (ℝ × (Out₂ × α))) (y₂ : Out₂)
    (p : ℝ) (g : α → ℝ) :
    open Classical in
    uctcListExpect (uctcCondList joint y₂ p) g =
      uctcListExpect joint (fun t => if t.1 = y₂ then g t.2 else 0) / p := by
  classical
  induction joint with
  | nil => simp [uctcCondList, uctcListExpect]
  | cons e tl ih =>
    unfold uctcCondList
    rw [List.map_cons, uctc_listExpect_cons, uctc_listExpect_cons]
    have hTail : uctcListExpect (uctcCondList tl y₂ p) g =
        uctcListExpect tl (fun t => if t.1 = y₂ then g t.2 else 0) / p := ih
    unfold uctcCondList at hTail
    rw [hTail, add_div]
    congr 1
    by_cases hy : e.2.1 = y₂
    · rw [if_pos hy, if_pos hy]
      ring
    · rw [if_neg hy, if_neg hy]
      simp

theorem uctc_condList_nonneg {Out₂ α : Type} {joint : List (ℝ × (Out₂ × α))}
    (hnn : ∀ e ∈ joint, 0 ≤ e.1) (y₂ : Out₂) {p : ℝ} (hp : 0 ≤ p) :
    ∀ e ∈ uctcCondList joint y₂ p, 0 ≤ e.1 := by
  classical
  intro e he
  unfold uctcCondList at he
  rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
  dsimp only
  split_ifs
  · exact div_nonneg (hnn x hx) hp
  · exact le_rfl

theorem uctc_listExpect_zero_of_ind_zero {Out₂ α : Type} {joint : List (ℝ × (Out₂ × α))}
    (hnn : ∀ e ∈ joint, 0 ≤ e.1) (y₂ : Out₂) (g : α → ℝ)
    (h0 : open Classical in uctcListExpect joint (fun t => if t.1 = y₂ then 1 else 0) = 0) :
    open Classical in uctcListExpect joint (fun t => if t.1 = y₂ then g t.2 else 0) = 0 := by
  classical
  induction joint with
  | nil => rfl
  | cons e tl ih =>
    rw [uctc_listExpect_cons] at h0 ⊢
    have hHeadNN : 0 ≤ e.1 * (if e.2.1 = y₂ then (1 : ℝ) else 0) :=
      mul_nonneg (hnn e List.mem_cons_self) (by split_ifs <;> norm_num)
    have hTailNN : 0 ≤ uctcListExpect tl (fun t => if t.1 = y₂ then (1 : ℝ) else 0) :=
      uctc_listExpect_nonneg (fun q hq => hnn q (List.mem_cons_of_mem e hq))
        (fun _ _ => by split_ifs <;> norm_num)
    have hHead0 : e.1 * (if e.2.1 = y₂ then (1 : ℝ) else 0) = 0 := by linarith
    have hTail0 : uctcListExpect tl (fun t => if t.1 = y₂ then (1 : ℝ) else 0) = 0 := by linarith
    have hTailG := ih (fun q hq => hnn q (List.mem_cons_of_mem e hq)) hTail0
    rw [hTailG, add_zero]
    by_cases hy : e.2.1 = y₂
    · rw [if_pos hy, mul_one] at hHead0
      rw [if_pos hy, hHead0, zero_mul]
    · rw [if_neg hy, mul_zero]

/-- Normalized Bayesian conditional mixture on `y₂ : Out₂` (with fallback `fallback` when `p = 0`). -/
noncomputable def uctcCondMix {Out₂ α : Type} (joint : List (ℝ × (Out₂ × α)))
    (hnn : ∀ e ∈ joint, 0 ≤ e.1) (y₂ : Out₂) (fallback : α) : UctcFinMix α :=
  open Classical in
  let p := uctcListExpect joint (fun t => if t.1 = y₂ then (1 : ℝ) else 0)
  if hp : p = 0 then
    uctcFinMixPure fallback
  else
    { entries := uctcCondList joint y₂ p
      nonneg := uctc_condList_nonneg hnn y₂
        (uctc_listExpect_nonneg hnn (fun _ _ => by split_ifs <;> norm_num))
      sum_eq_one := by
        rw [← uctc_listExpect_one, uctc_condList_expect]
        exact div_self hp }

theorem uctc_condMix_expect_mul {Out₂ α : Type} (joint : List (ℝ × (Out₂ × α)))
    (hnn : ∀ e ∈ joint, 0 ≤ e.1) (y₂ : Out₂) (fallback : α) (g : α → ℝ) :
    open Classical in
    uctcListExpect joint (fun t => if t.1 = y₂ then (1 : ℝ) else 0) *
      uctcListExpect (uctcCondMix joint hnn y₂ fallback).entries g =
      uctcListExpect joint (fun t => if t.1 = y₂ then g t.2 else 0) := by
  classical
  unfold uctcCondMix
  dsimp only
  set p := uctcListExpect joint (fun t => if t.1 = y₂ then (1 : ℝ) else 0)
  by_cases hp : p = 0
  · rw [dif_pos hp]
    change p * _ = _
    rw [hp, zero_mul]
    exact (uctc_listExpect_zero_of_ind_zero hnn y₂ g hp).symm
  · rw [dif_neg hp]
    dsimp only
    rw [uctc_condList_expect, mul_div_cancel₀ _ hp]

/- **Finite Layer-Cake Induction:** any `[0, M]`-bounded real observable whose upper level sets
`fun y => decide (t ≤ p y)` lie in `𝒟` has expectation difference bounded by `M * ε` under
`CompIndist 𝒟 ε μ ν`. Avoids all `MeasureTheory` while handling randomized `[0, 1]` continuations. -/
/-- Classical Boolean threshold indicator `t ≤ x` (single canonical `Decidable` choice across
all finite layer-cake and hiding-admissibility statements). -/
noncomputable def uctcGeBool (t x : ℝ) : Bool :=
  open Classical in decide (t ≤ x)

theorem uctc_geBool_of_le {t x : ℝ} (h : t ≤ x) : uctcGeBool t x = true := by
  unfold uctcGeBool
  exact decide_eq_true h

theorem uctc_geBool_of_not_le {t x : ℝ} (h : ¬ t ≤ x) : uctcGeBool t x = false := by
  unfold uctcGeBool
  exact decide_eq_false h

theorem uctc_expect_diff_le_of_compIndist_aux {Y : Type} [Fintype Y]
    {𝒟 : Set (Y → Bool)} {ε : ℝ} (hε : 0 ≤ ε) {μ ν : FinDist Y}
    (hInd : CompIndist 𝒟 ε μ ν) :
    ∀ (k : ℕ) (M : ℝ) (p : Y → ℝ),
      0 ≤ M →
      (∀ y, 0 ≤ p y ∧ p y ≤ M) →
      (∀ t : ℝ, (fun y => uctcGeBool t (p y)) ∈ 𝒟) →
      ((Finset.univ.image p).erase 0).card ≤ k →
      |∑ y : Y, μ.w y * p y - ∑ y : Y, ν.w y * p y| ≤ M * ε := by
  classical
  intro k
  induction k with
  | zero =>
    intro M p hM hp _ hCard
    have hEmpty : (Finset.univ.image p).erase 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCard)
    have hp0 : ∀ y : Y, p y = 0 := by
      intro y
      by_contra hne
      have hMem : p y ∈ (Finset.univ.image p).erase 0 :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem p (Finset.mem_univ y)⟩
      rw [hEmpty] at hMem
      exact Finset.notMem_empty _ hMem
    simp [hp0, mul_nonneg hM hε]
  | succ k ih =>
    intro M p hM hp hThresh hCard
    set S := (Finset.univ.image p).erase 0
    by_cases hS : S.Nonempty
    · set t := S.min' hS
      have htMem : t ∈ S := Finset.min'_mem S hS
      have htNe0 : t ≠ 0 := (Finset.mem_erase.mp htMem).1
      obtain ⟨y₀, _, hy₀⟩ := Finset.mem_image.mp (Finset.mem_erase.mp htMem).2
      have htPos : 0 < t := lt_of_le_of_ne (hy₀ ▸ (hp y₀).1) (Ne.symm htNe0)
      have htLeM : t ≤ M := hy₀ ▸ (hp y₀).2
      have hMt : 0 ≤ M - t := sub_nonneg.mpr htLeM
      let D_t : Y → Bool := fun y => uctcGeBool t (p y)
      let p' : Y → ℝ := fun y => p y - if t ≤ p y then t else 0
      have hpAlt : ∀ y : Y, p y = 0 ∨ t ≤ p y := by
        intro y
        by_cases hy0 : p y = 0
        · exact Or.inl hy0
        · exact Or.inr (Finset.min'_le S (p y) (Finset.mem_erase.mpr
            ⟨hy0, Finset.mem_image_of_mem p (Finset.mem_univ y)⟩))
      have hp'Bnd : ∀ y : Y, 0 ≤ p' y ∧ p' y ≤ M - t := by
        intro y
        rcases hpAlt y with hy0 | hty
        · have hnot0 : ¬ t ≤ 0 := not_le_of_gt htPos
          simp only [p', hy0, if_neg hnot0, sub_zero]
          exact ⟨le_rfl, hMt⟩
        · simp only [p', if_pos hty]
          exact ⟨sub_nonneg.mpr hty, sub_le_sub_right (hp y).2 t⟩
      have hp'Thresh : ∀ u : ℝ, (fun y => uctcGeBool u (p' y)) ∈ 𝒟 := by
        intro u
        by_cases hu : u ≤ 0
        · have hEq : (fun y => uctcGeBool u (p' y)) = (fun y => uctcGeBool 0 (p y)) := by
            funext y
            have h1 : u ≤ p' y := le_trans hu (hp'Bnd y).1
            have h2 : 0 ≤ p y := (hp y).1
            rw [uctc_geBool_of_le h1, uctc_geBool_of_le h2]
          rw [hEq]
          exact hThresh 0
        · have huPos : 0 < u := lt_of_not_ge hu
          have hEq : (fun y => uctcGeBool u (p' y)) = (fun y => uctcGeBool (t + u) (p y)) := by
            funext y
            rcases hpAlt y with hy0 | hty
            · have hnot1 : ¬ u ≤ p' y := by
                have hnot0 : ¬ t ≤ 0 := not_le_of_gt htPos
                simp only [p', hy0, if_neg hnot0, sub_zero]
                exact not_le_of_gt huPos
              have hnot2 : ¬ t + u ≤ p y := by rw [hy0]; linarith
              rw [uctc_geBool_of_not_le hnot1, uctc_geBool_of_not_le hnot2]
            · simp only [p', if_pos hty]
              have hIff : u ≤ p y - t ↔ t + u ≤ p y := by constructor <;> intro h <;> linarith
              by_cases h : u ≤ p y - t
              · rw [uctc_geBool_of_le h, uctc_geBool_of_le (hIff.mp h)]
              · rw [uctc_geBool_of_not_le h, uctc_geBool_of_not_le (fun h2 => h (hIff.mpr h2))]
          rw [hEq]
          exact hThresh (t + u)
      set S' := (Finset.univ.image p').erase 0
      have hS'Sub : S'.image (fun x => x + t) ⊆ S.erase t := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hxNe0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
        have hty : t ≤ p y := by
          rcases hpAlt y with hy0 | hty
          · exfalso
            have hnot0 : ¬ t ≤ 0 := not_le_of_gt htPos
            simp only [p', hy0, if_neg hnot0, sub_zero] at hyx
            exact hxNe0 hyx.symm
          · exact hty
        have hEq : x + t = p y := by
          simp only [p', if_pos hty] at hyx
          linarith
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hxt
          apply hxNe0
          linarith
        · rw [hEq]
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem p (Finset.mem_univ y)⟩
          intro hpy0
          linarith
      have hS'Card : S'.card ≤ k := by
        have hInj : Function.Injective (fun x : ℝ => x + t) := add_left_injective t
        have h1 : S'.card = (S'.image (fun x => x + t)).card :=
          (Finset.card_image_of_injective S' hInj).symm
        have h2 : (S'.image (fun x => x + t)).card ≤ (S.erase t).card := Finset.card_le_card hS'Sub
        have h3 : (S.erase t).card = S.card - 1 := Finset.card_erase_of_mem htMem
        have hPosCard : 1 ≤ S.card := Finset.one_le_card.mpr hS
        omega
      have hDecomp : ∀ ρ : FinDist Y,
          ∑ y : Y, ρ.w y * p y = t * acceptProb ρ D_t + ∑ y : Y, ρ.w y * p' y := by
        intro ρ
        unfold acceptProb
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hty : t ≤ p y
        · have hDt : D_t y = true := uctc_geBool_of_le hty
          rw [hDt]
          simp only [p', if_pos hty, ↓reduceIte]
          ring
        · have hDt : D_t y = false := uctc_geBool_of_not_le hty
          rw [hDt]
          simp only [p', if_neg hty, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
            sub_zero]
      have hIH := ih (M - t) p' hMt hp'Bnd hp'Thresh hS'Card
      have hAdv : |acceptProb μ D_t - acceptProb ν D_t| ≤ ε := hInd D_t (hThresh t)
      rw [hDecomp μ, hDecomp ν]
      have hRewrite :
          (t * acceptProb μ D_t + ∑ y : Y, μ.w y * p' y) -
            (t * acceptProb ν D_t + ∑ y : Y, ν.w y * p' y) =
            t * (acceptProb μ D_t - acceptProb ν D_t) +
              (∑ y : Y, μ.w y * p' y - ∑ y : Y, ν.w y * p' y) := by ring
      rw [hRewrite]
      calc |t * (acceptProb μ D_t - acceptProb ν D_t) +
              (∑ y : Y, μ.w y * p' y - ∑ y : Y, ν.w y * p' y)|
          ≤ |t * (acceptProb μ D_t - acceptProb ν D_t)| +
              |∑ y : Y, μ.w y * p' y - ∑ y : Y, ν.w y * p' y| := abs_add_le _ _
        _ = t * |acceptProb μ D_t - acceptProb ν D_t| +
              |∑ y : Y, μ.w y * p' y - ∑ y : Y, ν.w y * p' y| := by
            rw [abs_mul, abs_of_pos htPos]
        _ ≤ t * ε + (M - t) * ε :=
            add_le_add (mul_le_mul_of_nonneg_left hAdv htPos.le) hIH
        _ = M * ε := by ring
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hp0 : ∀ y : Y, p y = 0 := by
        intro y
        by_contra hne
        have hMem : p y ∈ S :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem p (Finset.mem_univ y)⟩
        rw [hEmpty] at hMem
        exact Finset.notMem_empty _ hMem
      simp [hp0, mul_nonneg hM hε]

/-- `[0, 1]`-bounded specialization of the finite layer-cake lemma. -/
theorem uctc_expect_diff_le_of_compIndist {Y : Type} [Fintype Y]
    {𝒟 : Set (Y → Bool)} {ε : ℝ} (hε : 0 ≤ ε) {μ ν : FinDist Y}
    (hInd : CompIndist 𝒟 ε μ ν) (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1)
    (hThresh : ∀ t : ℝ, (fun y => uctcGeBool t (p y)) ∈ 𝒟) :
    |∑ y : Y, μ.w y * p y - ∑ y : Y, ν.w y * p y| ≤ ε := by
  have h := uctc_expect_diff_le_of_compIndist_aux hε hInd
    ((Finset.univ.image p).erase 0).card 1 p zero_le_one hp hThresh le_rfl
  rwa [one_mul] at h

/-- Coordinate-splitting equivalence isolating index `h : Fin n` from `Fin n → α`. -/
def uctcSplitCoordEquiv {n : ℕ} {α : Type} (h : Fin n) :
    (Fin n → α) ≃ α × ({j : Fin n // j ≠ h} → α) where
  toFun f := (f h, fun j => f j.1)
  invFun p j := if hj : j = h then p.1 else p.2 ⟨j, hj⟩
  left_inv f := by
    funext j
    by_cases hj : j = h
    · subst hj; simp
    · simp [hj]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.2]

theorem uctc_sum_unifDist_splitCoord {n : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (h : Fin n) (F : (Fin n → α) → ℝ) :
    ∑ f : Fin n → α, (unifDist (Fin n → α)).w f * F f =
      ∑ rest : {j : Fin n // j ≠ h} → α,
        (unifDist ({j : Fin n // j ≠ h} → α)).w rest *
          ∑ r : α, (unifDist α).w r * F ((uctcSplitCoordEquiv h).symm (r, rest)) := by
  have hCard : Fintype.card (Fin n → α) =
      Fintype.card α * Fintype.card ({j : Fin n // j ≠ h} → α) := by
    rw [Fintype.card_congr (uctcSplitCoordEquiv h), Fintype.card_prod]
  have hCardR : (Fintype.card (Fin n → α) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card ({j : Fin n // j ≠ h} → α) : ℝ) := by
    exact_mod_cast hCard
  have hW : ∀ (r : α) (rest : {j : Fin n // j ≠ h} → α),
      (unifDist (Fin n → α)).w ((uctcSplitCoordEquiv h).symm (r, rest)) =
        (unifDist ({j : Fin n // j ≠ h} → α)).w rest * (unifDist α).w r := by
    intro r rest
    show (1 : ℝ) / (Fintype.card (Fin n → α) : ℝ) =
      ((1 : ℝ) / (Fintype.card ({j : Fin n // j ≠ h} → α) : ℝ)) * ((1 : ℝ) / (Fintype.card α : ℝ))
    rw [hCardR]
    ring
  rw [Fintype.sum_equiv (uctcSplitCoordEquiv h) _
    (fun p : α × ({j : Fin n // j ≠ h} → α) =>
      (unifDist (Fin n → α)).w ((uctcSplitCoordEquiv h).symm p) *
        F ((uctcSplitCoordEquiv h).symm p))
    (fun f => by dsimp only; rw [(uctcSplitCoordEquiv h).symm_apply_apply f])]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun rest _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hW r rest, mul_assoc]

/-! ## Section 2: Reactive UC Mother Structures (`Type 0`, `0 partial`, `0 Fintype State`) -/

/-- Reactive interactive system indexed by security parameter `lam : ℕ`.
Outputs are finite (`Fintype (Out lam)`); internal `State lam : Type` needs NO `Fintype`. -/
structure UctcReactiveSystem (In Out : ℕ → Type) [∀ lam, Fintype (Out lam)] where
  State : ℕ → Type
  init : ∀ lam, State lam
  outDist : ∀ lam, State lam → In lam → FinDist (Out lam)
  nextState : ∀ lam, State lam → In lam → Out lam → State lam

/-- Interactive environment decision tree in `Type 0` with finite probabilistic branching `rand`
(strictly positive; required so randomized stateful wrappers inline back into a single tree). -/
inductive UctcEnvTree (In Out : Type) : Type where
  | decide : Bool → UctcEnvTree In Out
  | query : In → (Out → UctcEnvTree In Out) → UctcEnvTree In Out
  | rand : (m : ℕ) → FinDist (Fin m) → (Fin m → UctcEnvTree In Out) → UctcEnvTree In Out

/-- Exact acceptance probability of environment `E` interacting with reactive system `S` from state `s`,
defined by structural recursion summing ONLY over finite `Out lam` and finite `Fin m`. -/
noncomputable def uctcExecProbFrom {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) :
    S.State lam → UctcEnvTree (In lam) (Out lam) → ℝ
  | _, .decide b => if b then 1 else 0
  | s, .query x k =>
      ∑ y : Out lam, (S.outDist lam s x).w y * uctcExecProbFrom S lam (S.nextState lam s x y) (k y)
  | s, .rand m μ k =>
      ∑ i : Fin m, μ.w i * uctcExecProbFrom S lam s (k i)

/-- Acceptance probability of environment `E` interacting with `S` from `S.init lam`. -/
noncomputable def uctcExecProb {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) : ℝ :=
  uctcExecProbFrom S lam (S.init lam) E

theorem uctc_execProbFrom_nonneg {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) :
    ∀ (E : UctcEnvTree (In lam) (Out lam)) (s : S.State lam), 0 ≤ uctcExecProbFrom S lam s E
  | .decide b, _ => by cases b <;> norm_num [uctcExecProbFrom]
  | .query x k, s =>
      Finset.sum_nonneg fun y _ =>
        mul_nonneg ((S.outDist lam s x).nonneg y)
          (uctc_execProbFrom_nonneg S lam (k y) (S.nextState lam s x y))
  | .rand _ μ k, s =>
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (μ.nonneg i) (uctc_execProbFrom_nonneg S lam (k i) s)

theorem uctc_execProbFrom_le_one {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) :
    ∀ (E : UctcEnvTree (In lam) (Out lam)) (s : S.State lam), uctcExecProbFrom S lam s E ≤ 1
  | .decide b, _ => by cases b <;> norm_num [uctcExecProbFrom]
  | .query x k, s => by
      calc ∑ y : Out lam, (S.outDist lam s x).w y *
              uctcExecProbFrom S lam (S.nextState lam s x y) (k y)
          ≤ ∑ y : Out lam, (S.outDist lam s x).w y * 1 :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left
                (uctc_execProbFrom_le_one S lam (k y) (S.nextState lam s x y))
                ((S.outDist lam s x).nonneg y)
        _ = 1 := by simp [(S.outDist lam s x).sum_eq_one]
  | .rand _ μ k, s => by
      calc ∑ i, μ.w i * uctcExecProbFrom S lam s (k i)
          ≤ ∑ i, μ.w i * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (uctc_execProbFrom_le_one S lam (k i) s) (μ.nonneg i)
        _ = 1 := by simp [μ.sum_eq_one]

theorem uctc_execProb_nonneg {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) :
    0 ≤ uctcExecProb S lam E :=
  uctc_execProbFrom_nonneg S lam E (S.init lam)

theorem uctc_execProb_le_one {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) :
    uctcExecProb S lam E ≤ 1 :=
  uctc_execProbFrom_le_one S lam E (S.init lam)

/-- Distinguishing advantage of interactive environment `E` between reactive systems `S₁` and `S₂`. -/
noncomputable def uctcAdv {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S₁ S₂ : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) : ℝ :=
  |uctcExecProb S₁ lam E - uctcExecProb S₂ lam E|

theorem uctc_adv_nonneg {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S₁ S₂ : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) :
    0 ≤ uctcAdv S₁ S₂ lam E :=
  abs_nonneg _

theorem uctc_adv_self {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) :
    uctcAdv S S lam E = 0 := by
  simp [uctcAdv]

theorem uctc_adv_symm {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S₁ S₂ : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) :
    uctcAdv S₁ S₂ lam E = uctcAdv S₂ S₁ lam E := by
  unfold uctcAdv
  rw [abs_sub_comm]

theorem uctc_adv_triangle {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S₁ S₂ S₃ : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) :
    uctcAdv S₁ S₃ lam E ≤ uctcAdv S₁ S₂ lam E + uctcAdv S₂ S₃ lam E :=
  abs_sub_le (uctcExecProb S₁ lam E) (uctcExecProb S₂ lam E) (uctcExecProb S₃ lam E)

/-- Finite-depth randomized oracle program in `Type 0` with fixed coin type `Rand : Type`. -/
inductive UctcOracleProg (Rand In Out Ret : Type) : Type where
  | pure : Ret → UctcOracleProg Rand In Out Ret
  | coin : (Rand → UctcOracleProg Rand In Out Ret) → UctcOracleProg Rand In Out Ret
  | call : In → (Out → UctcOracleProg Rand In Out Ret) → UctcOracleProg Rand In Out Ret

/-- Exact finite-support execution of an `UctcOracleProg` against an inner transition kernel. -/
noncomputable def uctcRunProg {Rand In₁ Out₁ Ret SState : Type}
    [Fintype Rand] [Fintype Out₁]
    (coinDist : FinDist Rand)
    (outDist : SState → In₁ → FinDist Out₁)
    (nextState : SState → In₁ → Out₁ → SState) :
    SState → UctcOracleProg Rand In₁ Out₁ Ret → List (ℝ × (Ret × SState))
  | s, .pure r => [(1, (r, s))]
  | s, .coin k =>
      uctcListBind (uctcFinDistToList coinDist) (fun r =>
        uctcRunProg coinDist outDist nextState s (k r))
  | s, .call x k =>
      uctcListBind (uctcFinDistToList (outDist s x)) (fun y =>
        uctcRunProg coinDist outDist nextState (nextState s x y) (k y))

theorem uctc_runProg_nonneg {Rand In₁ Out₁ Ret SState : Type}
    [Fintype Rand] [Fintype Out₁]
    (coinDist : FinDist Rand)
    (outDist : SState → In₁ → FinDist Out₁)
    (nextState : SState → In₁ → Out₁ → SState) :
    ∀ (p : UctcOracleProg Rand In₁ Out₁ Ret) (s : SState),
      ∀ e ∈ uctcRunProg coinDist outDist nextState s p, 0 ≤ e.1
  | .pure _, _ => by
      intro e he
      rcases List.mem_singleton.mp he with rfl
      exact zero_le_one
  | .coin k, s =>
      uctc_listBind_nonneg (uctc_finDistToList_nonneg coinDist)
        (fun r => uctc_runProg_nonneg coinDist outDist nextState (k r) s)
  | .call x k, s =>
      uctc_listBind_nonneg (uctc_finDistToList_nonneg (outDist s x))
        (fun y => uctc_runProg_nonneg coinDist outDist nextState (k y) (nextState s x y))

theorem uctc_runProg_sum_one {Rand In₁ Out₁ Ret SState : Type}
    [Fintype Rand] [Fintype Out₁]
    (coinDist : FinDist Rand)
    (outDist : SState → In₁ → FinDist Out₁)
    (nextState : SState → In₁ → Out₁ → SState) :
    ∀ (p : UctcOracleProg Rand In₁ Out₁ Ret) (s : SState),
      ((uctcRunProg coinDist outDist nextState s p).map Prod.fst).sum = 1
  | .pure _, _ => by simp [uctcRunProg]
  | .coin k, s => by
      unfold uctcRunProg
      rw [uctc_listBind_sum (fun r => uctc_runProg_sum_one coinDist outDist nextState (k r) s),
        uctc_finDistToList_sum]
  | .call x k, s => by
      unfold uctcRunProg
      rw [uctc_listBind_sum (fun y =>
        uctc_runProg_sum_one coinDist outDist nextState (k y) (nextState s x y)),
        uctc_finDistToList_sum]

theorem uctc_listExpect_runProg_pure {Rand In₁ Out₁ Ret SState : Type}
    [Fintype Rand] [Fintype Out₁]
    (coinDist : FinDist Rand) (outDist : SState → In₁ → FinDist Out₁)
    (nextState : SState → In₁ → Out₁ → SState) (s : SState) (r : Ret)
    (g : Ret × SState → ℝ) :
    uctcListExpect (uctcRunProg coinDist outDist nextState s (.pure r)) g = g (r, s) := by
  simp [uctcRunProg, uctcListExpect]

theorem uctc_listExpect_runProg_coin {Rand In₁ Out₁ Ret SState : Type}
    [Fintype Rand] [Fintype Out₁]
    (coinDist : FinDist Rand) (outDist : SState → In₁ → FinDist Out₁)
    (nextState : SState → In₁ → Out₁ → SState) (s : SState)
    (k : Rand → UctcOracleProg Rand In₁ Out₁ Ret) (g : Ret × SState → ℝ) :
    uctcListExpect (uctcRunProg coinDist outDist nextState s (.coin k)) g =
      ∑ r : Rand, coinDist.w r * uctcListExpect (uctcRunProg coinDist outDist nextState s (k r)) g := by
  conv_lhs => unfold uctcRunProg
  rw [uctc_listExpect_bind, uctc_listExpect_finDistToList]

theorem uctc_listExpect_runProg_call {Rand In₁ Out₁ Ret SState : Type}
    [Fintype Rand] [Fintype Out₁]
    (coinDist : FinDist Rand) (outDist : SState → In₁ → FinDist Out₁)
    (nextState : SState → In₁ → Out₁ → SState) (s : SState) (x : In₁)
    (k : Out₁ → UctcOracleProg Rand In₁ Out₁ Ret) (g : Ret × SState → ℝ) :
    uctcListExpect (uctcRunProg coinDist outDist nextState s (.call x k)) g =
      ∑ y : Out₁, (outDist s x).w y *
        uctcListExpect (uctcRunProg coinDist outDist nextState (nextState s x y) (k y)) g := by
  conv_lhs => unfold uctcRunProg
  rw [uctc_listExpect_bind, uctc_listExpect_finDistToList]

/-- Stateful randomized oracle wrapper (protocol or simulator) translating interface `(In₂, Out₂)`
onto inner oracle `(In₁, Out₁)` using finite coin law `coinDist : FinDist (Rand lam)`. -/
structure UctcWrapper (In₂ Out₂ In₁ Out₁ : ℕ → Type)
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)] where
  State : ℕ → Type
  init : ∀ lam, State lam
  Rand : ℕ → Type
  fintypeRand : ∀ lam, Fintype (Rand lam)
  coinDist : ∀ lam, @FinDist (Rand lam) (fintypeRand lam)
  step : ∀ lam, State lam → In₂ lam →
    UctcOracleProg (Rand lam) (In₁ lam) (Out₁ lam) (Out₂ lam × State lam)

/-- Joint one-step outcome list of wrapper `W` composed with reactive system `S` from belief `μ`. -/
noncomputable def uctcComposeJoint {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁) (lam : ℕ)
    (μ : UctcFinMix (W.State lam × S.State lam)) (x₂ : In₂ lam) :
    List (ℝ × (Out₂ lam × (W.State lam × S.State lam))) :=
  letI : Fintype (W.Rand lam) := W.fintypeRand lam
  (uctcListBind μ.entries (fun ws =>
    uctcRunProg (W.coinDist lam) (S.outDist lam) (S.nextState lam) ws.2 (W.step lam ws.1 x₂))).map
    (fun e => (e.1, (e.2.1.1, (e.2.1.2, e.2.2))))

theorem uctc_composeJoint_nonneg {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁) (lam : ℕ)
    (μ : UctcFinMix (W.State lam × S.State lam)) (x₂ : In₂ lam) :
    ∀ e ∈ uctcComposeJoint W S lam μ x₂, 0 ≤ e.1 := by
  letI : Fintype (W.Rand lam) := W.fintypeRand lam
  intro e he
  unfold uctcComposeJoint at he
  rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
  exact uctc_listBind_nonneg μ.nonneg
    (fun ws => uctc_runProg_nonneg (W.coinDist lam) (S.outDist lam) (S.nextState lam)
      (W.step lam ws.1 x₂) ws.2) x hx

theorem uctc_composeJoint_expect {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁) (lam : ℕ)
    (μ : UctcFinMix (W.State lam × S.State lam)) (x₂ : In₂ lam)
    (g : Out₂ lam × (W.State lam × S.State lam) → ℝ) :
    letI : Fintype (W.Rand lam) := W.fintypeRand lam
    uctcListExpect (uctcComposeJoint W S lam μ x₂) g =
      uctcListExpect μ.entries (fun ws =>
        uctcListExpect
          (uctcRunProg (W.coinDist lam) (S.outDist lam) (S.nextState lam) ws.2 (W.step lam ws.1 x₂))
          (fun t => g (t.1.1, (t.1.2, t.2)))) := by
  letI : Fintype (W.Rand lam) := W.fintypeRand lam
  have hMap : ∀ (l : List (ℝ × ((Out₂ lam × W.State lam) × S.State lam))),
      uctcListExpect (l.map (fun e => (e.1, (e.2.1.1, (e.2.1.2, e.2.2))))) g =
        uctcListExpect l (fun t => g (t.1.1, (t.1.2, t.2))) := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.map_cons, uctc_listExpect_cons, uctc_listExpect_cons, ih]
  unfold uctcComposeJoint
  rw [hMap, uctc_listExpect_bind]

theorem uctc_composeJoint_sum_one {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁) (lam : ℕ)
    (μ : UctcFinMix (W.State lam × S.State lam)) (x₂ : In₂ lam) :
    ((uctcComposeJoint W S lam μ x₂).map Prod.fst).sum = 1 := by
  letI : Fintype (W.Rand lam) := W.fintypeRand lam
  rw [← uctc_listExpect_one, uctc_composeJoint_expect]
  rw [uctc_listExpect_congr (g := fun _ => 1) (fun ws _ => by
    rw [uctc_listExpect_one,
      uctc_runProg_sum_one (W.coinDist lam) (S.outDist lam) (S.nextState lam)]),
    uctc_listExpect_one, μ.sum_eq_one]

/-- Exact composition `W^{S}` of stateful wrapper `W` atop reactive system `S`, using belief state
`UctcFinMix (W.State lam × S.State lam)` with ZERO `Fintype State` assumption. -/
noncomputable def uctcComposeSystem {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁) :
    UctcReactiveSystem In₂ Out₂ where
  State lam := UctcFinMix (W.State lam × S.State lam)
  init lam := uctcFinMixPure (W.init lam, S.init lam)
  outDist lam μ x₂ :=
    open Classical in
    { w y₂ := uctcListExpect (uctcComposeJoint W S lam μ x₂) (fun t => if t.1 = y₂ then 1 else 0)
      nonneg y₂ :=
        uctc_listExpect_nonneg (uctc_composeJoint_nonneg W S lam μ x₂)
          (fun _ _ => by split_ifs <;> norm_num)
      sum_eq_one := by
        classical
        rw [uctc_listExpect_finset_sum]
        have h1 : uctcListExpect (uctcComposeJoint W S lam μ x₂)
            (fun t => ∑ y₂ : Out₂ lam, if t.1 = y₂ then (1 : ℝ) else 0) =
            uctcListExpect (uctcComposeJoint W S lam μ x₂) (fun _ => 1) :=
          uctc_listExpect_congr fun _ _ => by simp
        rw [h1, uctc_listExpect_one, uctc_composeJoint_sum_one] }
  nextState lam μ x₂ y₂ :=
    uctcCondMix (uctcComposeJoint W S lam μ x₂) (uctc_composeJoint_nonneg W S lam μ x₂) y₂
      (W.init lam, S.init lam)

/-- Inline a single `UctcOracleProg` step of wrapper `W` into an inner `UctcEnvTree`. -/
noncomputable def uctcInlineProg {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (lam : ℕ) :
    UctcOracleProg (W.Rand lam) (In₁ lam) (Out₁ lam) (Out₂ lam × W.State lam) →
      (Out₂ lam → W.State lam → UctcEnvTree (In₁ lam) (Out₁ lam)) →
      UctcEnvTree (In₁ lam) (Out₁ lam)
  | .pure (y₂, w'), cont => cont y₂ w'
  | .coin k, cont =>
      letI : Fintype (W.Rand lam) := W.fintypeRand lam
      let e := Fintype.equivFin (W.Rand lam)
      .rand (Fintype.card (W.Rand lam)) (pushforward e (W.coinDist lam))
        (fun i => uctcInlineProg W lam (k (e.symm i)) cont)
  | .call x₁ k, cont =>
      .query x₁ (fun y₁ => uctcInlineProg W lam (k y₁) cont)

/-- Inline an outer environment `E` through wrapper `W` starting from wrapper state `w`. -/
noncomputable def uctcInlineEnv {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (lam : ℕ) :
    W.State lam → UctcEnvTree (In₂ lam) (Out₂ lam) → UctcEnvTree (In₁ lam) (Out₁ lam)
  | _, .decide b => .decide b
  | w, .query x₂ k₂ =>
      uctcInlineProg W lam (W.step lam w x₂) (fun y₂ w' => uctcInlineEnv W lam w' (k₂ y₂))
  | w, .rand m μ k =>
      .rand m μ (fun i => uctcInlineEnv W lam w (k i))

/-- Inner structural induction on `UctcOracleProg`: evaluating `uctcInlineProg` against `S`
matches taking the expectation over `uctcRunProg`. -/
theorem uctc_execProbFrom_inlineProg {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁) (lam : ℕ) :
    ∀ (p : UctcOracleProg (W.Rand lam) (In₁ lam) (Out₁ lam) (Out₂ lam × W.State lam))
      (s : S.State lam)
      (cont : Out₂ lam → W.State lam → UctcEnvTree (In₁ lam) (Out₁ lam)),
      letI : Fintype (W.Rand lam) := W.fintypeRand lam
      uctcExecProbFrom S lam s (uctcInlineProg W lam p cont) =
        uctcListExpect
          (uctcRunProg (W.coinDist lam) (S.outDist lam) (S.nextState lam) s p)
          (fun t => uctcExecProbFrom S lam t.2 (cont t.1.1 t.1.2))
  | .pure (_, _), _, _ => by
      letI : Fintype (W.Rand lam) := W.fintypeRand lam
      simp [uctcInlineProg, uctc_listExpect_runProg_pure]
  | .coin k, s, cont => by
      letI : Fintype (W.Rand lam) := W.fintypeRand lam
      let e := Fintype.equivFin (W.Rand lam)
      show ∑ i : Fin (Fintype.card (W.Rand lam)),
          (pushforward e (W.coinDist lam)).w i *
            uctcExecProbFrom S lam s (uctcInlineProg W lam (k (e.symm i)) cont) = _
      rw [sum_pushforward_mul e (W.coinDist lam)
        (fun i => uctcExecProbFrom S lam s (uctcInlineProg W lam (k (e.symm i)) cont))]
      rw [uctc_listExpect_runProg_coin]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [e.symm_apply_apply r, uctc_execProbFrom_inlineProg W S lam (k r) s cont]
  | .call x₁ k, s, cont => by
      letI : Fintype (W.Rand lam) := W.fintypeRand lam
      show ∑ y₁ : Out₁ lam, (S.outDist lam s x₁).w y₁ *
          uctcExecProbFrom S lam (S.nextState lam s x₁ y₁) (uctcInlineProg W lam (k y₁) cont) = _
      rw [uctc_listExpect_runProg_call]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [uctc_execProbFrom_inlineProg W S lam (k y₁) (S.nextState lam s x₁ y₁) cont]

/-- Outer structural induction on `UctcEnvTree`: running `E` against belief state `μ` of
`uctcComposeSystem W S` equals the `μ`-expectation of running `uctcInlineEnv W` against `S`. -/
theorem uctc_execProbFrom_compose_eq_expect {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁) (lam : ℕ) :
    ∀ (E : UctcEnvTree (In₂ lam) (Out₂ lam))
      (μ : UctcFinMix (W.State lam × S.State lam)),
      uctcExecProbFrom (uctcComposeSystem W S) lam μ E =
        uctcListExpect μ.entries (fun ws =>
          uctcExecProbFrom S lam ws.2 (uctcInlineEnv W lam ws.1 E))
  | .decide _, μ => by
      unfold uctcExecProbFrom uctcInlineEnv uctcExecProbFrom
      rw [uctc_listExpect_const, μ.sum_eq_one, one_mul]
  | .rand m μr k, μ => by
      show ∑ i : Fin m, μr.w i * uctcExecProbFrom (uctcComposeSystem W S) lam μ (k i) =
        uctcListExpect μ.entries (fun ws =>
          ∑ i : Fin m, μr.w i * uctcExecProbFrom S lam ws.2 (uctcInlineEnv W lam ws.1 (k i)))
      have hStep : ∀ i : Fin m,
          uctcExecProbFrom (uctcComposeSystem W S) lam μ (k i) =
            uctcListExpect μ.entries (fun ws =>
              uctcExecProbFrom S lam ws.2 (uctcInlineEnv W lam ws.1 (k i))) :=
        fun i => uctc_execProbFrom_compose_eq_expect W S lam (k i) μ
      simp_rw [hStep]
      rw [← uctc_listExpect_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact uctc_listExpect_mul_left (μr.w i) μ.entries _
  | .query x₂ k₂, μ => by
      classical
      letI : Fintype (W.Rand lam) := W.fintypeRand lam
      show ∑ y₂ : Out₂ lam, ((uctcComposeSystem W S).outDist lam μ x₂).w y₂ *
          uctcExecProbFrom (uctcComposeSystem W S) lam ((uctcComposeSystem W S).nextState lam μ x₂ y₂) (k₂ y₂) =
        uctcListExpect μ.entries (fun ws =>
          uctcExecProbFrom S lam ws.2
            (uctcInlineProg W lam (W.step lam ws.1 x₂) (fun y₂ w' => uctcInlineEnv W lam w' (k₂ y₂))))
      have hIH : ∀ y₂ : Out₂ lam,
          uctcExecProbFrom (uctcComposeSystem W S) lam
              ((uctcComposeSystem W S).nextState lam μ x₂ y₂) (k₂ y₂) =
            uctcListExpect ((uctcComposeSystem W S).nextState lam μ x₂ y₂).entries (fun ws =>
              uctcExecProbFrom S lam ws.2 (uctcInlineEnv W lam ws.1 (k₂ y₂))) :=
        fun y₂ => uctc_execProbFrom_compose_eq_expect W S lam (k₂ y₂) _
      simp_rw [hIH]
      have hCond : ∀ y₂ : Out₂ lam,
          ((uctcComposeSystem W S).outDist lam μ x₂).w y₂ *
            uctcListExpect ((uctcComposeSystem W S).nextState lam μ x₂ y₂).entries (fun ws =>
              uctcExecProbFrom S lam ws.2 (uctcInlineEnv W lam ws.1 (k₂ y₂))) =
          uctcListExpect (uctcComposeJoint W S lam μ x₂)
            (fun t => if t.1 = y₂ then
              uctcExecProbFrom S lam t.2.2 (uctcInlineEnv W lam t.2.1 (k₂ y₂)) else 0) :=
        fun y₂ => uctc_condMix_expect_mul (uctcComposeJoint W S lam μ x₂)
          (uctc_composeJoint_nonneg W S lam μ x₂) y₂ (W.init lam, S.init lam)
          (fun ws => uctcExecProbFrom S lam ws.2 (uctcInlineEnv W lam ws.1 (k₂ y₂)))
      simp_rw [hCond]
      rw [uctc_listExpect_finset_sum]
      have hCollapse : uctcListExpect (uctcComposeJoint W S lam μ x₂)
          (fun t => ∑ y₂ : Out₂ lam, if t.1 = y₂ then
            uctcExecProbFrom S lam t.2.2 (uctcInlineEnv W lam t.2.1 (k₂ y₂)) else 0) =
          uctcListExpect (uctcComposeJoint W S lam μ x₂)
            (fun t => uctcExecProbFrom S lam t.2.2 (uctcInlineEnv W lam t.2.1 (k₂ t.1))) :=
        uctc_listExpect_congr fun p _ => by simp
      rw [hCollapse, uctc_composeJoint_expect]
      exact uctc_listExpect_congr fun ws _ =>
        (uctc_execProbFrom_inlineProg W S lam (W.step lam ws.2.1 x₂) ws.2.2
          (fun y₂ w' => uctcInlineEnv W lam w' (k₂ y₂))).symm

/-- **Exact Double-Induction Equivalence (`uctc_execProb_compose_eq_inline`):**
Executing any interactive environment `E` against `uctcComposeSystem W S` has the EXACT same
acceptance probability as executing `uctcInlineEnv W lam (W.init lam) E` against `S`. -/
theorem uctc_execProb_compose_eq_inline {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁) (S : UctcReactiveSystem In₁ Out₁)
    (lam : ℕ) (E : UctcEnvTree (In₂ lam) (Out₂ lam)) :
    uctcExecProb (uctcComposeSystem W S) lam E =
      uctcExecProb S lam (uctcInlineEnv W lam (W.init lam) E) := by
  unfold uctcExecProb
  rw [uctc_execProbFrom_compose_eq_expect]
  simp [uctcComposeSystem, uctcFinMixPure, uctcListExpect]

/-- Identity pass-through wrapper forwarding every query directly to the inner system. -/
noncomputable def uctcIdWrapper {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)] :
    UctcWrapper In Out In Out where
  State _ := Unit
  init _ := ()
  Rand _ := Unit
  fintypeRand _ := inferInstance
  coinDist _ := diracDist ()
  step _ _ x := .call x (fun y => .pure (y, ()))

theorem uctc_inlineEnv_id {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)] (lam : ℕ) :
    ∀ E : UctcEnvTree (In lam) (Out lam), uctcInlineEnv uctcIdWrapper lam () E = E
  | .decide _ => rfl
  | .query x k => by
      show UctcEnvTree.query x (fun y => uctcInlineEnv uctcIdWrapper lam () (k y)) = _
      congr 1
      exact funext fun y => uctc_inlineEnv_id lam (k y)
  | .rand m μ k => by
      show UctcEnvTree.rand m μ (fun i => uctcInlineEnv uctcIdWrapper lam () (k i)) = _
      congr 1
      exact funext fun i => uctc_inlineEnv_id lam (k i)

theorem uctc_execProb_idWrapper {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (S : UctcReactiveSystem In Out) (lam : ℕ) (E : UctcEnvTree (In lam) (Out lam)) :
    uctcExecProb (uctcComposeSystem uctcIdWrapper S) lam E = uctcExecProb S lam E := by
  rw [uctc_execProb_compose_eq_inline]
  exact congrArg (uctcExecProb S lam) (uctc_inlineEnv_id lam E)

/-- Lift an inner oracle program of `W₂` to use joint coin space `W₁.Rand lam × W₂.Rand lam`. -/
def uctcLiftProgRight {R₁ R₂ In₀ Out₀ Ret : Type} :
    UctcOracleProg R₂ In₀ Out₀ Ret → UctcOracleProg (R₁ × R₂) In₀ Out₀ Ret
  | .pure r => .pure r
  | .coin k => .coin (fun r => uctcLiftProgRight (k r.2))
  | .call x k => .call x (fun y => uctcLiftProgRight (k y))

/-- Bind a `UctcOracleProg` over joint coins `R₁ × R₂` with continuation `f`. -/
def uctcBindProg {R In Out A B : Type} :
    UctcOracleProg R In Out A → (A → UctcOracleProg R In Out B) → UctcOracleProg R In Out B
  | .pure a, f => f a
  | .coin k, f => .coin (fun r => uctcBindProg (k r) f)
  | .call x k, f => .call x (fun y => uctcBindProg (k y) f)

/-- Translate an outer oracle program of `W₁` into a composed program calling `W₂`. -/
def uctcComposeStep {In₂ Out₂ In₁ Out₁ In₀ Out₀ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)] [∀ lam, Fintype (Out₀ lam)]
    (W₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (W₂ : UctcWrapper In₁ Out₁ In₀ Out₀) (lam : ℕ) :
    UctcOracleProg (W₁.Rand lam) (In₁ lam) (Out₁ lam) (Out₂ lam × W₁.State lam) →
      W₂.State lam →
      UctcOracleProg (W₁.Rand lam × W₂.Rand lam) (In₀ lam) (Out₀ lam)
        (Out₂ lam × (W₁.State lam × W₂.State lam))
  | .pure (y₂, w₁'), w₂ => .pure (y₂, (w₁', w₂))
  | .coin k₁, w₂ => .coin (fun r => uctcComposeStep W₁ W₂ lam (k₁ r.1) w₂)
  | .call x₁ k₁, w₂ =>
      uctcBindProg (uctcLiftProgRight (R₁ := W₁.Rand lam) (W₂.step lam w₂ x₁))
        (fun p => uctcComposeStep W₁ W₂ lam (k₁ p.1) p.2)

/-- Composition `W₁ ∘ W₂` of two stateful wrappers `W₁` (outer) and `W₂` (inner). -/
noncomputable def uctcComposeWrapper {In₂ Out₂ In₁ Out₁ In₀ Out₀ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)] [∀ lam, Fintype (Out₀ lam)]
    (W₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (W₂ : UctcWrapper In₁ Out₁ In₀ Out₀) :
    UctcWrapper In₂ Out₂ In₀ Out₀ where
  State lam := W₁.State lam × W₂.State lam
  init lam := (W₁.init lam, W₂.init lam)
  Rand lam := W₁.Rand lam × W₂.Rand lam
  fintypeRand lam := @instFintypeProd (W₁.Rand lam) (W₂.Rand lam) (W₁.fintypeRand lam) (W₂.fintypeRand lam)
  coinDist lam :=
    letI : Fintype (W₁.Rand lam) := W₁.fintypeRand lam
    letI : Fintype (W₂.Rand lam) := W₂.fintypeRand lam
    FiniteProb.prodDist (W₁.coinDist lam) (W₂.coinDist lam)
  step lam w x₂ := uctcComposeStep W₁ W₂ lam (W₁.step lam w.1 x₂) w.2

theorem uctc_inlineProg_bind_liftRight {In₂ Out₂ In₁ Out₁ In₀ Out₀ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)] [∀ lam, Fintype (Out₀ lam)]
    (W₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (W₂ : UctcWrapper In₁ Out₁ In₀ Out₀)
    (S : UctcReactiveSystem In₀ Out₀) (lam : ℕ) :
    ∀ (p₂ : UctcOracleProg (W₂.Rand lam) (In₀ lam) (Out₀ lam) (Out₁ lam × W₂.State lam))
      (s : S.State lam)
      (f : Out₁ lam × W₂.State lam →
        UctcOracleProg (W₁.Rand lam × W₂.Rand lam) (In₀ lam) (Out₀ lam)
          (Out₂ lam × (W₁.State lam × W₂.State lam)))
      (contC : Out₂ lam → W₁.State lam × W₂.State lam → UctcEnvTree (In₀ lam) (Out₀ lam))
      (cont₂ : Out₁ lam → W₂.State lam → UctcEnvTree (In₀ lam) (Out₀ lam)),
      (∀ (y₁ : Out₁ lam) (w₂' : W₂.State lam) (s' : S.State lam),
        uctcExecProbFrom S lam s'
          (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam (f (y₁, w₂')) contC) =
        uctcExecProbFrom S lam s' (cont₂ y₁ w₂')) →
      uctcExecProbFrom S lam s
        (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
          (uctcBindProg (uctcLiftProgRight (R₁ := W₁.Rand lam) p₂) f) contC) =
      uctcExecProbFrom S lam s (uctcInlineProg W₂ lam p₂ cont₂)
  | .pure (y₁, w₂'), s, _, _, _, hMatch => hMatch y₁ w₂' s
  | .coin k₂, s, f, contC, cont₂, hMatch => by
      letI : Fintype (W₁.Rand lam) := W₁.fintypeRand lam
      letI : Fintype (W₂.Rand lam) := W₂.fintypeRand lam
      let eC := Fintype.equivFin (W₁.Rand lam × W₂.Rand lam)
      let e₂ := Fintype.equivFin (W₂.Rand lam)
      show ∑ i : Fin (Fintype.card (W₁.Rand lam × W₂.Rand lam)),
          (pushforward eC (FiniteProb.prodDist (W₁.coinDist lam) (W₂.coinDist lam))).w i *
            uctcExecProbFrom S lam s
              (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
                (uctcBindProg (uctcLiftProgRight (k₂ (eC.symm i).2)) f) contC) =
          ∑ j : Fin (Fintype.card (W₂.Rand lam)),
            (pushforward e₂ (W₂.coinDist lam)).w j *
              uctcExecProbFrom S lam s (uctcInlineProg W₂ lam (k₂ (e₂.symm j)) cont₂)
      rw [sum_pushforward_mul eC, sum_pushforward_mul e₂]
      simp_rw [eC.symm_apply_apply, e₂.symm_apply_apply]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      have hInner : ∀ r₁ : W₁.Rand lam,
          uctcExecProbFrom S lam s
            (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
              (uctcBindProg (uctcLiftProgRight (k₂ r₂)) f) contC) =
          uctcExecProbFrom S lam s (uctcInlineProg W₂ lam (k₂ r₂) cont₂) :=
        fun _ => uctc_inlineProg_bind_liftRight W₁ W₂ S lam (k₂ r₂) s f contC cont₂ hMatch
      have hCongr :
          (∑ r₁ : W₁.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
            uctcExecProbFrom S lam s
              (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
                (uctcBindProg (uctcLiftProgRight (k₂ r₂)) f) contC)) =
          ∑ r₁ : W₁.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
            uctcExecProbFrom S lam s (uctcInlineProg W₂ lam (k₂ r₂) cont₂) :=
        Finset.sum_congr rfl fun r₁ _ => congrArg _ (hInner r₁)
      change (∑ r₁ : W₁.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
          uctcExecProbFrom S lam s
            (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
              (uctcBindProg (uctcLiftProgRight (k₂ r₂)) f) contC)) = _
      rw [hCongr]
      have hFac : (∑ r₁ : W₁.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
          uctcExecProbFrom S lam s (uctcInlineProg W₂ lam (k₂ r₂) cont₂)) =
          (∑ r₁ : W₁.Rand lam, (W₁.coinDist lam).w r₁) *
            ((W₂.coinDist lam).w r₂ * uctcExecProbFrom S lam s (uctcInlineProg W₂ lam (k₂ r₂) cont₂)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => by ring
      rw [hFac, (W₁.coinDist lam).sum_eq_one, one_mul]
  | .call x₀ k₂, s, f, contC, cont₂, hMatch => by
      show ∑ y₀ : Out₀ lam, (S.outDist lam s x₀).w y₀ *
          uctcExecProbFrom S lam (S.nextState lam s x₀ y₀)
            (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
              (uctcBindProg (uctcLiftProgRight (k₂ y₀)) f) contC) =
        ∑ y₀ : Out₀ lam, (S.outDist lam s x₀).w y₀ *
          uctcExecProbFrom S lam (S.nextState lam s x₀ y₀)
            (uctcInlineProg W₂ lam (k₂ y₀) cont₂)
      refine Finset.sum_congr rfl fun y₀ _ => ?_
      rw [uctc_inlineProg_bind_liftRight W₁ W₂ S lam (k₂ y₀) (S.nextState lam s x₀ y₀) f contC cont₂ hMatch]

theorem uctc_inlineProg_composeStep {In₂ Out₂ In₁ Out₁ In₀ Out₀ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)] [∀ lam, Fintype (Out₀ lam)]
    (W₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (W₂ : UctcWrapper In₁ Out₁ In₀ Out₀)
    (S : UctcReactiveSystem In₀ Out₀) (lam : ℕ) :
    ∀ (p₁ : UctcOracleProg (W₁.Rand lam) (In₁ lam) (Out₁ lam) (Out₂ lam × W₁.State lam))
      (w₂ : W₂.State lam) (s : S.State lam)
      (contC : Out₂ lam → W₁.State lam × W₂.State lam → UctcEnvTree (In₀ lam) (Out₀ lam))
      (cont₁ : Out₂ lam → W₁.State lam → UctcEnvTree (In₁ lam) (Out₁ lam)),
      (∀ (y₂ : Out₂ lam) (w₁' : W₁.State lam) (w₂' : W₂.State lam) (s' : S.State lam),
        uctcExecProbFrom S lam s' (contC y₂ (w₁', w₂')) =
        uctcExecProbFrom S lam s' (uctcInlineEnv W₂ lam w₂' (cont₁ y₂ w₁'))) →
      uctcExecProbFrom S lam s
        (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam (uctcComposeStep W₁ W₂ lam p₁ w₂) contC) =
      uctcExecProbFrom S lam s (uctcInlineEnv W₂ lam w₂ (uctcInlineProg W₁ lam p₁ cont₁))
  | .pure (y₂, w₁'), w₂, s, _, _, hMatch => hMatch y₂ w₁' w₂ s
  | .coin k₁, w₂, s, contC, cont₁, hMatch => by
      letI : Fintype (W₁.Rand lam) := W₁.fintypeRand lam
      letI : Fintype (W₂.Rand lam) := W₂.fintypeRand lam
      let eC := Fintype.equivFin (W₁.Rand lam × W₂.Rand lam)
      let e₁ := Fintype.equivFin (W₁.Rand lam)
      show ∑ i : Fin (Fintype.card (W₁.Rand lam × W₂.Rand lam)),
          (pushforward eC (FiniteProb.prodDist (W₁.coinDist lam) (W₂.coinDist lam))).w i *
            uctcExecProbFrom S lam s
              (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
                (uctcComposeStep W₁ W₂ lam (k₁ (eC.symm i).1) w₂) contC) =
          ∑ j : Fin (Fintype.card (W₁.Rand lam)),
            (pushforward e₁ (W₁.coinDist lam)).w j *
              uctcExecProbFrom S lam s (uctcInlineEnv W₂ lam w₂ (uctcInlineProg W₁ lam (k₁ (e₁.symm j)) cont₁))
      rw [sum_pushforward_mul eC, sum_pushforward_mul e₁]
      simp_rw [eC.symm_apply_apply, e₁.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      have hInner : ∀ r₂ : W₂.Rand lam,
          uctcExecProbFrom S lam s
            (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
              (uctcComposeStep W₁ W₂ lam (k₁ r₁) w₂) contC) =
          uctcExecProbFrom S lam s (uctcInlineEnv W₂ lam w₂ (uctcInlineProg W₁ lam (k₁ r₁) cont₁)) :=
        fun _ => uctc_inlineProg_composeStep W₁ W₂ S lam (k₁ r₁) w₂ s contC cont₁ hMatch
      have hCongr :
          (∑ r₂ : W₂.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
            uctcExecProbFrom S lam s
              (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
                (uctcComposeStep W₁ W₂ lam (k₁ r₁) w₂) contC)) =
          ∑ r₂ : W₂.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
            uctcExecProbFrom S lam s (uctcInlineEnv W₂ lam w₂ (uctcInlineProg W₁ lam (k₁ r₁) cont₁)) :=
        Finset.sum_congr rfl fun r₂ _ => congrArg _ (hInner r₂)
      change (∑ r₂ : W₂.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
          uctcExecProbFrom S lam s
            (uctcInlineProg (uctcComposeWrapper W₁ W₂) lam
              (uctcComposeStep W₁ W₂ lam (k₁ r₁) w₂) contC)) = _
      rw [hCongr]
      have hFac : (∑ r₂ : W₂.Rand lam, (W₁.coinDist lam).w r₁ * (W₂.coinDist lam).w r₂ *
          uctcExecProbFrom S lam s (uctcInlineEnv W₂ lam w₂ (uctcInlineProg W₁ lam (k₁ r₁) cont₁))) =
          (W₁.coinDist lam).w r₁ * (∑ r₂ : W₂.Rand lam, (W₂.coinDist lam).w r₂) *
            uctcExecProbFrom S lam s (uctcInlineEnv W₂ lam w₂ (uctcInlineProg W₁ lam (k₁ r₁) cont₁)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hFac, (W₂.coinDist lam).sum_eq_one, mul_one]
  | .call x₁ k₁, w₂, s, contC, cont₁, hMatch =>
      uctc_inlineProg_bind_liftRight W₁ W₂ S lam (W₂.step lam w₂ x₁) s
        (fun p => uctcComposeStep W₁ W₂ lam (k₁ p.1) p.2) contC
        (fun y₁ w₂' => uctcInlineEnv W₂ lam w₂' (uctcInlineProg W₁ lam (k₁ y₁) cont₁))
        (fun y₁ w₂' s' => uctc_inlineProg_composeStep W₁ W₂ S lam (k₁ y₁) w₂' s' contC cont₁ hMatch)

theorem uctc_inlineEnv_composeWrapper {In₂ Out₂ In₁ Out₁ In₀ Out₀ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)] [∀ lam, Fintype (Out₀ lam)]
    (W₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (W₂ : UctcWrapper In₁ Out₁ In₀ Out₀)
    (S : UctcReactiveSystem In₀ Out₀) (lam : ℕ) :
    ∀ (E : UctcEnvTree (In₂ lam) (Out₂ lam))
      (w₁ : W₁.State lam) (w₂ : W₂.State lam) (s : S.State lam),
      uctcExecProbFrom S lam s (uctcInlineEnv (uctcComposeWrapper W₁ W₂) lam (w₁, w₂) E) =
        uctcExecProbFrom S lam s (uctcInlineEnv W₂ lam w₂ (uctcInlineEnv W₁ lam w₁ E))
  | .decide _, _, _, _ => rfl
  | .rand _ μ k, w₁, w₂, s => by
      show ∑ i, μ.w i * uctcExecProbFrom S lam s
          (uctcInlineEnv (uctcComposeWrapper W₁ W₂) lam (w₁, w₂) (k i)) =
        ∑ i, μ.w i * uctcExecProbFrom S lam s
          (uctcInlineEnv W₂ lam w₂ (uctcInlineEnv W₁ lam w₁ (k i)))
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_inlineEnv_composeWrapper W₁ W₂ S lam (k i) w₁ w₂ s]
  | .query x₂ k₂, w₁, w₂, s =>
      uctc_inlineProg_composeStep W₁ W₂ S lam (W₁.step lam w₁ x₂) w₂ s
        (fun y₂ w' => uctcInlineEnv (uctcComposeWrapper W₁ W₂) lam w' (k₂ y₂))
        (fun y₂ w₁' => uctcInlineEnv W₁ lam w₁' (k₂ y₂))
        (fun y₂ w₁' w₂' s' => uctc_inlineEnv_composeWrapper W₁ W₂ S lam (k₂ y₂) w₁' w₂' s')

/-- **Wrapper Composition Associativity (`uctc_execProb_composeWrapper`):**
`(W₁ ∘ W₂)^{S}` and `W₁^{W₂^{S}}` induce identical execution probabilities on every environment. -/
theorem uctc_execProb_composeWrapper {In₂ Out₂ In₁ Out₁ In₀ Out₀ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)] [∀ lam, Fintype (Out₀ lam)]
    (W₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (W₂ : UctcWrapper In₁ Out₁ In₀ Out₀)
    (S : UctcReactiveSystem In₀ Out₀) (lam : ℕ) (E : UctcEnvTree (In₂ lam) (Out₂ lam)) :
    uctcExecProb (uctcComposeSystem (uctcComposeWrapper W₁ W₂) S) lam E =
      uctcExecProb (uctcComposeSystem W₁ (uctcComposeSystem W₂ S)) lam E := by
  rw [uctc_execProb_compose_eq_inline, uctc_execProb_compose_eq_inline,
    uctc_execProb_compose_eq_inline]
  exact uctc_inlineEnv_composeWrapper W₁ W₂ S lam E (W₁.init lam) (W₂.init lam) (S.init lam)

/-- Asymptotic reactive indistinguishability under environment family `𝒟`. -/
def UctcIndist {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (𝒟 : ∀ lam, Set (UctcEnvTree (In lam) (Out lam)))
    (S₁ S₂ : UctcReactiveSystem In Out) : Prop :=
  ∃ ε : ℕ → ℝ, Negligible ε ∧ ∀ lam, ∀ E ∈ 𝒟 lam, uctcAdv S₁ S₂ lam E ≤ ε lam

/-- **Universal Composability Realization (`UctcUCRealizes`):**
`Real` UC-realizes `Ideal` via simulator `Sim` against environment class `𝒟` when a single
`PolyTimeOversight.Negligible` bound dominates `uctcAdv Real (Sim^{Ideal}) lam E` for all `E ∈ 𝒟 lam`. -/
def UctcUCRealizes {In Out InI OutI : ℕ → Type}
    [∀ lam, Fintype (Out lam)] [∀ lam, Fintype (OutI lam)]
    (𝒟 : ∀ lam, Set (UctcEnvTree (In lam) (Out lam)))
    (Real : UctcReactiveSystem In Out)
    (Ideal : UctcReactiveSystem InI OutI)
    (Sim : UctcWrapper In Out InI OutI) : Prop :=
  UctcIndist 𝒟 Real (uctcComposeSystem Sim Ideal)

/-- Environment-class closure under inlining a stateful wrapper `W`. -/
def UctcEnvClosedUnder {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (W : UctcWrapper In₂ Out₂ In₁ Out₁)
    (𝒟₂ : ∀ lam, Set (UctcEnvTree (In₂ lam) (Out₂ lam)))
    (𝒟₁ : ∀ lam, Set (UctcEnvTree (In₁ lam) (Out₁ lam))) : Prop :=
  ∀ lam, ∀ E ∈ 𝒟₂ lam, uctcInlineEnv W lam (W.init lam) E ∈ 𝒟₁ lam

/-- Stateless reactive system emitting independent draws from `μ lam` on every query. -/
def uctcOneShotSystem {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    (μ : ∀ lam, FinDist (Y lam)) : UctcReactiveSystem (fun _ => Unit) Y where
  State _ := Unit
  init _ := ()
  outDist lam _ _ := μ lam
  nextState _ _ _ _ := ()

/-- Canonical 1-query environment evaluating Boolean distinguisher `D : Y → Bool`. -/
def uctcOneQueryEnv {Y : Type} (D : Y → Bool) : UctcEnvTree Unit Y :=
  .query () (fun y => .decide (D y))

/-- Lift a one-shot distinguisher class `𝒟 ⊆ (Y → Bool)` to 1-query UC environments. -/
def uctcOneQuerySet {Y : Type} (𝒟 : Set (Y → Bool)) : Set (UctcEnvTree Unit Y) :=
  uctcOneQueryEnv '' 𝒟

theorem uctc_execProb_oneShot_oneQuery {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    (μ : ∀ lam, FinDist (Y lam)) (lam : ℕ) (D : Y lam → Bool) :
    uctcExecProb (uctcOneShotSystem μ) lam (uctcOneQueryEnv D) = acceptProb (μ lam) D := by
  simp only [uctcExecProb, uctcExecProbFrom, uctcOneShotSystem, uctcOneQueryEnv, acceptProb]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases D y <;> simp

/-- **Exact Bridge to `PolyTimeOversight.AsympCompIndist` (`uctc_one_query_iff_asympCompIndist`):**
One-query UC realization with `uctcIdWrapper` coincides identically with `AsympCompIndist`. -/
theorem uctc_one_query_iff_asympCompIndist {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    (𝒟 : ∀ lam, Set (Y lam → Bool)) (μ ν : ∀ lam, FinDist (Y lam)) :
    UctcUCRealizes (fun lam => uctcOneQuerySet (𝒟 lam))
      (uctcOneShotSystem μ) (uctcOneShotSystem ν) uctcIdWrapper ↔
      AsympCompIndist 𝒟 μ ν := by
  constructor
  · rintro ⟨ε, hε, hBound⟩
    refine ⟨ε, hε, fun lam D hD => ?_⟩
    have h := hBound lam (uctcOneQueryEnv D) ⟨D, hD, rfl⟩
    unfold uctcAdv at h
    rw [uctc_execProb_idWrapper, uctc_execProb_oneShot_oneQuery,
      uctc_execProb_oneShot_oneQuery] at h
    exact h
  · rintro ⟨ε, hε, hBound⟩
    refine ⟨ε, hε, fun lam E hE => ?_⟩
    rcases hE with ⟨D, hD, rfl⟩
    unfold uctcAdv
    rw [uctc_execProb_idWrapper, uctc_execProb_oneShot_oneQuery,
      uctc_execProb_oneShot_oneQuery]
    exact hBound lam D hD

/-! ## Section 3: Flagship Theorem 5 — Universal Composition, `q(lam)`-Session Hybrid & Walls -/

/-- Sequential transitivity of UC realization via `uctcComposeWrapper`. -/
theorem uctc_uc_transitive {In₁ Out₁ In₂ Out₂ In₃ Out₃ : ℕ → Type}
    [∀ lam, Fintype (Out₁ lam)] [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₃ lam)]
    {𝒟₁ : ∀ lam, Set (UctcEnvTree (In₁ lam) (Out₁ lam))}
    {𝒟₂ : ∀ lam, Set (UctcEnvTree (In₂ lam) (Out₂ lam))}
    {S₁ : UctcReactiveSystem In₁ Out₁} {S₂ : UctcReactiveSystem In₂ Out₂}
    {S₃ : UctcReactiveSystem In₃ Out₃}
    {Sim₁ : UctcWrapper In₁ Out₁ In₂ Out₂} {Sim₂ : UctcWrapper In₂ Out₂ In₃ Out₃}
    (h12 : UctcUCRealizes 𝒟₁ S₁ S₂ Sim₁)
    (h23 : UctcUCRealizes 𝒟₂ S₂ S₃ Sim₂)
    (hClosed : UctcEnvClosedUnder Sim₁ 𝒟₁ 𝒟₂) :
    UctcUCRealizes 𝒟₁ S₁ S₃ (uctcComposeWrapper Sim₁ Sim₂) := by
  obtain ⟨ε₁, hε₁, hB₁⟩ := h12
  obtain ⟨ε₂, hε₂, hB₂⟩ := h23
  refine ⟨fun lam => ε₁ lam + ε₂ lam, negl_add hε₁ hε₂, fun lam E hE => ?_⟩
  have hStep1 := hB₁ lam E hE
  have hStep2 : uctcAdv (uctcComposeSystem Sim₁ S₂)
      (uctcComposeSystem (uctcComposeWrapper Sim₁ Sim₂) S₃) lam E ≤ ε₂ lam := by
    unfold uctcAdv
    rw [uctc_execProb_composeWrapper, uctc_execProb_compose_eq_inline,
      uctc_execProb_compose_eq_inline]
    exact hB₂ lam (uctcInlineEnv Sim₁ lam (Sim₁.init lam) E) (hClosed lam E hE)
  exact le_trans (uctc_adv_triangle S₁ (uctcComposeSystem Sim₁ S₂)
    (uctcComposeSystem (uctcComposeWrapper Sim₁ Sim₂) S₃) lam E) (add_le_add hStep1 hStep2)

/-- Port-respecting two-port reactive system (honest queries return `Sum.inl`, adversarial queries
return `Sum.inr` with probability `1`). -/
def UctcPortRespecting {HIn HOut AIn AOut : ℕ → Type}
    [∀ lam, Fintype (HOut lam)] [∀ lam, Fintype (AOut lam)]
    (S : UctcReactiveSystem (fun lam => HIn lam ⊕ AIn lam) (fun lam => HOut lam ⊕ AOut lam)) : Prop :=
  ∀ lam s,
    (∀ h a, (S.outDist lam s (Sum.inl h)).w (Sum.inr a) = 0) ∧
    (∀ a h, (S.outDist lam s (Sum.inr a)).w (Sum.inl h) = 0)

/-- Lift an honest-port oracle program into a two-port program calling `Sum.inl`. -/
def uctcLiftHonestProg {R HIn₁ HOut₁ HOut₂ AIn AOut WState : Type} (w : WState) :
    UctcOracleProg R HIn₁ HOut₁ (HOut₂ × WState) →
      UctcOracleProg R (HIn₁ ⊕ AIn) (HOut₁ ⊕ AOut) ((HOut₂ ⊕ AOut) × WState)
  | .pure (y₂, w') => .pure (Sum.inl y₂, w')
  | .coin k => .coin (fun r => uctcLiftHonestProg w (k r))
  | .call h₁ k =>
      .call (Sum.inl h₁) (fun y => match y with
        | Sum.inl y₁ => uctcLiftHonestProg w (k y₁)
        | Sum.inr a => .pure (Sum.inr a, w))

/-- Lift a pure honest-port protocol `ρ` to a two-port wrapper forwarding adversarial port `AIn`
untouched to the underlying subroutine. -/
noncomputable def uctcLiftHonest {HIn₂ HOut₂ HIn₁ HOut₁ AIn AOut : ℕ → Type}
    [∀ lam, Fintype (HOut₂ lam)] [∀ lam, Fintype (HOut₁ lam)]
    [∀ lam, Fintype (AOut lam)] [∀ lam, Nonempty (AOut lam)]
    (ρ : UctcWrapper HIn₂ HOut₂ HIn₁ HOut₁) :
    UctcWrapper (fun lam => HIn₂ lam ⊕ AIn lam) (fun lam => HOut₂ lam ⊕ AOut lam)
      (fun lam => HIn₁ lam ⊕ AIn lam) (fun lam => HOut₁ lam ⊕ AOut lam) where
  State := ρ.State
  init := ρ.init
  Rand := ρ.Rand
  fintypeRand := ρ.fintypeRand
  coinDist := ρ.coinDist
  step lam w x := match x with
    | Sum.inl h₂ => uctcLiftHonestProg w (ρ.step lam w h₂)
    | Sum.inr a =>
        .call (Sum.inr a) (fun y => match y with
          | Sum.inr b => .pure (Sum.inr b, w)
          | Sum.inl _ => .pure (Sum.inr (Classical.arbitrary (AOut lam)), w))

/-- Lift an adversarial-port simulator program into a two-port program calling `Sum.inr`. -/
def uctcLiftAdvProg {R HIn HOut AOut₂ AIn₁ AOut₁ WState : Type} (w : WState) :
    UctcOracleProg R AIn₁ AOut₁ (AOut₂ × WState) →
      UctcOracleProg R (HIn ⊕ AIn₁) (HOut ⊕ AOut₁) ((HOut ⊕ AOut₂) × WState)
  | .pure (b₂, w') => .pure (Sum.inr b₂, w')
  | .coin k => .coin (fun r => uctcLiftAdvProg w (k r))
  | .call a₁ k =>
      .call (Sum.inr a₁) (fun y => match y with
        | Sum.inr b₁ => uctcLiftAdvProg w (k b₁)
        | Sum.inl h => .pure (Sum.inl h, w))

/-- Lift an adversarial-port simulator `Sim` to a two-port wrapper forwarding honest port `HIn`
untouched to the ideal functionality. -/
noncomputable def uctcLiftAdv {HIn HOut AIn₂ AOut₂ AIn₁ AOut₁ : ℕ → Type}
    [∀ lam, Fintype (HOut lam)] [∀ lam, Nonempty (HOut lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Fintype (AOut₁ lam)]
    (Sim : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁) :
    UctcWrapper (fun lam => HIn lam ⊕ AIn₂ lam) (fun lam => HOut lam ⊕ AOut₂ lam)
      (fun lam => HIn lam ⊕ AIn₁ lam) (fun lam => HOut lam ⊕ AOut₁ lam) where
  State := Sim.State
  init := Sim.init
  Rand := Sim.Rand
  fintypeRand := Sim.fintypeRand
  coinDist := Sim.coinDist
  step lam w x := match x with
    | Sum.inl h =>
        .call (Sum.inl h) (fun y => match y with
          | Sum.inl h' => .pure (Sum.inl h', w)
          | Sum.inr _ => .pure (Sum.inl (Classical.arbitrary (HOut lam)), w))
    | Sum.inr a => uctcLiftAdvProg w (Sim.step lam w a)

theorem uctc_honest_adv_inline_honestProg {HIn₂ HOut₂ HIn₁ HOut₁ AIn₂ AOut₂ AIn₁ AOut₁ : ℕ → Type}
    [∀ lam, Fintype (HOut₂ lam)] [∀ lam, Nonempty (HOut₂ lam)]
    [∀ lam, Fintype (HOut₁ lam)] [∀ lam, Nonempty (HOut₁ lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Nonempty (AOut₂ lam)]
    [∀ lam, Fintype (AOut₁ lam)] [∀ lam, Nonempty (AOut₁ lam)]
    (ρ : UctcWrapper HIn₂ HOut₂ HIn₁ HOut₁)
    (Sim : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁)
    (ℱ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₁ lam) (fun lam => HOut₁ lam ⊕ AOut₁ lam))
    (hPort : UctcPortRespecting ℱ) (lam : ℕ)
    (wP₀ : ρ.State lam) (wS : Sim.State lam) :
    ∀ (p : UctcOracleProg (ρ.Rand lam) (HIn₁ lam) (HOut₁ lam) (HOut₂ lam × ρ.State lam))
      (s : ℱ.State lam)
      (k : HOut₂ lam ⊕ AOut₂ lam → UctcEnvTree (HIn₂ lam ⊕ AIn₂ lam) (HOut₂ lam ⊕ AOut₂ lam)),
      (∀ (y₂ : HOut₂ lam) (wP' : ρ.State lam) (s' : ℱ.State lam),
        uctcExecProbFrom ℱ lam s'
          (uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam wS
            (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP' (k (Sum.inl y₂)))) =
        uctcExecProbFrom ℱ lam s'
          (uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam wP'
            (uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS (k (Sum.inl y₂))))) →
      uctcExecProbFrom ℱ lam s
        (uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam wS
          (uctcInlineProg (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam
            (uctcLiftHonestProg wP₀ p)
            (fun y w' => uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam w' (k y)))) =
      uctcExecProbFrom ℱ lam s
        (uctcInlineProg (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam
          (uctcLiftHonestProg wP₀ p)
          (fun y w' => uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam w'
            (match y with
             | Sum.inl y₂ => uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS (k (Sum.inl y₂))
             | Sum.inr _ => .decide false)))
  | .pure (y₂, wP'), s, _, hIH => hIH y₂ wP' s
  | .coin f, s, k, hIH => by
      letI : Fintype (ρ.Rand lam) := ρ.fintypeRand lam
      let e := Fintype.equivFin (ρ.Rand lam)
      show ∑ i : Fin (Fintype.card (ρ.Rand lam)),
          (pushforward e (ρ.coinDist lam)).w i * _ =
        ∑ i : Fin (Fintype.card (ρ.Rand lam)),
          (pushforward e (ρ.coinDist lam)).w i * _
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact uctc_honest_adv_inline_honestProg ρ Sim ℱ hPort lam wP₀ wS (f (e.symm i)) s k hIH
  | .call h₁ f, s, k, hIH => by
      rw [uctcLiftHonestProg.eq_def, uctcLiftHonestProg.eq_def]
      dsimp only
      show ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s (Sum.inl h₁)).w y * _ =
        ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s (Sum.inl h₁)).w y * _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun y₁ _ => ?_
        congr 1
        exact uctc_honest_adv_inline_honestProg ρ Sim ℱ hPort lam wP₀ wS (f y₁)
          (ℱ.nextState lam s (Sum.inl h₁) (Sum.inl y₁)) k hIH
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [(hPort lam s).1 h₁ a₁, zero_mul, zero_mul]

theorem uctc_honest_adv_inline_advProg {HIn₂ HOut₂ HIn₁ HOut₁ AIn₂ AOut₂ AIn₁ AOut₁ : ℕ → Type}
    [∀ lam, Fintype (HOut₂ lam)] [∀ lam, Nonempty (HOut₂ lam)]
    [∀ lam, Fintype (HOut₁ lam)] [∀ lam, Nonempty (HOut₁ lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Nonempty (AOut₂ lam)]
    [∀ lam, Fintype (AOut₁ lam)] [∀ lam, Nonempty (AOut₁ lam)]
    (ρ : UctcWrapper HIn₂ HOut₂ HIn₁ HOut₁)
    (Sim : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁)
    (ℱ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₁ lam) (fun lam => HOut₁ lam ⊕ AOut₁ lam))
    (hPort : UctcPortRespecting ℱ) (lam : ℕ)
    (wP : ρ.State lam) (wS₀ : Sim.State lam) :
    ∀ (p : UctcOracleProg (Sim.Rand lam) (AIn₁ lam) (AOut₁ lam) (AOut₂ lam × Sim.State lam))
      (s : ℱ.State lam)
      (k : HOut₂ lam ⊕ AOut₂ lam → UctcEnvTree (HIn₂ lam ⊕ AIn₂ lam) (HOut₂ lam ⊕ AOut₂ lam)),
      (∀ (b₂ : AOut₂ lam) (wS' : Sim.State lam) (s' : ℱ.State lam),
        uctcExecProbFrom ℱ lam s'
          (uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam wS'
            (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP (k (Sum.inr b₂)))) =
        uctcExecProbFrom ℱ lam s'
          (uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam wP
            (uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS' (k (Sum.inr b₂))))) →
      uctcExecProbFrom ℱ lam s
        (uctcInlineProg (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam
          (uctcLiftAdvProg wS₀ p)
          (fun y w' => uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam w'
            (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP
              (match y with
               | Sum.inr b₂ => k (Sum.inr b₂)
               | Sum.inl _ => .decide false)))) =
      uctcExecProbFrom ℱ lam s
        (uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam wP
          (uctcInlineProg (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam
            (uctcLiftAdvProg wS₀ p)
            (fun y w' => uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam w' (k y))))
  | .pure (b₂, wS'), s, _, hIH => hIH b₂ wS' s
  | .coin f, s, k, hIH => by
      letI : Fintype (Sim.Rand lam) := Sim.fintypeRand lam
      let e := Fintype.equivFin (Sim.Rand lam)
      show ∑ i : Fin (Fintype.card (Sim.Rand lam)),
          (pushforward e (Sim.coinDist lam)).w i * _ =
        ∑ i : Fin (Fintype.card (Sim.Rand lam)),
          (pushforward e (Sim.coinDist lam)).w i * _
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact uctc_honest_adv_inline_advProg ρ Sim ℱ hPort lam wP wS₀ (f (e.symm i)) s k hIH
  | .call a₁ f, s, k, hIH => by
      rw [uctcLiftAdvProg.eq_def, uctcLiftAdvProg.eq_def]
      dsimp only
      show ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s (Sum.inr a₁)).w y * _ =
        ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s (Sum.inr a₁)).w y * _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [(hPort lam s).2 a₁ h₁, zero_mul, zero_mul]
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        congr 1
        exact uctc_honest_adv_inline_advProg ρ Sim ℱ hPort lam wP wS₀ (f b₁)
          (ℱ.nextState lam s (Sum.inr a₁) (Sum.inr b₁)) k hIH

theorem uctc_honest_adv_inline_commute {HIn₂ HOut₂ HIn₁ HOut₁ AIn₂ AOut₂ AIn₁ AOut₁ : ℕ → Type}
    [∀ lam, Fintype (HOut₂ lam)] [∀ lam, Nonempty (HOut₂ lam)]
    [∀ lam, Fintype (HOut₁ lam)] [∀ lam, Nonempty (HOut₁ lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Nonempty (AOut₂ lam)]
    [∀ lam, Fintype (AOut₁ lam)] [∀ lam, Nonempty (AOut₁ lam)]
    (ρ : UctcWrapper HIn₂ HOut₂ HIn₁ HOut₁)
    (Sim : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁)
    (ℱ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₁ lam) (fun lam => HOut₁ lam ⊕ AOut₁ lam))
    (hPort : UctcPortRespecting ℱ) (lam : ℕ) :
    ∀ (E : UctcEnvTree (HIn₂ lam ⊕ AIn₂ lam) (HOut₂ lam ⊕ AOut₂ lam))
      (wP : ρ.State lam) (wS : Sim.State lam) (s : ℱ.State lam),
      uctcExecProbFrom ℱ lam s
        (uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam wS
          (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP E)) =
      uctcExecProbFrom ℱ lam s
        (uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam wP
          (uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS E))
  | .decide _, _, _, _ => rfl
  | .rand _ μ k, wP, wS, s => by
      show ∑ i, μ.w i * _ = ∑ i, μ.w i * _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_honest_adv_inline_commute ρ Sim ℱ hPort lam (k i) wP wS s]
  | .query (Sum.inl h₂) k, wP, wS, s => by
      have hMain := uctc_honest_adv_inline_honestProg ρ Sim ℱ hPort lam wP wS
        (ρ.step lam wP h₂) s k
        (fun y₂ wP' s' => uctc_honest_adv_inline_commute ρ Sim ℱ hPort lam (k (Sum.inl y₂)) wP' wS s')
      have hRhs : uctcExecProbFrom ℱ lam s
          (uctcInlineProg (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam
            (uctcLiftHonestProg wP (ρ.step lam wP h₂))
            (fun y w' => uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam w'
              (match y with
               | Sum.inl y₂ => uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS (k (Sum.inl y₂))
               | Sum.inr _ => .decide false))) =
          uctcExecProbFrom ℱ lam s
            (uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam wP
              (uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS (.query (Sum.inl h₂) k))) := by
        have hGen : ∀ (p : UctcOracleProg (ρ.Rand lam) (HIn₁ lam) (HOut₁ lam) (HOut₂ lam × ρ.State lam))
            (s' : ℱ.State lam),
            uctcExecProbFrom ℱ lam s'
              (uctcInlineProg (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam
                (uctcLiftHonestProg wP p)
                (fun y w' => uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam w'
                  (match y with
                   | Sum.inl y₂ => uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS (k (Sum.inl y₂))
                   | Sum.inr _ => .decide false))) =
            uctcExecProbFrom ℱ lam s'
              (uctcInlineProg (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam
                (uctcLiftHonestProg wP p)
                (fun y w' => uctcInlineEnv (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam w'
                  (match y with
                   | Sum.inl y₂ => uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS (k (Sum.inl y₂))
                   | Sum.inr _ => uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim) lam wS
                       (k (Sum.inl (Classical.arbitrary (HOut₂ lam))))))) := by
          intro p
          induction p with
          | pure _ => intro _; rfl
          | coin _ ih =>
            intro s'
            letI : Fintype (ρ.Rand lam) := ρ.fintypeRand lam
            let e := Fintype.equivFin (ρ.Rand lam)
            show ∑ i : Fin (Fintype.card (ρ.Rand lam)), (pushforward e (ρ.coinDist lam)).w i * _ =
              ∑ i : Fin (Fintype.card (ρ.Rand lam)), (pushforward e (ρ.coinDist lam)).w i * _
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            exact ih (e.symm i) s'
          | call h₁ _ ih =>
            intro s'
            rw [uctcLiftHonestProg.eq_def]
            dsimp only
            show ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s' (Sum.inl h₁)).w y * _ =
              ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s' (Sum.inl h₁)).w y * _
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun y₁ _ => ?_
              congr 1
              exact ih y₁ (ℱ.nextState lam s' (Sum.inl h₁) (Sum.inl y₁))
            · refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [(hPort lam s').1 h₁ a₁, zero_mul, zero_mul]
        refine (hGen (ρ.step lam wP h₂) s).trans ?_
        refine congrArg (fun fn => uctcExecProbFrom ℱ lam s
          (uctcInlineProg (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) lam
            (uctcLiftHonestProg wP (ρ.step lam wP h₂)) fn)) ?_
        funext y₂ w'
        cases y₂ <;> rfl
      exact hMain.trans hRhs
  | .query (Sum.inr a₂) k, wP, wS, s => by
      have hMain := uctc_honest_adv_inline_advProg ρ Sim ℱ hPort lam wP wS
        (Sim.step lam wS a₂) s k
        (fun b₂ wS' s' => uctc_honest_adv_inline_commute ρ Sim ℱ hPort lam (k (Sum.inr b₂)) wP wS' s')
      have hLhs : uctcExecProbFrom ℱ lam s
          (uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam wS
            (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP (.query (Sum.inr a₂) k))) =
          uctcExecProbFrom ℱ lam s
            (uctcInlineProg (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam
              (uctcLiftAdvProg wS (Sim.step lam wS a₂))
              (fun y w' => uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam w'
                (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP
                  (match y with
                   | Sum.inr b₂ => k (Sum.inr b₂)
                   | Sum.inl _ => .decide false)))) := by
        have hGen : ∀ (p : UctcOracleProg (Sim.Rand lam) (AIn₁ lam) (AOut₁ lam) (AOut₂ lam × Sim.State lam))
            (s' : ℱ.State lam),
            uctcExecProbFrom ℱ lam s'
              (uctcInlineProg (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam
                (uctcLiftAdvProg wS p)
                (fun y w' => uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam w'
                  (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP
                    (match y with
                     | Sum.inr b₂ => k (Sum.inr b₂)
                     | Sum.inl _ => k (Sum.inr (Classical.arbitrary (AOut₂ lam))))))) =
            uctcExecProbFrom ℱ lam s'
              (uctcInlineProg (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam
                (uctcLiftAdvProg wS p)
                (fun y w' => uctcInlineEnv (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam w'
                  (uctcInlineEnv (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) lam wP
                    (match y with
                     | Sum.inr b₂ => k (Sum.inr b₂)
                     | Sum.inl _ => .decide false)))) := by
          intro p
          induction p with
          | pure _ => intro _; rfl
          | coin _ ih =>
            intro s'
            letI : Fintype (Sim.Rand lam) := Sim.fintypeRand lam
            let e := Fintype.equivFin (Sim.Rand lam)
            show ∑ i : Fin (Fintype.card (Sim.Rand lam)), (pushforward e (Sim.coinDist lam)).w i * _ =
              ∑ i : Fin (Fintype.card (Sim.Rand lam)), (pushforward e (Sim.coinDist lam)).w i * _
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            exact ih (e.symm i) s'
          | call a₁ _ ih =>
            intro s'
            rw [uctcLiftAdvProg.eq_def]
            dsimp only
            show ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s' (Sum.inr a₁)).w y * _ =
              ∑ y : HOut₁ lam ⊕ AOut₁ lam, (ℱ.outDist lam s' (Sum.inr a₁)).w y * _
            rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [(hPort lam s').2 a₁ h₁, zero_mul, zero_mul]
            · refine Finset.sum_congr rfl fun b₁ _ => ?_
              congr 1
              exact ih b₁ (ℱ.nextState lam s' (Sum.inr a₁) (Sum.inr b₁))
        refine Eq.trans ?_ (hGen (Sim.step lam wS a₂) s)
        refine congrArg (fun fn => uctcExecProbFrom ℱ lam s
          (uctcInlineProg (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) lam
            (uctcLiftAdvProg wS (Sim.step lam wS a₂)) fn)) ?_
        funext y₂ w'
        cases y₂ <;> rfl
      exact hLhs.trans hMain

/-- **Exact Honest/Adversarial Port Commutation (`uctc_honest_adv_commute`):**
For any port-respecting ideal functionality `ℱ`, placing honest protocol `ρ` atop `Sim^{ℱ}` is
observationally identical to placing `Sim` atop `ρ^{ℱ}`. -/
theorem uctc_honest_adv_commute {HIn₂ HOut₂ HIn₁ HOut₁ AIn₂ AOut₂ AIn₁ AOut₁ : ℕ → Type}
    [∀ lam, Fintype (HOut₂ lam)] [∀ lam, Nonempty (HOut₂ lam)]
    [∀ lam, Fintype (HOut₁ lam)] [∀ lam, Nonempty (HOut₁ lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Nonempty (AOut₂ lam)]
    [∀ lam, Fintype (AOut₁ lam)] [∀ lam, Nonempty (AOut₁ lam)]
    (ρ : UctcWrapper HIn₂ HOut₂ HIn₁ HOut₁)
    (Sim : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁)
    (ℱ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₁ lam) (fun lam => HOut₁ lam ⊕ AOut₁ lam))
    (hPort : UctcPortRespecting ℱ) (lam : ℕ)
    (E : UctcEnvTree (HIn₂ lam ⊕ AIn₂ lam) (HOut₂ lam ⊕ AOut₂ lam)) :
    uctcExecProb
      (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ)
        (uctcComposeSystem (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim) ℱ)) lam E =
    uctcExecProb
      (uctcComposeSystem (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim)
        (uctcComposeSystem (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) ℱ)) lam E := by
  rw [uctc_execProb_compose_eq_inline, uctc_execProb_compose_eq_inline,
    uctc_execProb_compose_eq_inline, uctc_execProb_compose_eq_inline]
  exact uctc_honest_adv_inline_commute ρ Sim ℱ hPort lam E (ρ.init lam) (Sim.init lam) (ℱ.init lam)

/-- **Flagship Theorem 5a — Single-Session Modular Universal Composition (`uctc_universal_composition`):**
If `Proto₁` UC-realizes port-respecting `ℱ₁` via adversarial simulator `Sim₁` (`ε₁`) under `𝒟₁`,
`ρ^{ℱ₁}` UC-realizes `ℱ₂` via `Sim₂` (`ε₂`) under `𝒟₂'`, `𝒟₂` closes into `𝒟₁` under `ρ` and into
`𝒟₂'` under `Sim₁`, then `ρ^{Proto₁}` UC-realizes `ℱ₂` via `(uctcLiftAdv Sim₁) ∘ Sim₂` under `𝒟₂` with
total advantage `≤ ε₂ lam + ε₁ lam` (`PolyTimeOversight.negl_add`). -/
theorem uctc_universal_composition
    {HIn₂ HOut₂ HIn₁ HOut₁ AIn₂ AOut₂ AIn₁ AOut₁ InF₂ OutF₂ : ℕ → Type}
    [∀ lam, Fintype (HOut₂ lam)] [∀ lam, Nonempty (HOut₂ lam)]
    [∀ lam, Fintype (HOut₁ lam)] [∀ lam, Nonempty (HOut₁ lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Nonempty (AOut₂ lam)]
    [∀ lam, Fintype (AOut₁ lam)] [∀ lam, Nonempty (AOut₁ lam)]
    [∀ lam, Fintype (OutF₂ lam)]
    {𝒟₁ : ∀ lam, Set (UctcEnvTree (HIn₁ lam ⊕ AIn₂ lam) (HOut₁ lam ⊕ AOut₂ lam))}
    {𝒟₂ : ∀ lam, Set (UctcEnvTree (HIn₂ lam ⊕ AIn₂ lam) (HOut₂ lam ⊕ AOut₂ lam))}
    {𝒟₂' : ∀ lam, Set (UctcEnvTree (HIn₂ lam ⊕ AIn₁ lam) (HOut₂ lam ⊕ AOut₁ lam))}
    {Proto₁ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₂ lam) (fun lam => HOut₁ lam ⊕ AOut₂ lam)}
    {ℱ₁ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₁ lam) (fun lam => HOut₁ lam ⊕ AOut₁ lam)}
    {ℱ₂ : UctcReactiveSystem InF₂ OutF₂}
    {ρ : UctcWrapper HIn₂ HOut₂ HIn₁ HOut₁}
    {Sim₁ : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁}
    {Sim₂ : UctcWrapper (fun lam => HIn₂ lam ⊕ AIn₁ lam) (fun lam => HOut₂ lam ⊕ AOut₁ lam) InF₂ OutF₂}
    (hPort : UctcPortRespecting ℱ₁)
    {ε₁ ε₂ : ℕ → ℝ} (hε₁ : Negligible ε₁) (hε₂ : Negligible ε₂)
    (hReal₁ : ∀ lam, ∀ E ∈ 𝒟₁ lam,
      uctcAdv Proto₁ (uctcComposeSystem (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim₁) ℱ₁) lam E ≤ ε₁ lam)
    (hReal₂ : ∀ lam, ∀ E ∈ 𝒟₂' lam,
      uctcAdv (uctcComposeSystem (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) ℱ₁)
        (uctcComposeSystem Sim₂ ℱ₂) lam E ≤ ε₂ lam)
    (hClosedρ : UctcEnvClosedUnder (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) 𝒟₂ 𝒟₁)
    (hClosedSim₁ : UctcEnvClosedUnder (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁) 𝒟₂ 𝒟₂') :
    let SimComp := uctcComposeWrapper (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁) Sim₂
    UctcUCRealizes 𝒟₂
      (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) Proto₁) ℱ₂ SimComp ∧
    ∀ lam, ∀ E ∈ 𝒟₂ lam,
      uctcAdv (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) Proto₁)
        (uctcComposeSystem SimComp ℱ₂) lam E ≤ ε₂ lam + ε₁ lam := by
  intro SimComp
  have hBound : ∀ lam, ∀ E ∈ 𝒟₂ lam,
      uctcAdv (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) Proto₁)
        (uctcComposeSystem SimComp ℱ₂) lam E ≤ ε₂ lam + ε₁ lam := by
    intro lam E hE
    have h1 : uctcAdv
        (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) Proto₁)
        (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ)
          (uctcComposeSystem (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim₁) ℱ₁)) lam E ≤ ε₁ lam := by
      unfold uctcAdv
      rw [uctc_execProb_compose_eq_inline, uctc_execProb_compose_eq_inline]
      exact hReal₁ lam _ (hClosedρ lam E hE)
    have h2 : uctcAdv
        (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ)
          (uctcComposeSystem (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim₁) ℱ₁))
        (uctcComposeSystem SimComp ℱ₂) lam E ≤ ε₂ lam := by
      unfold uctcAdv
      have hL :
          uctcExecProb
            (uctcComposeSystem (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁)
              (uctcComposeSystem (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) ℱ₁)) lam E =
          uctcExecProb (uctcComposeSystem (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) ℱ₁) lam
            (uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁) lam
              ((uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁).init lam) E) :=
        uctc_execProb_compose_eq_inline (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁)
          (uctcComposeSystem (uctcLiftHonest (AIn := AIn₁) (AOut := AOut₁) ρ) ℱ₁) lam E
      have hR :
          uctcExecProb
            (uctcComposeSystem (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁)
              (uctcComposeSystem Sim₂ ℱ₂)) lam E =
          uctcExecProb (uctcComposeSystem Sim₂ ℱ₂) lam
            (uctcInlineEnv (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁) lam
              ((uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁).init lam) E) :=
        uctc_execProb_compose_eq_inline (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) Sim₁)
          (uctcComposeSystem Sim₂ ℱ₂) lam E
      rw [uctc_honest_adv_commute ρ Sim₁ ℱ₁ hPort lam E,
        uctc_execProb_composeWrapper, hL, hR]
      exact hReal₂ lam _ (hClosedSim₁ lam E hE)
    have hTri := uctc_adv_triangle
      (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ) Proto₁)
      (uctcComposeSystem (uctcLiftHonest (AIn := AIn₂) (AOut := AOut₂) ρ)
        (uctcComposeSystem (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim₁) ℱ₁))
      (uctcComposeSystem SimComp ℱ₂) lam E
    linarith
  exact ⟨⟨fun lam => ε₂ lam + ε₁ lam, negl_add hε₂ hε₁, hBound⟩, hBound⟩

/-! ### Multi-Session `q(lam)`-Instance Interactive Hybrid Chain -/

/-- `q(lam)` independent concurrent instances of a reactive system `S` addressed by `Fin (q lam)`. -/
def uctcMultiSession {In Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (q : ℕ → ℕ) (S : UctcReactiveSystem In Out) :
    UctcReactiveSystem (fun lam => Fin (q lam) × In lam) Out where
  State lam := Fin (q lam) → S.State lam
  init lam _ := S.init lam
  outDist lam st x := S.outDist lam (st x.1) x.2
  nextState lam st x y := Function.update st x.1 (S.nextState lam (st x.1) x.2 y)

/-- Lift a single-session wrapper `W` to run independently on slot `j : Fin (q lam)`. -/
def uctcLiftSlotProg {R In₁ Out₁ Out₂ WState : Type} {m : ℕ}
    (j : Fin m) (st : Fin m → WState) :
    UctcOracleProg R In₁ Out₁ (Out₂ × WState) →
      UctcOracleProg R (Fin m × In₁) Out₁ (Out₂ × (Fin m → WState))
  | .pure (y₂, w') => .pure (y₂, Function.update st j w')
  | .coin k => .coin (fun r => uctcLiftSlotProg j st (k r))
  | .call x₁ k => .call (j, x₁) (fun y₁ => uctcLiftSlotProg j st (k y₁))

/-- `q(lam)`-session multi-instance wrapper running `W` independently on each session slot. -/
def uctcMultiWrapper {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ) (W : UctcWrapper In₂ Out₂ In₁ Out₁) :
    UctcWrapper (fun lam => Fin (q lam) × In₂ lam) Out₂ (fun lam => Fin (q lam) × In₁ lam) Out₁ where
  State lam := Fin (q lam) → W.State lam
  init lam _ := W.init lam
  Rand := W.Rand
  fintypeRand := W.fintypeRand
  coinDist := W.coinDist
  step lam st x := uctcLiftSlotProg x.1 st (W.step lam (st x.1) x.2)

/-- Explicit `k`-th interactive hybrid acceptance probability (`0 ≤ k ≤ q lam`):
sessions `j < k` run `Sim₁^{ℱ₁}`, while sessions `k ≤ j` run `Proto₁`. -/
noncomputable def uctcMultiHybridProb {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ)
    (Proto₁ : UctcReactiveSystem In₂ Out₂) (ℱ₁ : UctcReactiveSystem In₁ Out₁)
    (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (k lam : ℕ) :
    (Fin (q lam) → Proto₁.State lam) → (Fin (q lam) → ℱ₁.State lam) → (Fin (q lam) → Sim₁.State lam) →
      UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam) → ℝ
  | _, _, _, .decide b => if b then 1 else 0
  | stP, stF, stSim, .rand m μ f =>
      ∑ i : Fin m, μ.w i * uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ k lam stP stF stSim (f i)
  | stP, stF, stSim, .query (j, x) cont =>
      if j.val < k then
        letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
        uctcListExpect
          (uctcRunProg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam)
            (stF j) (Sim₁.step lam (stSim j) x))
          (fun t =>
            uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ k lam stP
              (Function.update stF j t.2) (Function.update stSim j t.1.2) (cont t.1.1))
      else
        ∑ y : Out₂ lam, (Proto₁.outDist lam (stP j) x).w y *
          uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ k lam
            (Function.update stP j (Proto₁.nextState lam (stP j) x y)) stF stSim (cont y)

theorem uctc_multiHybridProb_zero {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ)
    (Proto₁ : UctcReactiveSystem In₂ Out₂) (ℱ₁ : UctcReactiveSystem In₁ Out₁)
    (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (lam : ℕ) :
    ∀ (E : UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam))
      (stP : Fin (q lam) → Proto₁.State lam)
      (stF : Fin (q lam) → ℱ₁.State lam) (stSim : Fin (q lam) → Sim₁.State lam),
      uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ 0 lam stP stF stSim E =
        uctcExecProbFrom (uctcMultiSession q Proto₁) lam stP E
  | .decide _, _, _, _ => rfl
  | .rand _ μ f, stP, stF, stSim => by
      unfold uctcMultiHybridProb uctcExecProbFrom
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_multiHybridProb_zero q Proto₁ ℱ₁ Sim₁ lam (f i) stP stF stSim]
  | .query (j, _) cont, _, _, _ => by
      unfold uctcMultiHybridProb uctcExecProbFrom
      rw [if_neg (Nat.not_lt_zero j.val)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [uctc_multiHybridProb_zero q Proto₁ ℱ₁ Sim₁ lam (cont y)]
      rfl

theorem uctc_multiSlotProg_exec {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ) (ℱ₁ : UctcReactiveSystem In₁ Out₁) (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁)
    (lam : ℕ) (j : Fin (q lam)) (stSim : Fin (q lam) → Sim₁.State lam) :
    ∀ (p : UctcOracleProg (Sim₁.Rand lam) (In₁ lam) (Out₁ lam) (Out₂ lam × Sim₁.State lam))
      (stF : Fin (q lam) → ℱ₁.State lam)
      (cont : Out₂ lam → (Fin (q lam) → Sim₁.State lam) → UctcEnvTree (Fin (q lam) × In₁ lam) (Out₁ lam)),
      letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
      uctcExecProbFrom (uctcMultiSession q ℱ₁) lam stF
        (uctcInlineProg (uctcMultiWrapper q Sim₁) lam (uctcLiftSlotProg j stSim p) cont) =
      uctcListExpect
        (uctcRunProg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) (stF j) p)
        (fun t => uctcExecProbFrom (uctcMultiSession q ℱ₁) lam
          (Function.update stF j t.2) (cont t.1.1 (Function.update stSim j t.1.2)))
  | .pure (_, _), _, _ => by
      letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
      rw [uctc_listExpect_runProg_pure]
      simp [uctcLiftSlotProg, uctcInlineProg]
  | .coin f, stF, cont => by
      letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
      let e := Fintype.equivFin (Sim₁.Rand lam)
      show ∑ i : Fin (Fintype.card (Sim₁.Rand lam)),
          (pushforward e (Sim₁.coinDist lam)).w i *
            uctcExecProbFrom (uctcMultiSession q ℱ₁) lam stF
              (uctcInlineProg (uctcMultiWrapper q Sim₁) lam (uctcLiftSlotProg j stSim (f (e.symm i))) cont) = _
      rw [sum_pushforward_mul e, uctc_listExpect_runProg_coin]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [e.symm_apply_apply r, uctc_multiSlotProg_exec q ℱ₁ Sim₁ lam j stSim (f r) stF cont]
  | .call x₁ f, stF, cont => by
      letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
      show ∑ y₁ : Out₁ lam, (ℱ₁.outDist lam (stF j) x₁).w y₁ *
          uctcExecProbFrom (uctcMultiSession q ℱ₁) lam
            (Function.update stF j (ℱ₁.nextState lam (stF j) x₁ y₁))
            (uctcInlineProg (uctcMultiWrapper q Sim₁) lam (uctcLiftSlotProg j stSim (f y₁)) cont) = _
      rw [uctc_listExpect_runProg_call]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      have hUpd := uctc_multiSlotProg_exec q ℱ₁ Sim₁ lam j stSim (f y₁)
        (Function.update stF j (ℱ₁.nextState lam (stF j) x₁ y₁)) cont
      rw [Function.update_self] at hUpd
      rw [hUpd]
      congr 1
      refine uctc_listExpect_congr fun t _ => ?_
      rw [Function.update_idem]

theorem uctc_multiHybridProb_full {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ)
    (Proto₁ : UctcReactiveSystem In₂ Out₂) (ℱ₁ : UctcReactiveSystem In₁ Out₁)
    (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (lam : ℕ) :
    ∀ (E : UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam))
      (stP : Fin (q lam) → Proto₁.State lam)
      (stF : Fin (q lam) → ℱ₁.State lam) (stSim : Fin (q lam) → Sim₁.State lam),
      uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ (q lam) lam stP stF stSim E =
        uctcExecProbFrom (uctcMultiSession q ℱ₁) lam stF
          (uctcInlineEnv (uctcMultiWrapper q Sim₁) lam stSim E)
  | .decide _, _, _, _ => rfl
  | .rand _ μ f, stP, stF, stSim => by
      unfold uctcMultiHybridProb uctcInlineEnv uctcExecProbFrom
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_multiHybridProb_full q Proto₁ ℱ₁ Sim₁ lam (f i) stP stF stSim]
  | .query (j, x) cont, stP, stF, stSim => by
      letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
      change (if j.val < q lam then
          uctcListExpect
            (uctcRunProg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) (stF j) (Sim₁.step lam (stSim j) x))
            (fun t => uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ (q lam) lam stP
              (Function.update stF j t.2) (Function.update stSim j t.1.2) (cont t.1.1))
        else _) =
        uctcExecProbFrom (uctcMultiSession q ℱ₁) lam stF
          (uctcInlineProg (uctcMultiWrapper q Sim₁) lam
            (uctcLiftSlotProg j stSim (Sim₁.step lam (stSim j) x))
            (fun y₂ stSim' => uctcInlineEnv (uctcMultiWrapper q Sim₁) lam stSim' (cont y₂)))
      rw [if_pos j.isLt]
      refine Eq.trans ?_ (uctc_multiSlotProg_exec q ℱ₁ Sim₁ lam j stSim (Sim₁.step lam (stSim j) x) stF
        (fun y₂ stSim' => uctcInlineEnv (uctcMultiWrapper q Sim₁) lam stSim' (cont y₂))).symm
      exact uctc_listExpect_congr fun t _ =>
        uctc_multiHybridProb_full q Proto₁ ℱ₁ Sim₁ lam (cont t.2.1.1) stP
          (Function.update stF j t.2.2) (Function.update stSim j t.2.1.2)

/-- Single-slot interactive reduction environment isolating session `k < q lam` while simulating
sessions `j < k` internally via `Sim₁^{ℱ₁}` and sessions `k < j` internally via `Proto₁`. -/
noncomputable def uctcSingleSlotInlineEnv {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ)
    (Proto₁ : UctcReactiveSystem In₂ Out₂) (ℱ₁ : UctcReactiveSystem In₁ Out₁)
    (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁) (k lam : ℕ) :
    (Fin (q lam) → Proto₁.State lam) → (Fin (q lam) → ℱ₁.State lam) → (Fin (q lam) → Sim₁.State lam) →
      UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam) → UctcEnvTree (In₂ lam) (Out₂ lam)
  | _, _, _, .decide b => .decide b
  | stP, stF, stSim, .rand m μ f =>
      .rand m μ (fun i => uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP stF stSim (f i))
  | stP, stF, stSim, .query (j, x) cont =>
      if j.val < k then
        letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
        let l := uctcRunProg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam)
          (stF j) (Sim₁.step lam (stSim j) x)
        let hnn := uctc_runProg_nonneg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam)
          (Sim₁.step lam (stSim j) x) (stF j)
        let hsum := uctc_runProg_sum_one (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam)
          (Sim₁.step lam (stSim j) x) (stF j)
        .rand l.length (uctcListToFinDist l hnn hsum) (fun i =>
          let t := (l[i.1]).2
          uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP
            (Function.update stF j t.2) (Function.update stSim j t.1.2) (cont t.1.1))
      else if j.val = k then
        .query x (fun y => uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP stF stSim (cont y))
      else
        let e := Fintype.equivFin (Out₂ lam)
        .rand (Fintype.card (Out₂ lam)) (pushforward e (Proto₁.outDist lam (stP j) x)) (fun i =>
          let y := e.symm i
          uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam
            (Function.update stP j (Proto₁.nextState lam (stP j) x y)) stF stSim (cont y))

theorem uctc_multiHybridProb_eq_real_slot {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ)
    (Proto₁ : UctcReactiveSystem In₂ Out₂) (ℱ₁ : UctcReactiveSystem In₁ Out₁)
    (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁) {k lam : ℕ} (hk : k < q lam) :
    ∀ (E : UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam))
      (stP : Fin (q lam) → Proto₁.State lam)
      (stF : Fin (q lam) → ℱ₁.State lam) (stSim : Fin (q lam) → Sim₁.State lam),
      uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ k lam stP stF stSim E =
        uctcExecProbFrom Proto₁ lam (stP ⟨k, hk⟩)
          (uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP stF stSim E)
  | .decide _, _, _, _ => rfl
  | .rand _ μ f, stP, stF, stSim => by
      unfold uctcMultiHybridProb uctcSingleSlotInlineEnv uctcExecProbFrom
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_multiHybridProb_eq_real_slot q Proto₁ ℱ₁ Sim₁ hk (f i) stP stF stSim]
  | .query (j, x) cont, stP, stF, stSim => by
      letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
      unfold uctcMultiHybridProb uctcSingleSlotInlineEnv
      by_cases hlt : j.val < k
      · rw [if_pos hlt, if_pos hlt]
        dsimp only [uctcExecProbFrom]
        rw [uctc_sum_listToFinDist
          (f := fun (t : (Out₂ lam × Sim₁.State lam) × ℱ₁.State lam) =>
            uctcExecProbFrom Proto₁ lam (stP ⟨k, hk⟩)
              (uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP
                (Function.update stF j t.2) (Function.update stSim j t.1.2) (cont t.1.1)))]
        exact uctc_listExpect_congr fun t _ =>
          uctc_multiHybridProb_eq_real_slot q Proto₁ ℱ₁ Sim₁ hk (cont t.2.1.1) stP
            (Function.update stF j t.2.2) (Function.update stSim j t.2.1.2)
      · rw [if_neg hlt, if_neg hlt]
        by_cases heq : j.val = k
        · rw [if_pos heq]
          have hj : j = ⟨k, hk⟩ := Fin.ext heq
          subst hj
          unfold uctcExecProbFrom
          refine Finset.sum_congr rfl fun y _ => ?_
          have hStep := uctc_multiHybridProb_eq_real_slot q Proto₁ ℱ₁ Sim₁ hk (cont y)
            (Function.update stP ⟨k, hk⟩ (Proto₁.nextState lam (stP ⟨k, hk⟩) x y)) stF stSim
          rw [Function.update_self] at hStep
          rw [hStep]
          have hIndep : ∀ (E' : UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam))
              (s₁ s₂ : Proto₁.State lam) (stP' : Fin (q lam) → Proto₁.State lam)
              (stF' : Fin (q lam) → ℱ₁.State lam) (stSim' : Fin (q lam) → Sim₁.State lam),
              uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam (Function.update stP' ⟨k, hk⟩ s₁) stF' stSim' E' =
              uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam (Function.update stP' ⟨k, hk⟩ s₂) stF' stSim' E' := by
            intro E'
            induction E' with
            | decide _ => intro _ _ _ _ _; rfl
            | rand _ _ _ ih =>
              intro s₁ s₂ stP' stF' stSim'
              unfold uctcSingleSlotInlineEnv
              congr 1; exact funext fun i => ih i s₁ s₂ stP' stF' stSim'
            | query qx _ ih =>
              intro s₁ s₂ stP' stF' stSim'
              rcases qx with ⟨j', _⟩
              unfold uctcSingleSlotInlineEnv
              by_cases h1 : j'.val < k
              · rw [if_pos h1, if_pos h1]
                dsimp only
                congr 1; exact funext fun i => ih _ s₁ s₂ stP' _ _
              · rw [if_neg h1, if_neg h1]
                by_cases h2 : j'.val = k
                · rw [if_pos h2, if_pos h2]
                  congr 1; exact funext fun y' => ih y' s₁ s₂ stP' stF' stSim'
                · rw [if_neg h2, if_neg h2]
                  have hne : j' ≠ ⟨k, hk⟩ := fun hEq => h2 (congrArg Fin.val hEq)
                  dsimp only
                  simp only [Function.update_of_ne hne]
                  congr 1
                  refine funext fun i => ?_
                  rw [Function.update_comm hne.symm, Function.update_comm hne.symm]
                  exact ih _ s₁ s₂ _ stF' stSim'
          have hEqEnv := hIndep (cont y) (Proto₁.nextState lam (stP ⟨k, hk⟩) x y) (stP ⟨k, hk⟩) stP stF stSim
          rw [Function.update_eq_self] at hEqEnv
          rw [hEqEnv]
        · rw [if_neg heq]
          have hne : j ≠ ⟨k, hk⟩ := fun hEq => heq (congrArg Fin.val hEq)
          dsimp only [uctcExecProbFrom]
          rw [sum_pushforward_mul (Fintype.equivFin (Out₂ lam))]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [(Fintype.equivFin (Out₂ lam)).symm_apply_apply y]
          have hStep := uctc_multiHybridProb_eq_real_slot q Proto₁ ℱ₁ Sim₁ hk (cont y)
            (Function.update stP j (Proto₁.nextState lam (stP j) x y)) stF stSim
          rw [Function.update_of_ne hne.symm] at hStep
          exact congrArg (fun z => (Proto₁.outDist lam (stP j) x).w y * z) hStep

theorem uctc_multiHybridProb_eq_ideal_slot {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ)
    (Proto₁ : UctcReactiveSystem In₂ Out₂) (ℱ₁ : UctcReactiveSystem In₁ Out₁)
    (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁) {k lam : ℕ} (hk : k < q lam) :
    ∀ (E : UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam))
      (stP : Fin (q lam) → Proto₁.State lam)
      (stF : Fin (q lam) → ℱ₁.State lam) (stSim : Fin (q lam) → Sim₁.State lam),
      uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ (k + 1) lam stP stF stSim E =
        uctcExecProbFrom ℱ₁ lam (stF ⟨k, hk⟩)
          (uctcInlineEnv Sim₁ lam (stSim ⟨k, hk⟩)
            (uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP stF stSim E))
  | .decide _, _, _, _ => rfl
  | .rand _ μ f, stP, stF, stSim => by
      unfold uctcMultiHybridProb uctcSingleSlotInlineEnv uctcInlineEnv uctcExecProbFrom
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_multiHybridProb_eq_ideal_slot q Proto₁ ℱ₁ Sim₁ hk (f i) stP stF stSim]
  | .query (j, x) cont, stP, stF, stSim => by
      letI : Fintype (Sim₁.Rand lam) := Sim₁.fintypeRand lam
      unfold uctcMultiHybridProb uctcSingleSlotInlineEnv
      by_cases hlt : j.val < k
      · have hlt1 : j.val < k + 1 := Nat.lt_succ_of_lt hlt
        have hne : j ≠ ⟨k, hk⟩ := fun hEq => Nat.ne_of_lt hlt (congrArg Fin.val hEq)
        rw [if_pos hlt1, if_pos hlt]
        dsimp only [uctcInlineEnv, uctcExecProbFrom]
        rw [uctc_sum_listToFinDist
          (f := fun (t : (Out₂ lam × Sim₁.State lam) × ℱ₁.State lam) =>
            uctcExecProbFrom ℱ₁ lam (stF ⟨k, hk⟩)
              (uctcInlineEnv Sim₁ lam (stSim ⟨k, hk⟩)
                (uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP
                  (Function.update stF j t.2) (Function.update stSim j t.1.2) (cont t.1.1))))]
        refine uctc_listExpect_congr fun t _ => ?_
        have hStep := uctc_multiHybridProb_eq_ideal_slot q Proto₁ ℱ₁ Sim₁ hk (cont t.2.1.1) stP
          (Function.update stF j t.2.2) (Function.update stSim j t.2.1.2)
        rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm] at hStep
        exact hStep
      · by_cases heq : j.val = k
        · have hlt1 : j.val < k + 1 := by omega
          rw [if_pos hlt1, if_neg hlt, if_pos heq]
          have hj : j = ⟨k, hk⟩ := Fin.ext heq
          subst hj
          unfold uctcInlineEnv
          rw [uctc_execProbFrom_inlineProg]
          refine uctc_listExpect_congr fun t _ => ?_
          have hStep := uctc_multiHybridProb_eq_ideal_slot q Proto₁ ℱ₁ Sim₁ hk (cont t.2.1.1) stP
            (Function.update stF ⟨k, hk⟩ t.2.2) (Function.update stSim ⟨k, hk⟩ t.2.1.2)
          rw [Function.update_self, Function.update_self] at hStep
          rw [hStep]
          have hIndep : ∀ (E' : UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam))
              (sF₁ sF₂ : ℱ₁.State lam) (sS₁ sS₂ : Sim₁.State lam)
              (stP' : Fin (q lam) → Proto₁.State lam)
              (stF' : Fin (q lam) → ℱ₁.State lam) (stSim' : Fin (q lam) → Sim₁.State lam),
              uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP'
                (Function.update stF' ⟨k, hk⟩ sF₁) (Function.update stSim' ⟨k, hk⟩ sS₁) E' =
              uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP'
                (Function.update stF' ⟨k, hk⟩ sF₂) (Function.update stSim' ⟨k, hk⟩ sS₂) E' := by
            intro E'
            induction E' with
            | decide _ => intro _ _ _ _ _ _ _; rfl
            | rand _ _ _ ih =>
              intro sF₁ sF₂ sS₁ sS₂ stP' stF' stSim'
              unfold uctcSingleSlotInlineEnv
              congr 1; exact funext fun i => ih i sF₁ sF₂ sS₁ sS₂ stP' stF' stSim'
            | query qx cont' ih =>
              intro sF₁ sF₂ sS₁ sS₂ stP' stF' stSim'
              rcases qx with ⟨j', x'⟩
              unfold uctcSingleSlotInlineEnv
              by_cases h1 : j'.val < k
              · rw [if_pos h1, if_pos h1]
                have hne : j' ≠ ⟨k, hk⟩ := fun hEq => Nat.ne_of_lt h1 (congrArg Fin.val hEq)
                have hF1 : Function.update stF' ⟨k, hk⟩ sF₁ j' = stF' j' := Function.update_of_ne hne sF₁ stF'
                have hF2 : Function.update stF' ⟨k, hk⟩ sF₂ j' = stF' j' := Function.update_of_ne hne sF₂ stF'
                have hS1 : Function.update stSim' ⟨k, hk⟩ sS₁ j' = stSim' j' := Function.update_of_ne hne sS₁ stSim'
                have hS2 : Function.update stSim' ⟨k, hk⟩ sS₂ j' = stSim' j' := Function.update_of_ne hne sS₂ stSim'
                have hRand : ∀ (a₁ a₂ : ℱ₁.State lam) (b₁ b₂ : Sim₁.State lam)
                    (_ha : a₁ = a₂) (_hb : b₁ = b₂),
                    let l₁ := uctcRunProg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) a₁ (Sim₁.step lam b₁ x')
                    let l₂ := uctcRunProg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) a₂ (Sim₁.step lam b₂ x')
                    UctcEnvTree.rand l₁.length
                      (uctcListToFinDist l₁
                        (uctc_runProg_nonneg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) _ a₁)
                        (uctc_runProg_sum_one (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) _ a₁))
                      (fun i => uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP'
                        (Function.update (Function.update stF' ⟨k, hk⟩ sF₁) j' (l₁[i.1]).2.2)
                        (Function.update (Function.update stSim' ⟨k, hk⟩ sS₁) j' (l₁[i.1]).2.1.2)
                        (cont' (l₁[i.1]).2.1.1)) =
                    UctcEnvTree.rand l₂.length
                      (uctcListToFinDist l₂
                        (uctc_runProg_nonneg (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) _ a₂)
                        (uctc_runProg_sum_one (Sim₁.coinDist lam) (ℱ₁.outDist lam) (ℱ₁.nextState lam) _ a₂))
                      (fun i => uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam stP'
                        (Function.update (Function.update stF' ⟨k, hk⟩ sF₂) j' (l₂[i.1]).2.2)
                        (Function.update (Function.update stSim' ⟨k, hk⟩ sS₂) j' (l₂[i.1]).2.1.2)
                        (cont' (l₂[i.1]).2.1.1)) := by
                  rintro a _ b _ rfl rfl
                  congr 1
                  refine funext fun i => ?_
                  rw [Function.update_comm hne.symm, Function.update_comm hne.symm,
                    Function.update_comm hne.symm, Function.update_comm hne.symm]
                  exact ih _ sF₁ sF₂ sS₁ sS₂ stP' _ _
                exact hRand _ _ _ _ (hF1.trans hF2.symm) (hS1.trans hS2.symm)
              · rw [if_neg h1, if_neg h1]
                by_cases h2 : j'.val = k
                · rw [if_pos h2, if_pos h2]
                  congr 1; exact funext fun y' => ih y' sF₁ sF₂ sS₁ sS₂ stP' stF' stSim'
                · rw [if_neg h2, if_neg h2]
                  dsimp only
                  congr 1; exact funext fun i => ih _ sF₁ sF₂ sS₁ sS₂ _ stF' stSim'
          have hEqEnv := hIndep (cont t.2.1.1) t.2.2 (stF ⟨k, hk⟩) t.2.1.2 (stSim ⟨k, hk⟩) stP stF stSim
          rw [Function.update_eq_self, Function.update_eq_self] at hEqEnv
          rw [hEqEnv]
        · have hnot1 : ¬ j.val < k + 1 := by omega
          rw [if_neg hnot1, if_neg hlt, if_neg heq]
          dsimp only [uctcInlineEnv, uctcExecProbFrom]
          rw [sum_pushforward_mul (Fintype.equivFin (Out₂ lam))]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [(Fintype.equivFin (Out₂ lam)).symm_apply_apply y]
          exact congrArg (fun z => (Proto₁.outDist lam (stP j) x).w y * z)
            (uctc_multiHybridProb_eq_ideal_slot q Proto₁ ℱ₁ Sim₁ hk (cont y)
              (Function.update stP j (Proto₁.nextState lam (stP j) x y)) stF stSim)

/-- Multi-session slot-reduction closure: for every `k < q lam`, isolating session `k` in any
environment `E ∈ 𝒟_multi lam` produces a single-session environment in `𝒟₁ lam`. -/
def UctcMultiSlotClosedUnder {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ)
    (Proto₁ : UctcReactiveSystem In₂ Out₂) (ℱ₁ : UctcReactiveSystem In₁ Out₁)
    (Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁)
    (𝒟_multi : ∀ lam, Set (UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam)))
    (𝒟₁ : ∀ lam, Set (UctcEnvTree (In₂ lam) (Out₂ lam))) : Prop :=
  ∀ lam, ∀ k < q lam, ∀ E ∈ 𝒟_multi lam,
    uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam
      (fun _ => Proto₁.init lam) (fun _ => ℱ₁.init lam) (fun _ => Sim₁.init lam) E ∈ 𝒟₁ lam

/-- **Multi-Session `q(lam)`-Hybrid UC Composition (`uctc_multiSession_uc_realizes`):**
Via the explicit `q(lam)`-step interactive hybrid chain `uctcMultiHybridProb`, replacing all
`q(lam)` concurrent instances of `Proto₁` by `Sim₁^{ℱ₁}` incurs advantage at most `(q lam : ℝ) * ε₁ lam`,
which is `Negligible` whenever `PolyBounded (fun lam => (q lam : ℝ))`. -/
theorem uctc_multiSession_uc_realizes {In₂ Out₂ In₁ Out₁ : ℕ → Type}
    [∀ lam, Fintype (Out₂ lam)] [∀ lam, Fintype (Out₁ lam)]
    (q : ℕ → ℕ) (hq : PolyBounded (fun lam => (q lam : ℝ)))
    {𝒟₁ : ∀ lam, Set (UctcEnvTree (In₂ lam) (Out₂ lam))}
    {𝒟_multi : ∀ lam, Set (UctcEnvTree (Fin (q lam) × In₂ lam) (Out₂ lam))}
    {Proto₁ : UctcReactiveSystem In₂ Out₂} {ℱ₁ : UctcReactiveSystem In₁ Out₁}
    {Sim₁ : UctcWrapper In₂ Out₂ In₁ Out₁}
    {ε₁ : ℕ → ℝ} (hε₁ : Negligible ε₁)
    (hReal₁ : ∀ lam, ∀ E ∈ 𝒟₁ lam, uctcAdv Proto₁ (uctcComposeSystem Sim₁ ℱ₁) lam E ≤ ε₁ lam)
    (hSlot : UctcMultiSlotClosedUnder q Proto₁ ℱ₁ Sim₁ 𝒟_multi 𝒟₁) :
    UctcUCRealizes 𝒟_multi (uctcMultiSession q Proto₁) (uctcMultiSession q ℱ₁) (uctcMultiWrapper q Sim₁) ∧
    ∀ lam, ∀ E ∈ 𝒟_multi lam,
      uctcAdv (uctcMultiSession q Proto₁)
        (uctcComposeSystem (uctcMultiWrapper q Sim₁) (uctcMultiSession q ℱ₁)) lam E ≤
        (q lam : ℝ) * ε₁ lam := by
  have hBound : ∀ lam, ∀ E ∈ 𝒟_multi lam,
      uctcAdv (uctcMultiSession q Proto₁)
        (uctcComposeSystem (uctcMultiWrapper q Sim₁) (uctcMultiSession q ℱ₁)) lam E ≤
        (q lam : ℝ) * ε₁ lam := by
    intro lam E hE
    let H : ℕ → ℝ := fun k =>
      uctcMultiHybridProb q Proto₁ ℱ₁ Sim₁ k lam
        (fun _ => Proto₁.init lam) (fun _ => ℱ₁.init lam) (fun _ => Sim₁.init lam) E
    have hStep : ∀ k < q lam, |H k - H (k + 1)| ≤ ε₁ lam := by
      intro k hk
      let Ek := uctcSingleSlotInlineEnv q Proto₁ ℱ₁ Sim₁ k lam
        (fun _ => Proto₁.init lam) (fun _ => ℱ₁.init lam) (fun _ => Sim₁.init lam) E
      have hL : H k = uctcExecProb Proto₁ lam Ek :=
        uctc_multiHybridProb_eq_real_slot q Proto₁ ℱ₁ Sim₁ hk E _ _ _
      have hR : H (k + 1) = uctcExecProb (uctcComposeSystem Sim₁ ℱ₁) lam Ek := by
        rw [uctc_execProb_compose_eq_inline]
        exact uctc_multiHybridProb_eq_ideal_slot q Proto₁ ℱ₁ Sim₁ hk E _ _ _
      rw [hL, hR]
      exact hReal₁ lam Ek (hSlot lam k hk E hE)
    have hTele : ∀ m ≤ q lam, |H 0 - H m| ≤ (m : ℝ) * ε₁ lam := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hPrev := ih (Nat.le_of_succ_le hm)
        have hCur := hStep m (Nat.lt_of_succ_le hm)
        have hCast : ((m + 1 : ℕ) : ℝ) * ε₁ lam = (m : ℝ) * ε₁ lam + ε₁ lam := by
          push_cast; ring
        rw [hCast]
        exact le_trans (abs_sub_le (H 0) (H m) (H (m + 1))) (add_le_add hPrev hCur)
    have h0 : H 0 = uctcExecProb (uctcMultiSession q Proto₁) lam E :=
      uctc_multiHybridProb_zero q Proto₁ ℱ₁ Sim₁ lam E _ _ _
    have hQ : H (q lam) =
        uctcExecProb (uctcComposeSystem (uctcMultiWrapper q Sim₁) (uctcMultiSession q ℱ₁)) lam E := by
      rw [uctc_execProb_compose_eq_inline]
      exact uctc_multiHybridProb_full q Proto₁ ℱ₁ Sim₁ lam E _ _ _
    unfold uctcAdv
    rw [← h0, ← hQ]
    exact hTele (q lam) le_rfl
  refine ⟨⟨fun lam => ε₁ lam * (q lam : ℝ), negl_mul_polyBounded hε₁ hq, fun lam E hE => ?_⟩, hBound⟩
  dsimp only
  rw [mul_comm]
  exact hBound lam E hE

/-- Canonical input equivalence between two-port multi-session `(Fin q × HIn) ⊕ (Fin q × AIn)` and
`Fin q × (HIn ⊕ AIn)`. -/
def uctcSplitToProdEquiv {m : ℕ} {HIn AIn : Type} :
    (Fin m × HIn) ⊕ (Fin m × AIn) ≃ Fin m × (HIn ⊕ AIn) where
  toFun
    | Sum.inl (j, h) => (j, Sum.inl h)
    | Sum.inr (j, a) => (j, Sum.inr a)
  invFun
    | (j, Sum.inl h) => Sum.inl (j, h)
    | (j, Sum.inr a) => Sum.inr (j, a)
  left_inv x := by rcases x with ⟨j, h⟩ | ⟨j, a⟩ <;> rfl
  right_inv x := by rcases x with ⟨j, h | a⟩ <;> rfl

/-- Reindex a reactive system along an input bijection `e : ∀ lam, In' lam ≃ In lam`. -/
def uctcReindexSystem {In In' Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (e : ∀ lam, In' lam ≃ In lam) (S : UctcReactiveSystem In Out) :
    UctcReactiveSystem In' Out where
  State := S.State
  init := S.init
  outDist lam s x := S.outDist lam s (e lam x)
  nextState lam s x y := S.nextState lam s (e lam x) y

/-- Reindex an environment tree along `e : In' ≃ In`. -/
def uctcReindexEnv {In In' Out : Type} (e : In' ≃ In) :
    UctcEnvTree In' Out → UctcEnvTree In Out
  | .decide b => .decide b
  | .query x k => .query (e x) (fun y => uctcReindexEnv e (k y))
  | .rand m μ k => .rand m μ (fun i => uctcReindexEnv e (k i))

theorem uctc_execProbFrom_reindex {In In' Out : ℕ → Type} [∀ lam, Fintype (Out lam)]
    (e : ∀ lam, In' lam ≃ In lam) (S : UctcReactiveSystem In Out) (lam : ℕ) :
    ∀ (E : UctcEnvTree (In' lam) (Out lam)) (s : S.State lam),
      uctcExecProbFrom (uctcReindexSystem e S) lam s E =
        uctcExecProbFrom S lam s (uctcReindexEnv (e lam) E)
  | .decide _, _ => rfl
  | .rand _ μ k, s => by
      show ∑ i, μ.w i * uctcExecProbFrom (uctcReindexSystem e S) lam s (k i) =
        ∑ i, μ.w i * uctcExecProbFrom S lam s (uctcReindexEnv (e lam) (k i))
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_execProbFrom_reindex e S lam (k i) s]
  | .query x k, s => by
      show ∑ y, (S.outDist lam s (e lam x)).w y *
          uctcExecProbFrom (uctcReindexSystem e S) lam (S.nextState lam s (e lam x) y) (k y) =
        ∑ y, (S.outDist lam s (e lam x)).w y *
          uctcExecProbFrom S lam (S.nextState lam s (e lam x) y) (uctcReindexEnv (e lam) (k y))
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [uctc_execProbFrom_reindex e S lam (k y)]

/-- Two-port `q(lam)`-session multi-instance reactive system `(Fin q × HIn) ⊕ (Fin q × AIn)`. -/
def uctcSplitMultiSession {HIn HOut AIn AOut : ℕ → Type}
    [∀ lam, Fintype (HOut lam)] [∀ lam, Fintype (AOut lam)]
    (q : ℕ → ℕ)
    (S : UctcReactiveSystem (fun lam => HIn lam ⊕ AIn lam) (fun lam => HOut lam ⊕ AOut lam)) :
    UctcReactiveSystem (fun lam => (Fin (q lam) × HIn lam) ⊕ (Fin (q lam) × AIn lam))
      (fun lam => HOut lam ⊕ AOut lam) :=
  uctcReindexSystem (fun _ => uctcSplitToProdEquiv) (uctcMultiSession q S)

theorem uctc_portRespecting_splitMultiSession {HIn HOut AIn AOut : ℕ → Type}
    [∀ lam, Fintype (HOut lam)] [∀ lam, Fintype (AOut lam)]
    (q : ℕ → ℕ)
    {S : UctcReactiveSystem (fun lam => HIn lam ⊕ AIn lam) (fun lam => HOut lam ⊕ AOut lam)}
    (hPort : UctcPortRespecting S) :
    UctcPortRespecting (uctcSplitMultiSession q S) :=
  fun lam st => ⟨fun ⟨j, h⟩ a => (hPort lam (st j)).1 h a, fun ⟨j, a⟩ h => (hPort lam (st j)).2 a h⟩

theorem uctc_splitMulti_liftAdv_prog_eq {HIn HOut AIn₂ AOut₂ AIn₁ AOut₁ : ℕ → Type}
    [∀ lam, Fintype (HOut lam)] [∀ lam, Nonempty (HOut lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Fintype (AOut₁ lam)]
    (q : ℕ → ℕ) (Sim : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁)
    (ℱ : UctcReactiveSystem (fun lam => HIn lam ⊕ AIn₁ lam) (fun lam => HOut lam ⊕ AOut₁ lam))
    (lam : ℕ) (j : Fin (q lam)) (st : Fin (q lam) → Sim.State lam) :
    ∀ (p : UctcOracleProg (Sim.Rand lam) (AIn₁ lam) (AOut₁ lam) (AOut₂ lam × Sim.State lam))
      (stF : Fin (q lam) → ℱ.State lam)
      (cont : HOut lam ⊕ AOut₂ lam → (Fin (q lam) → Sim.State lam) →
        UctcEnvTree ((Fin (q lam) × HIn lam) ⊕ (Fin (q lam) × AIn₁ lam)) (HOut lam ⊕ AOut₁ lam)),
      uctcExecProbFrom (uctcSplitMultiSession q ℱ) lam stF
        (uctcInlineProg (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn l) (HOut := HOut)
            (uctcMultiWrapper q Sim)) lam
          (uctcLiftAdvProg st (uctcLiftSlotProg j st p)) cont) =
      uctcExecProbFrom (uctcMultiSession q ℱ) lam stF
        (uctcInlineProg (uctcMultiWrapper q (uctcLiftAdv (HIn := HIn) (HOut := HOut) Sim)) lam
          (uctcLiftSlotProg j st (uctcLiftAdvProg (st j) p))
          (fun y st' => uctcReindexEnv uctcSplitToProdEquiv (cont y st')))
  | .pure (b₂, w'), stF, cont => by
      show uctcExecProbFrom (uctcSplitMultiSession q ℱ) lam stF (cont (Sum.inr b₂) (Function.update st j w')) = _
      exact uctc_execProbFrom_reindex (fun _ => uctcSplitToProdEquiv) (uctcMultiSession q ℱ) lam _ stF
  | .coin f, stF, cont => by
      letI : Fintype (Sim.Rand lam) := Sim.fintypeRand lam
      let e := Fintype.equivFin (Sim.Rand lam)
      show ∑ i : Fin (Fintype.card (Sim.Rand lam)), (pushforward e (Sim.coinDist lam)).w i * _ =
        ∑ i : Fin (Fintype.card (Sim.Rand lam)), (pushforward e (Sim.coinDist lam)).w i * _
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact uctc_splitMulti_liftAdv_prog_eq q Sim ℱ lam j st (f (e.symm i)) stF cont
  | .call a₁ f, stF, cont => by
      rw [uctcLiftSlotProg.eq_def, uctcLiftAdvProg.eq_def]
      dsimp only
      rw [uctcLiftAdvProg.eq_def, uctcLiftSlotProg.eq_def]
      dsimp only
      show ∑ y : HOut lam ⊕ AOut₁ lam, (ℱ.outDist lam (stF j) (Sum.inr a₁)).w y * _ =
        ∑ y : HOut lam ⊕ AOut₁ lam, (ℱ.outDist lam (stF j) (Sum.inr a₁)).w y * _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun h _ => ?_
        congr 1
        have hEq := uctc_execProbFrom_reindex (fun _ => uctcSplitToProdEquiv) (uctcMultiSession q ℱ) lam
          (cont (Sum.inl h) st) (Function.update stF j (ℱ.nextState lam (stF j) (Sum.inr a₁) (Sum.inl h)))
        simpa [uctcLiftAdvProg, uctcLiftSlotProg, uctcInlineProg, Function.update_eq_self] using hEq
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        congr 1
        exact uctc_splitMulti_liftAdv_prog_eq q Sim ℱ lam j st (f b₁)
          (Function.update stF j (ℱ.nextState lam (stF j) (Sum.inr a₁) (Sum.inr b₁))) cont

theorem uctc_splitMulti_liftAdv_eq {HIn HOut AIn₂ AOut₂ AIn₁ AOut₁ : ℕ → Type}
    [∀ lam, Fintype (HOut lam)] [∀ lam, Nonempty (HOut lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Fintype (AOut₁ lam)]
    (q : ℕ → ℕ) (Sim : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁)
    (ℱ : UctcReactiveSystem (fun lam => HIn lam ⊕ AIn₁ lam) (fun lam => HOut lam ⊕ AOut₁ lam))
    (lam : ℕ) :
    ∀ (E : UctcEnvTree ((Fin (q lam) × HIn lam) ⊕ (Fin (q lam) × AIn₂ lam)) (HOut lam ⊕ AOut₂ lam))
      (st : Fin (q lam) → Sim.State lam) (stF : Fin (q lam) → ℱ.State lam),
      uctcExecProbFrom (uctcSplitMultiSession q ℱ) lam stF
        (uctcInlineEnv (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn l) (HOut := HOut)
            (uctcMultiWrapper q Sim)) lam st E) =
      uctcExecProbFrom (uctcMultiSession q ℱ) lam stF
        (uctcInlineEnv (uctcMultiWrapper q (uctcLiftAdv (HIn := HIn) (HOut := HOut) Sim)) lam st
          (uctcReindexEnv uctcSplitToProdEquiv E))
  | .decide _, _, _ => rfl
  | .rand _ μ k, st, stF => by
      show ∑ i, μ.w i * _ = ∑ i, μ.w i * _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_splitMulti_liftAdv_eq q Sim ℱ lam (k i) st stF]
  | .query (Sum.inl (j, h)) k, st, stF => by
      show ∑ y : HOut lam ⊕ AOut₁ lam, (ℱ.outDist lam (stF j) (Sum.inl h)).w y * _ =
        ∑ y : HOut lam ⊕ AOut₁ lam, (ℱ.outDist lam (stF j) (Sum.inl h)).w y * _
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      cases y with
      | inl h' =>
        have hRec := uctc_splitMulti_liftAdv_eq q Sim ℱ lam (k (Sum.inl h')) st
          (Function.update stF j (ℱ.nextState lam (stF j) (Sum.inl h) (Sum.inl h')))
        simpa [uctcSplitMultiSession, uctcReindexSystem, uctcMultiSession, uctcSplitToProdEquiv,
          uctcInlineProg, uctcLiftSlotProg, Function.update_eq_self] using hRec
      | inr b₁ =>
        have hRec := uctc_splitMulti_liftAdv_eq q Sim ℱ lam (k (Sum.inl (Classical.arbitrary (HOut lam)))) st
          (Function.update stF j (ℱ.nextState lam (stF j) (Sum.inl h) (Sum.inr b₁)))
        simpa [uctcSplitMultiSession, uctcReindexSystem, uctcMultiSession, uctcSplitToProdEquiv,
          uctcInlineProg, uctcLiftSlotProg, Function.update_eq_self] using hRec
  | .query (Sum.inr (j, a)) k, st, stF => by
      have hP := uctc_splitMulti_liftAdv_prog_eq q Sim ℱ lam j st (Sim.step lam (st j) a) stF
        (fun y st' => uctcInlineEnv (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn l) (HOut := HOut)
          (uctcMultiWrapper q Sim)) lam st' (k y))
      refine hP.trans ?_
      have hGen : ∀ (p : UctcOracleProg (Sim.Rand lam) (AIn₁ lam) (AOut₁ lam) (AOut₂ lam × Sim.State lam))
          (stF' : Fin (q lam) → ℱ.State lam),
          uctcExecProbFrom (uctcMultiSession q ℱ) lam stF'
            (uctcInlineProg (uctcMultiWrapper q (uctcLiftAdv (HIn := HIn) (HOut := HOut) Sim)) lam
              (uctcLiftSlotProg j st (uctcLiftAdvProg (st j) p))
              (fun y st' => uctcReindexEnv uctcSplitToProdEquiv
                (uctcInlineEnv (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn l) (HOut := HOut)
                  (uctcMultiWrapper q Sim)) lam st' (k y)))) =
          uctcExecProbFrom (uctcMultiSession q ℱ) lam stF'
            (uctcInlineProg (uctcMultiWrapper q (uctcLiftAdv (HIn := HIn) (HOut := HOut) Sim)) lam
              (uctcLiftSlotProg j st (uctcLiftAdvProg (st j) p))
              (fun y st' => uctcInlineEnv (uctcMultiWrapper q (uctcLiftAdv (HIn := HIn) (HOut := HOut) Sim))
                lam st' (uctcReindexEnv uctcSplitToProdEquiv (k y)))) := by
        intro p
        induction p with
        | pure r =>
          intro stF'
          have h1 := uctc_execProbFrom_reindex (fun _ => uctcSplitToProdEquiv) (uctcMultiSession q ℱ) lam
            (uctcInlineEnv (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn l) (HOut := HOut)
              (uctcMultiWrapper q Sim)) lam (Function.update st j r.2) (k (Sum.inr r.1))) stF'
          exact h1.symm.trans (uctc_splitMulti_liftAdv_eq q Sim ℱ lam (k (Sum.inr r.1)) (Function.update st j r.2) stF')
        | coin _ ih =>
          intro stF'
          letI : Fintype (Sim.Rand lam) := Sim.fintypeRand lam
          let e := Fintype.equivFin (Sim.Rand lam)
          show ∑ i : Fin (Fintype.card (Sim.Rand lam)), (pushforward e (Sim.coinDist lam)).w i * _ =
            ∑ i : Fin (Fintype.card (Sim.Rand lam)), (pushforward e (Sim.coinDist lam)).w i * _
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact ih (e.symm i) stF'
        | call a₁ _ ih =>
          intro stF'
          rw [uctcLiftAdvProg.eq_def]
          dsimp only
          rw [uctcLiftSlotProg.eq_def]
          dsimp only
          show ∑ y : HOut lam ⊕ AOut₁ lam, (ℱ.outDist lam (stF' j) (Sum.inr a₁)).w y * _ =
            ∑ y : HOut lam ⊕ AOut₁ lam, (ℱ.outDist lam (stF' j) (Sum.inr a₁)).w y * _
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun h _ => ?_
            congr 1
            have h1 := uctc_execProbFrom_reindex (fun _ => uctcSplitToProdEquiv) (uctcMultiSession q ℱ) lam
              (uctcInlineEnv (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn l) (HOut := HOut)
                (uctcMultiWrapper q Sim)) lam (Function.update st j (st j)) (k (Sum.inl h)))
              (Function.update stF' j (ℱ.nextState lam (stF' j) (Sum.inr a₁) (Sum.inl h)))
            exact h1.symm.trans (uctc_splitMulti_liftAdv_eq q Sim ℱ lam (k (Sum.inl h)) _ _)
          · refine Finset.sum_congr rfl fun b₁ _ => ?_
            congr 1
            exact ih b₁ (Function.update stF' j (ℱ.nextState lam (stF' j) (Sum.inr a₁) (Sum.inr b₁)))
      exact hGen (Sim.step lam (st j) a) stF

/-- **Flagship Theorem 5b — Polynomial Multi-Session UC Composition (`uctc_poly_session_composition`):**
Composing outer protocol `ρ` calling `q(lam)` concurrent instances of `Proto₁` (`PolyBounded q`),
where `Proto₁` UC-realizes port-respecting `ℱ₁` (`Sim₁`, `ε₁`) and `ρ^{ℱ₁^{q}}` UC-realizes `ℱ₂`
(`Sim₂`, `ε₂`), yields UC-realization of `ℱ₂` via `(uctcLiftAdv (uctcMultiWrapper q Sim₁)) ∘ Sim₂`
with total advantage `≤ ε₂ lam + (q lam : ℝ) * ε₁ lam` (`Negligible`). -/
theorem uctc_poly_session_composition
    {HIn₂ HOut₂ HIn₁ HOut₁ AIn₂ AOut₂ AIn₁ AOut₁ InF₂ OutF₂ : ℕ → Type}
    [∀ lam, Fintype (HOut₂ lam)] [∀ lam, Nonempty (HOut₂ lam)]
    [∀ lam, Fintype (HOut₁ lam)] [∀ lam, Nonempty (HOut₁ lam)]
    [∀ lam, Fintype (AOut₂ lam)] [∀ lam, Nonempty (AOut₂ lam)]
    [∀ lam, Fintype (AOut₁ lam)] [∀ lam, Nonempty (AOut₁ lam)]
    [∀ lam, Fintype (OutF₂ lam)]
    (q : ℕ → ℕ) (hq : PolyBounded (fun lam => (q lam : ℝ)))
    {𝒟₁ : ∀ lam, Set (UctcEnvTree (HIn₁ lam ⊕ AIn₂ lam) (HOut₁ lam ⊕ AOut₂ lam))}
    {𝒟_multi : ∀ lam, Set (UctcEnvTree (Fin (q lam) × (HIn₁ lam ⊕ AIn₂ lam)) (HOut₁ lam ⊕ AOut₂ lam))}
    {𝒟₂ : ∀ lam, Set (UctcEnvTree (HIn₂ lam ⊕ (Fin (q lam) × AIn₂ lam)) (HOut₂ lam ⊕ AOut₂ lam))}
    {𝒟₂' : ∀ lam, Set (UctcEnvTree (HIn₂ lam ⊕ (Fin (q lam) × AIn₁ lam)) (HOut₂ lam ⊕ AOut₁ lam))}
    {Proto₁ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₂ lam) (fun lam => HOut₁ lam ⊕ AOut₂ lam)}
    {ℱ₁ : UctcReactiveSystem (fun lam => HIn₁ lam ⊕ AIn₁ lam) (fun lam => HOut₁ lam ⊕ AOut₁ lam)}
    {ℱ₂ : UctcReactiveSystem InF₂ OutF₂}
    {ρ : UctcWrapper HIn₂ HOut₂ (fun lam => Fin (q lam) × HIn₁ lam) HOut₁}
    {Sim₁ : UctcWrapper AIn₂ AOut₂ AIn₁ AOut₁}
    {Sim₂ : UctcWrapper (fun lam => HIn₂ lam ⊕ (Fin (q lam) × AIn₁ lam))
      (fun lam => HOut₂ lam ⊕ AOut₁ lam) InF₂ OutF₂}
    (hPort : UctcPortRespecting ℱ₁)
    {ε₁ ε₂ : ℕ → ℝ} (hε₁ : Negligible ε₁) (hε₂ : Negligible ε₂)
    (hReal₁ : ∀ lam, ∀ E ∈ 𝒟₁ lam,
      uctcAdv Proto₁ (uctcComposeSystem (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim₁) ℱ₁) lam E ≤ ε₁ lam)
    (hReal₂ : ∀ lam, ∀ E ∈ 𝒟₂' lam,
      uctcAdv (uctcComposeSystem (uctcLiftHonest (AIn := fun l => Fin (q l) × AIn₁ l) (AOut := AOut₁) ρ)
          (uctcSplitMultiSession q ℱ₁))
        (uctcComposeSystem Sim₂ ℱ₂) lam E ≤ ε₂ lam)
    (hClosedρ : ∀ lam, ∀ E ∈ 𝒟₂ lam,
      uctcReindexEnv uctcSplitToProdEquiv
        (uctcInlineEnv (uctcLiftHonest (AIn := fun l => Fin (q l) × AIn₂ l) (AOut := AOut₂) ρ)
          lam (ρ.init lam) E) ∈ 𝒟_multi lam)
    (hSlot : UctcMultiSlotClosedUnder q Proto₁ ℱ₁ (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim₁) 𝒟_multi 𝒟₁)
    (hClosedSim₁ : UctcEnvClosedUnder
      (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) (uctcMultiWrapper q Sim₁)) 𝒟₂ 𝒟₂') :
    let SimComp := uctcComposeWrapper
      (uctcLiftAdv (HIn := HIn₂) (HOut := HOut₂) (uctcMultiWrapper q Sim₁)) Sim₂
    UctcUCRealizes 𝒟₂
      (uctcComposeSystem (uctcLiftHonest (AIn := fun l => Fin (q l) × AIn₂ l) (AOut := AOut₂) ρ)
        (uctcSplitMultiSession q Proto₁)) ℱ₂ SimComp ∧
    ∀ lam, ∀ E ∈ 𝒟₂ lam,
      uctcAdv
        (uctcComposeSystem (uctcLiftHonest (AIn := fun l => Fin (q l) × AIn₂ l) (AOut := AOut₂) ρ)
          (uctcSplitMultiSession q Proto₁))
        (uctcComposeSystem SimComp ℱ₂) lam E ≤ ε₂ lam + (q lam : ℝ) * ε₁ lam := by
  intro SimComp
  have hMulti := uctc_multiSession_uc_realizes q hq hε₁ hReal₁ hSlot
  have hRealMultiSplit : ∀ lam,
      ∀ E ∈ (fun l => {E' | uctcReindexEnv uctcSplitToProdEquiv E' ∈ 𝒟_multi l}) lam,
      uctcAdv (uctcSplitMultiSession q Proto₁)
        (uctcComposeSystem
          (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn₁ l) (HOut := HOut₁)
            (uctcMultiWrapper q Sim₁))
          (uctcSplitMultiSession q ℱ₁)) lam E ≤ (q lam : ℝ) * ε₁ lam := by
    intro lam E hE
    unfold uctcAdv
    have hL : uctcExecProb (uctcSplitMultiSession q Proto₁) lam E =
        uctcExecProb (uctcMultiSession q Proto₁) lam (uctcReindexEnv uctcSplitToProdEquiv E) :=
      uctc_execProbFrom_reindex (fun _ => uctcSplitToProdEquiv) (uctcMultiSession q Proto₁) lam E _
    have hR : uctcExecProb
        (uctcComposeSystem
          (uctcLiftAdv (HIn := fun l => Fin (q l) × HIn₁ l) (HOut := HOut₁)
            (uctcMultiWrapper q Sim₁))
          (uctcSplitMultiSession q ℱ₁)) lam E =
        uctcExecProb
          (uctcComposeSystem (uctcMultiWrapper q (uctcLiftAdv (HIn := HIn₁) (HOut := HOut₁) Sim₁))
            (uctcMultiSession q ℱ₁)) lam (uctcReindexEnv uctcSplitToProdEquiv E) := by
      rw [uctc_execProb_compose_eq_inline, uctc_execProb_compose_eq_inline]
      exact uctc_splitMulti_liftAdv_eq q Sim₁ ℱ₁ lam E _ _
    rw [hL, hR]
    exact hMulti.2 lam _ hE
  have hNegQ : Negligible (fun lam => (q lam : ℝ) * ε₁ lam) := by
    have h := negl_mul_polyBounded hε₁ hq
    simpa [mul_comm] using h
  exact uctc_universal_composition
    (𝒟₁ := fun l => {E' | uctcReindexEnv uctcSplitToProdEquiv E' ∈ 𝒟_multi l})
    (uctc_portRespecting_splitMultiSession q hPort) hNegQ hε₂
    hRealMultiSplit hReal₂ hClosedρ hClosedSim₁

/-! ### Failure Walls 5a & 5b: Necessity of Polynomial Sessions & Resource-Bounded Environments -/

/-- **Failure Wall 5a (`uctc_superpoly_sessions_break_uc_wall`):**
Polynomial session count is necessary in `uctc_poly_session_composition`: lifting
`PolyTimeOversight.hybrid_poly_length_necessary_wall`, every adjacent ramp step has uniform
negligible UC advantage `≤ (1 / 2) ^ lam`, yet after `2 ^ lam` steps the endpoints are separated
with exact UC distinguishing advantage `1` by a 1-query environment. -/
theorem uctc_superpoly_sessions_break_uc_wall :
    (Negligible (fun lam => (1 / 2 : ℝ) ^ lam) ∧
      ∀ lam i : ℕ, ∀ E ∈ uctcOneQuerySet (Set.univ : Set (Bool → Bool)),
        uctcAdv (uctcOneShotSystem (fun l => rampDist l i))
          (uctcOneShotSystem (fun l => rampDist l (i + 1))) lam E ≤ (1 / 2 : ℝ) ^ lam) ∧
    (∀ lam : ℕ,
      uctcAdv (uctcOneShotSystem (fun l => rampDist l 0))
        (uctcOneShotSystem (fun l => rampDist l (2 ^ l))) lam (uctcOneQueryEnv id) = 1) ∧
    ¬ UctcUCRealizes (fun _ => uctcOneQuerySet (Set.univ : Set (Bool → Bool)))
        (uctcOneShotSystem (fun l => rampDist l 0))
        (uctcOneShotSystem (fun l => rampDist l (2 ^ l))) uctcIdWrapper := by
  have hWall := PolyTimeOversight.hybrid_poly_length_necessary_wall
  refine ⟨⟨negl_exp_decay, fun lam i E hE => ?_⟩, ?_, ?_⟩
  · rcases hE with ⟨D, hD, rfl⟩
    unfold uctcAdv
    rw [uctc_execProb_oneShot_oneQuery, uctc_execProb_oneShot_oneQuery]
    exact hWall.1 lam i D hD
  · intro lam
    unfold uctcAdv
    rw [uctc_execProb_oneShot_oneQuery, uctc_execProb_oneShot_oneQuery]
    have h0 : acceptProb (rampDist lam 0) id = 0 := by
      unfold acceptProb rampDist bernDist rampProb
      rw [Fintype.sum_bool]
      simp
    have h1 : acceptProb (rampDist lam (2 ^ lam)) id = 1 := by
      unfold acceptProb rampDist bernDist rampProb
      rw [Fintype.sum_bool]
      have hpos : (2 : ℝ) ^ lam ≠ 0 := by positivity
      simp only [id, ↓reduceIte, Bool.false_eq_true, add_zero, cond_true, min_self,
        Nat.cast_pow, Nat.cast_ofNat]
      exact div_self hpos
    rw [h0, h1]
    norm_num
  · intro hUC
    exact hWall.2 ((uctc_one_query_iff_asympCompIndist (fun _ => Set.univ)
      (fun l => rampDist l 0) (fun l => rampDist l (2 ^ l))).mp hUC)

/-- **Failure Wall 5b (`uctc_unbounded_env_breaks_comp_uc_wall`):**
Resource-bounded environment classes `𝒟` are necessary for computational UC hiding:
1. `cleanWeights` vs `plantedWeights` (`parityBoundedCommit lam` of `false` vs `true`) UC-realize
   each other with advantage `0` under `QueryBounded (lam + 1) lam`, yet widening `𝒟` to `Set.univ`
   achieves UC distinguishing advantage **`1`** (via `bitParity`);
2. `stretchGenDist` vs `unifDist (Fin (lam + 1) → Bool)` UC-realize each other with advantage `0`
   under `QueryBounded (lam + 1) lam`, yet widening `𝒟` to `Set.univ` breaks UC realization with
   advantage `≥ 1 / 2` (lifted directly from `PolyTimeOversight.parity_stretch_unbounded_gap`). -/
theorem uctc_unbounded_env_breaks_comp_uc_wall :
    (UctcUCRealizes (fun lam => uctcOneQuerySet (QueryBounded (lam + 1) lam))
        (uctcOneShotSystem cleanWeights) (uctcOneShotSystem plantedWeights) uctcIdWrapper ∧
      (∀ lam : ℕ,
        uctcAdv (uctcOneShotSystem cleanWeights) (uctcOneShotSystem plantedWeights) lam
          (uctcOneQueryEnv bitParity) = 1) ∧
      ¬ UctcUCRealizes (fun lam => uctcOneQuerySet (Set.univ : Set ((Fin (lam + 1) → Bool) → Bool)))
          (uctcOneShotSystem cleanWeights) (uctcOneShotSystem plantedWeights) uctcIdWrapper) ∧
    (UctcUCRealizes (fun lam => uctcOneQuerySet (QueryBounded (lam + 1) lam))
        (uctcOneShotSystem stretchGenDist)
        (uctcOneShotSystem (fun lam => unifDist (Fin (lam + 1) → Bool))) uctcIdWrapper ∧
      (∀ lam : ℕ, ∃ E ∈ uctcOneQuerySet (Set.univ : Set ((Fin (lam + 1) → Bool) → Bool)),
        1 / 2 ≤ uctcAdv (uctcOneShotSystem stretchGenDist)
          (uctcOneShotSystem (fun l => unifDist (Fin (l + 1) → Bool))) lam E) ∧
      ¬ UctcUCRealizes (fun lam => uctcOneQuerySet (Set.univ : Set ((Fin (lam + 1) → Bool) → Bool)))
          (uctcOneShotSystem stretchGenDist)
          (uctcOneShotSystem (fun lam => unifDist (Fin (lam + 1) → Bool))) uctcIdWrapper) := by
  have hPlant := PolyTimeOversight.parity_plant_asympIndist_tv_one
  have hStretch := PolyTimeOversight.parity_stretch_asympIndist
  refine ⟨⟨(uctc_one_query_iff_asympCompIndist _ _ _).mpr hPlant.1, ?_, ?_⟩,
          ⟨(uctc_one_query_iff_asympCompIndist _ _ _).mpr hStretch, ?_, ?_⟩⟩
  · intro lam
    unfold uctcAdv
    rw [uctc_execProb_oneShot_oneQuery, uctc_execProb_oneShot_oneQuery]
    unfold cleanWeights plantedWeights
    rw [commitDist_parityBoundedCommit_eq, commitDist_parityBoundedCommit_eq]
    exact (parity_steganography_wall (n := lam + 1) (Nat.succ_pos lam)).2.2.2
  · intro hUC
    have hAsymp := (uctc_one_query_iff_asympCompIndist
      (fun lam => (Set.univ : Set ((Fin (lam + 1) → Bool) → Bool))) cleanWeights plantedWeights).mp hUC
    have hNegTV : Negligible (fun lam => tvDist (cleanWeights lam) (plantedWeights lam)) :=
      (asympCompIndist_univ_iff cleanWeights plantedWeights).mp hAsymp
    have h1 : ¬ Negligible (fun lam => tvDist (cleanWeights lam) (plantedWeights lam)) :=
      not_negl_of_io_inv_poly (c := 1) (k := 0) one_pos (fun N => ⟨N, le_rfl, by
        rw [hPlant.2 N, pow_zero, mul_one, abs_one]⟩)
    exact h1 hNegTV
  · intro lam
    obtain ⟨D, hD, hAdv⟩ := PolyTimeOversight.parity_stretch_unbounded_gap lam
    refine ⟨uctcOneQueryEnv D, ⟨D, hD, rfl⟩, ?_⟩
    unfold uctcAdv
    rw [uctc_execProb_oneShot_oneQuery, uctc_execProb_oneShot_oneQuery]
    exact hAdv
  · intro hUC
    obtain ⟨ε, hε, hB⟩ := hUC
    refine not_negl_of_io_inv_poly (c := 1 / 2) (k := 0) (by norm_num) (fun N => ⟨N, le_rfl, ?_⟩) hε
    obtain ⟨D, hD, hAdv⟩ := PolyTimeOversight.parity_stretch_unbounded_gap N
    have hE := hB N (uctcOneQueryEnv D) ⟨D, hD, rfl⟩
    unfold uctcAdv at hE
    rw [uctc_execProb_idWrapper, uctc_execProb_oneShot_oneQuery, uctc_execProb_oneShot_oneQuery] at hE
    rw [pow_zero, mul_one]
    exact le_trans (le_trans hAdv hE) (le_abs_self _)

/-! ## Section 4: Flagship Theorem 6 — Verifiable Threshold Revocation (`VTR`), Witness, Co-Gov Bridge & `|C| ≥ t` Wall -/

/-- Trivial stateless unit system used to host standalone protocols expressed via `UctcWrapper`
(giving exact private-state hiding through `uctcComposeSystem` + `uctc_execProb_compose_eq_inline`). -/
noncomputable def uctcUnitSystem : UctcReactiveSystem (fun _ => Unit) (fun _ => Unit) where
  State _ := Unit
  init _ := ()
  outDist _ _ _ := diracDist ()
  nextState _ _ _ _ := ()

/-- Input interface of Verifiable Threshold Revocation (`VTR`):
- `deal`: trigger dealer share + commitment generation;
- `revoke Q corruptSubmit`: trigger emergency brake on quorum `Q` with corrupted share openings `corruptSubmit`. -/
inductive UctcVTRIn (n : ℕ) (F : Type) (R : ℕ → Type) (C : Finset (Fin n)) (lam : ℕ) : Type where
  | deal : UctcVTRIn n F R C lam
  | revoke : Finset (Fin n) → (C → F × R lam) → UctcVTRIn n F R C lam

/-- Public + corrupted-coalition deal view `(key, allCommitments, corruptedOpenings)`. -/
abbrev UctcVTRDealView (n : ℕ) (F : Type) (K R Comm : ℕ → Type) (C : Finset (Fin n)) (lam : ℕ) : Type :=
  K lam × (Fin n → Comm lam) × (C → F × R lam)

/-- Output interface of `VTR`: `Sum.inl` for deal views, `Sum.inr` for emergency-brake outcomes. -/
abbrev UctcVTROut (n : ℕ) (F : Type) (K R Comm : ℕ → Type) (C : Finset (Fin n)) (lam : ℕ) : Type :=
  Option (UctcVTRDealView n F K R Comm C lam) ⊕ Option F

/-- Input interface of ideal emergency-brake functionality `uctcBrakeIdeal`:
`Sum.inl ()` records deal; `Sum.inr (Q, ok)` triggers revocation on quorum `Q` if `ok = true`. -/
abbrev UctcBrakeIn (n : ℕ) : Type := Unit ⊕ (Finset (Fin n) × Bool)

/-- Output interface of `uctcBrakeIdeal`. -/
abbrev UctcBrakeOut (F : Type) : Type := Option Unit ⊕ Option F

/-- Uniform dealer randomness `(key, shamirCoeffs, perGuardianCommitRand)` for a `VTR` session. -/
abbrev UctcVTRDealRand (F : Type) (K R : ℕ → Type) (n t lam : ℕ) : Type :=
  K lam × (Fin (t - 1) → F) × (Fin n → R lam)

/-- Canonical `t`-subset Lagrange reconstruction helper backed by `CryptoClosure.shamir_lagrange_reconstruct`. -/
noncomputable def uctcReconstruct {F : Type} [Field F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    (Q : Finset (Fin n)) (shares : Fin n → F) : Option F :=
  open Classical in
  if hGe : t ≤ Q.card then
    let Q' := (CryptoClosure.shamir_lagrange_reconstruct ht α hInj Q hGe).choose
    some ((Lagrange.interpolate Q' α shares).eval 0)
  else
    none

theorem uctc_reconstruct_eq_secret {F : Type} [Field F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {Q : Finset (Fin n)} (hGe : t ≤ Q.card) {s : F} {coeffs : Fin (t - 1) → F}
    {shares : Fin n → F} (hEq : ∀ i ∈ Q, shares i = shamirShare α s coeffs i) :
    uctcReconstruct ht α hInj Q shares = some s := by
  classical
  unfold uctcReconstruct
  rw [dif_pos hGe]
  have hSpec := (CryptoClosure.shamir_lagrange_reconstruct ht α hInj Q hGe).choose_spec
  dsimp only
  congr 1
  rw [Lagrange.interpolate_eq_of_values_eq_on _ _ (fun i hi => hEq i (hSpec.1 hi))]
  exact hSpec.2.2 s coeffs

/-- Private phase state of the unified `VTR` core wrapper (`0 = init`, `1 = dealt`, `2 = done`). -/
inductive UctcVTRState (F : Type) (K R Comm : ℕ → Type) (n t lam : ℕ) : Type where
  | init : UctcVTRState F K R Comm n t lam
  | dealt : K lam → (Fin (t - 1) → F) → (Fin n → Comm lam) → UctcVTRState F K R Comm n t lam
  | done : UctcVTRState F K R Comm n t lam

/-- Helper selecting committed share message for guardian `i` at sub-hybrid index `dummyHonestFrom`:
corrupted guardians always commit to `shamirShare α dealSecret coeffs i`; the first
`dummyHonestFrom` honest guardians (ordered via `Finset.equivFin (Cᶜ)`) commit to `0`. -/
noncomputable def uctcVTRCommitMsg {F : Type} [Field F] {n t : ℕ}
    (α : Fin n → F) (C : Finset (Fin n)) (dummyHonestFrom : ℕ) (dealSecret : F)
    (coeffs : Fin (t - 1) → F) (i : Fin n) : F :=
  if h : i ∈ Cᶜ then
    if ((Finset.equivFin (Cᶜ : Finset (Fin n))) ⟨i, h⟩).val < dummyHonestFrom then 0
    else shamirShare α dealSecret coeffs i
  else
    shamirShare α dealSecret coeffs i

theorem uctc_vtrCommitMsg_zero {F : Type} [Field F] {n t : ℕ}
    (α : Fin n → F) (C : Finset (Fin n)) (dealSecret : F) (coeffs : Fin (t - 1) → F) (i : Fin n) :
    uctcVTRCommitMsg α C 0 dealSecret coeffs i = shamirShare α dealSecret coeffs i := by
  unfold uctcVTRCommitMsg
  by_cases h : i ∈ Cᶜ
  · rw [dif_pos h, if_neg (Nat.not_lt_zero _)]
  · rw [dif_neg h]

theorem uctc_vtrCommitMsg_all_honest {F : Type} [Field F] {n t : ℕ}
    (α : Fin n → F) (C : Finset (Fin n)) (dealSecret : F) (coeffs : Fin (t - 1) → F) (i : Fin n) :
    uctcVTRCommitMsg α C (Cᶜ : Finset (Fin n)).card dealSecret coeffs i =
      if i ∈ C then shamirShare α dealSecret coeffs i else 0 := by
  unfold uctcVTRCommitMsg
  by_cases hC : i ∈ C
  · have hNot : i ∉ (Cᶜ : Finset (Fin n)) := by simp [hC]
    rw [dif_neg hNot, if_pos hC]
  · have hIn : i ∈ (Cᶜ : Finset (Fin n)) := Finset.mem_compl.mpr hC
    rw [dif_pos hIn, if_pos ((Finset.equivFin (Cᶜ : Finset (Fin n))) ⟨i, hIn⟩).isLt, if_neg hC]

/-- Compute all `n` share commitments for `uctcVTRCoreWrapper`. -/
noncomputable def uctcVTRComms {F : Type} [Field F] {n t : ℕ}
    {K R Comm : ℕ → Type} (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (dummyHonestFrom : ℕ) (dealSecret : F)
    (lam : ℕ) (k : K lam) (coeffs : Fin (t - 1) → F) (rand : Fin n → R lam) : Fin n → Comm lam :=
  fun i => S.commit lam k (uctcVTRCommitMsg α C dummyHonestFrom dealSecret coeffs i) (rand i)

/-- Compute `dealView` from `(k, coeffs, rand)` at hybrid parameters `(dummyHonestFrom, dealSecret)`. -/
noncomputable def uctcVTRMakeDealView {F : Type} [Field F] {n t : ℕ}
    {K R Comm : ℕ → Type} (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (dummyHonestFrom : ℕ) (dealSecret : F)
    (lam : ℕ) (k : K lam) (coeffs : Fin (t - 1) → F) (rand : Fin n → R lam) :
    UctcVTRDealView n F K R Comm C lam :=
  (k, uctcVTRComms S α C dummyHonestFrom dealSecret lam k coeffs rand,
    fun i : C => (shamirShare α dealSecret coeffs i.1, rand i.1))

/-- Compute the revocation outcome in phase `dealt` for real (`idealRevoke = false`) or ideal
(`idealRevoke = true`) reconstruction. -/
noncomputable def uctcVTRRevokeOut {F : Type} [Field F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type} (S : KeyedCommit K (fun _ => F) R Comm)
    (C : Finset (Fin n)) (idealRevoke : Bool) (dealSecret idealSecret : F)
    (lam : ℕ) (k : K lam) (coeffs : Fin (t - 1) → F) (com : Fin n → Comm lam)
    (Q : Finset (Fin n)) (sub : C → F × R lam) : Option F :=
  if t ≤ Q.card then
    if ∀ i : C, i.1 ∈ Q → S.verify lam k (com i.1) (sub i).1 (sub i).2 = true then
      if idealRevoke then
        some idealSecret
      else
        uctcReconstruct ht α hInj Q (fun i =>
          if h : i ∈ C then (sub ⟨i, h⟩).1 else shamirShare α dealSecret coeffs i)
    else
      none
  else
    none

/-- Unified `VTR` protocol/hybrid wrapper atop `uctcUnitSystem`:
- `(0, false, s, s)` is the concrete `VTR` protocol `uctcVTRReal`;
- `((Cᶜ).card, false, s, s)` is Hybrid `H₁` (dummy honest share commitments);
- `((Cᶜ).card, true, s, s)` is Hybrid `H₂` (idealized brake secret output);
- `((Cᶜ).card, true, 0, s)` is Hybrid `H₃` (= `uctcComposeSystem uctcVTRSim (uctcBrakeIdeal s)`). -/
noncomputable def uctcVTRCoreWrapper {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dummyHonestFrom : ℕ) (idealRevoke : Bool) (dealSecret idealSecret : F) :
    UctcWrapper (UctcVTRIn n F R C) (UctcVTROut n F K R Comm C) (fun _ => Unit) (fun _ => Unit) where
  State lam := UctcVTRState F K R Comm n t lam
  init _ := .init
  Rand lam := UctcVTRDealRand F K R n t lam
  fintypeRand _ := inferInstance
  coinDist lam := unifDist (UctcVTRDealRand F K R n t lam)
  step lam st x :=
    match st, x with
    | .init, .deal =>
        .coin (fun d =>
          let k := d.1
          let coeffs := d.2.1
          let rand := d.2.2
          let com := uctcVTRComms S α C dummyHonestFrom dealSecret lam k coeffs rand
          let view := uctcVTRMakeDealView S α C dummyHonestFrom dealSecret lam k coeffs rand
          .pure (Sum.inl (some view), .dealt k coeffs com))
    | .init, .revoke _ _ => .pure (Sum.inr none, .init)
    | .dealt k coeffs com, .deal => .pure (Sum.inl none, .dealt k coeffs com)
    | .dealt k coeffs com, .revoke Q sub =>
        .pure (Sum.inr (uctcVTRRevokeOut ht α hInj S C idealRevoke dealSecret idealSecret lam k coeffs com Q sub), .done)
    | .done, .deal => .pure (Sum.inl none, .done)
    | .done, .revoke _ _ => .pure (Sum.inr none, .done)

/-- **Concrete Verifiable Threshold Revocation (`uctcVTRReal`):**
Real-world `(t, n)` Shamir + `KeyedCommit` verifiable emergency-brake protocol for secret `s : F`. -/
noncomputable def uctcVTRReal {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (s : F) :
    UctcReactiveSystem (UctcVTRIn n F R C) (UctcVTROut n F K R Comm C) :=
  uctcComposeSystem (uctcVTRCoreWrapper ht α hInj S C 0 false s s) uctcUnitSystem

/-- **Ideal Emergency-Brake Functionality (`uctcBrakeIdeal`):**
Stores secret `s : F` privately; reveals `()` on deal (leaking zero bits of `s`), and emits `some s`
only on a qualified valid revocation (`t ≤ Q.card ∧ ok = true`). -/
noncomputable def uctcBrakeIdeal {F : Type} [Fintype F] [DecidableEq F]
    (n t : ℕ) (s : F) :
    UctcReactiveSystem (fun _ => UctcBrakeIn n) (fun _ => UctcBrakeOut F) where
  State _ := Fin 3
  init _ := 0
  outDist _ st x :=
    match st.val, x with
    | 0, Sum.inl () => diracDist (Sum.inl (some ()))
    | 0, Sum.inr _ => diracDist (Sum.inr none)
    | 1, Sum.inl () => diracDist (Sum.inl none)
    | 1, Sum.inr (Q, ok) =>
        if t ≤ Q.card ∧ ok = true then diracDist (Sum.inr (some s)) else diracDist (Sum.inr none)
    | _, Sum.inl () => diracDist (Sum.inl none)
    | _, Sum.inr _ => diracDist (Sum.inr none)
  nextState _ st x _ :=
    match st.val, x with
    | 0, Sum.inl () => 1
    | 1, Sum.inr _ => 2
    | _, _ => st

/-- **Secret-Free VTR Simulator (`uctcVTRSim`):**
Takes NO secret `s : F`; generates dummy Shamir shares of `0` (matching `< t` corrupted shares
identically via `CryptoClosure.shamirShiftPoly` / `shamir_lt_t_privacy_tv_zero`) and dummy
commitments to `0` for all honest guardians `i ∉ C`. -/
noncomputable def uctcVTRSim {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (α : Fin n → F)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) :
    UctcWrapper (UctcVTRIn n F R C) (UctcVTROut n F K R Comm C)
      (fun _ => UctcBrakeIn n) (fun _ => UctcBrakeOut F) where
  State lam := Option (K lam × (Fin n → Comm lam))
  init _ := none
  Rand lam := UctcVTRDealRand F K R n t lam
  fintypeRand _ := inferInstance
  coinDist lam := unifDist (UctcVTRDealRand F K R n t lam)
  step lam st x :=
    match st, x with
    | none, .deal =>
        .call (Sum.inl ()) (fun _ =>
          .coin (fun d =>
            let k := d.1
            let coeffs := d.2.1
            let rand := d.2.2
            let com := uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card 0 lam k coeffs rand
            let view := uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card 0 lam k coeffs rand
            .pure (Sum.inl (some view), some (k, com))))
    | none, .revoke _ _ => .pure (Sum.inr none, none)
    | some kc, .deal => .pure (Sum.inl none, some kc)
    | some (k, com), .revoke Q sub =>
        let ok : Bool := decide (∀ i : C, i.1 ∈ Q → S.verify lam k (com i.1) (sub i).1 (sub i).2 = true)
        .call (Sum.inr (Q, ok)) (fun y =>
          match y with
          | Sum.inr opt => .pure (Sum.inr opt, some (k, com))
          | Sum.inl _ => .pure (Sum.inr none, some (k, com)))

/-- Helper evaluating `uctcVTRCoreWrapper` directly on `uctcUnitSystem`. -/
noncomputable def uctcVTRCoreProb {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dummyHonestFrom : ℕ) (idealRevoke : Bool) (dealSecret idealSecret : F) (lam : ℕ)
    (st : UctcVTRState F K R Comm n t lam)
    (E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)) : ℝ :=
  uctcExecProbFrom uctcUnitSystem lam ()
    (uctcInlineEnv (uctcVTRCoreWrapper ht α hInj S C dummyHonestFrom idealRevoke dealSecret idealSecret)
      lam st E)

theorem uctc_vtrCoreProb_decide {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dFrom : ℕ) (iRev : Bool) (sD sI : F) (lam : ℕ)
    (st : UctcVTRState F K R Comm n t lam) (b : Bool) :
    uctcVTRCoreProb ht α hInj S C dFrom iRev sD sI lam st (.decide b) = if b then 1 else 0 :=
  rfl

theorem uctc_vtrCoreProb_rand {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dFrom : ℕ) (iRev : Bool) (sD sI : F) (lam : ℕ)
    (st : UctcVTRState F K R Comm n t lam) (m : ℕ) (μ : FinDist (Fin m))
    (f : Fin m → UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)) :
    uctcVTRCoreProb ht α hInj S C dFrom iRev sD sI lam st (.rand m μ f) =
      ∑ i : Fin m, μ.w i * uctcVTRCoreProb ht α hInj S C dFrom iRev sD sI lam st (f i) :=
  rfl

theorem uctc_vtrCoreProb_nonneg {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dFrom : ℕ) (iRev : Bool) (sD sI : F) (lam : ℕ)
    (st : UctcVTRState F K R Comm n t lam)
    (E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)) :
    0 ≤ uctcVTRCoreProb ht α hInj S C dFrom iRev sD sI lam st E :=
  uctc_execProbFrom_nonneg uctcUnitSystem lam _ ()

theorem uctc_vtrCoreProb_le_one {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dFrom : ℕ) (iRev : Bool) (sD sI : F) (lam : ℕ)
    (st : UctcVTRState F K R Comm n t lam)
    (E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)) :
    uctcVTRCoreProb ht α hInj S C dFrom iRev sD sI lam st E ≤ 1 :=
  uctc_execProbFrom_le_one uctcUnitSystem lam _ ()

theorem uctc_vtrCoreProb_init_deal {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dFrom : ℕ) (iRev : Bool) (sD sI : F) (lam : ℕ)
    (cont : UctcVTROut n F K R Comm C lam →
      UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)) :
    uctcVTRCoreProb ht α hInj S C dFrom iRev sD sI lam .init (.query .deal cont) =
      ∑ d : UctcVTRDealRand F K R n t lam,
        (unifDist (UctcVTRDealRand F K R n t lam)).w d *
          uctcVTRCoreProb ht α hInj S C dFrom iRev sD sI lam
            (.dealt d.1 d.2.1 (uctcVTRComms S α C dFrom sD lam d.1 d.2.1 d.2.2))
            (cont (Sum.inl (some (uctcVTRMakeDealView S α C dFrom sD lam d.1 d.2.1 d.2.2)))) := by
  conv_lhs =>
    unfold uctcVTRCoreProb uctcInlineEnv uctcVTRCoreWrapper
    dsimp only [uctcInlineProg, uctcExecProbFrom]
  rw [sum_pushforward_mul (Fintype.equivFin (UctcVTRDealRand F K R n t lam))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(Fintype.equivFin (UctcVTRDealRand F K R n t lam)).symm_apply_apply d]
  rfl

theorem uctc_vtrCoreProb_done_eq {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (d₁ d₂ : ℕ) (i₁ i₂ : Bool) (sD₁ sD₂ sI₁ sI₂ : F) (lam : ℕ) :
    ∀ E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      uctcVTRCoreProb ht α hInj S C d₁ i₁ sD₁ sI₁ lam .done E =
        uctcVTRCoreProb ht α hInj S C d₂ i₂ sD₂ sI₂ lam .done E
  | .decide _ => rfl
  | .rand _ μ f => by
      rw [uctc_vtrCoreProb_rand, uctc_vtrCoreProb_rand]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_vtrCoreProb_done_eq ht α hInj S C d₁ d₂ i₁ i₂ sD₁ sD₂ sI₁ sI₂ lam (f i)]
  | .query .deal cont =>
      uctc_vtrCoreProb_done_eq ht α hInj S C d₁ d₂ i₁ i₂ sD₁ sD₂ sI₁ sI₂ lam (cont (Sum.inl none))
  | .query (.revoke _ _) cont =>
      uctc_vtrCoreProb_done_eq ht α hInj S C d₁ d₂ i₁ i₂ sD₁ sD₂ sI₁ sI₂ lam (cont (Sum.inr none))

theorem uctc_vtrCoreProb_dealt_ideal_indep_coeffs {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (dFrom : ℕ) (sD₁ sD₂ sI : F) (lam : ℕ)
    (k : K lam) (c₁ c₂ : Fin (t - 1) → F) (com : Fin n → Comm lam) :
    ∀ E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      uctcVTRCoreProb ht α hInj S C dFrom true sD₁ sI lam (.dealt k c₁ com) E =
        uctcVTRCoreProb ht α hInj S C dFrom true sD₂ sI lam (.dealt k c₂ com) E
  | .decide _ => rfl
  | .rand _ μ f => by
      rw [uctc_vtrCoreProb_rand, uctc_vtrCoreProb_rand]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_vtrCoreProb_dealt_ideal_indep_coeffs ht α hInj S C dFrom sD₁ sD₂ sI lam k c₁ c₂ com (f i)]
  | .query .deal cont =>
      uctc_vtrCoreProb_dealt_ideal_indep_coeffs ht α hInj S C dFrom sD₁ sD₂ sI lam k c₁ c₂ com (cont (Sum.inl none))
  | .query (.revoke Q sub) cont => by
      have hOut : uctcVTRRevokeOut ht α hInj S C true sD₁ sI lam k c₁ com Q sub =
          uctcVTRRevokeOut ht α hInj S C true sD₂ sI lam k c₂ com Q sub := by
        unfold uctcVTRRevokeOut
        simp only [ite_true]
      show uctcVTRCoreProb ht α hInj S C dFrom true sD₁ sI lam .done
          (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C true sD₁ sI lam k c₁ com Q sub))) =
        uctcVTRCoreProb ht α hInj S C dFrom true sD₂ sI lam .done
          (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C true sD₂ sI lam k c₂ com Q sub)))
      rw [hOut]
      exact uctc_vtrCoreProb_done_eq ht α hInj S C dFrom dFrom true true sD₁ sD₂ sI sI lam _

theorem uctc_vtrCoreProb_dealt_nonideal_indep_honest_comm {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n))
    (d₁ d₂ : ℕ) (s : F) (lam : ℕ)
    (k : K lam) (coeffs : Fin (t - 1) → F) (com₁ com₂ : Fin n → Comm lam)
    (hAgreeC : ∀ i : C, com₁ i.1 = com₂ i.1) :
    ∀ E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      uctcVTRCoreProb ht α hInj S C d₁ false s s lam (.dealt k coeffs com₁) E =
        uctcVTRCoreProb ht α hInj S C d₂ false s s lam (.dealt k coeffs com₂) E
  | .decide _ => rfl
  | .rand _ μ f => by
      rw [uctc_vtrCoreProb_rand, uctc_vtrCoreProb_rand]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uctc_vtrCoreProb_dealt_nonideal_indep_honest_comm ht α hInj S C d₁ d₂ s lam k coeffs com₁ com₂ hAgreeC (f i)]
  | .query .deal cont =>
      uctc_vtrCoreProb_dealt_nonideal_indep_honest_comm ht α hInj S C d₁ d₂ s lam k coeffs com₁ com₂ hAgreeC
        (cont (Sum.inl none))
  | .query (.revoke Q sub) cont => by
      have hOut : uctcVTRRevokeOut ht α hInj S C false s s lam k coeffs com₁ Q sub =
          uctcVTRRevokeOut ht α hInj S C false s s lam k coeffs com₂ Q sub := by
        unfold uctcVTRRevokeOut
        by_cases hGe : t ≤ Q.card
        · rw [if_pos hGe, if_pos hGe]
          have hIff : (∀ i : C, i.1 ∈ Q → S.verify lam k (com₁ i.1) (sub i).1 (sub i).2 = true) ↔
              (∀ i : C, i.1 ∈ Q → S.verify lam k (com₂ i.1) (sub i).1 (sub i).2 = true) :=
            ⟨fun h i hi => by rw [← hAgreeC i]; exact h i hi,
             fun h i hi => by rw [hAgreeC i]; exact h i hi⟩
          by_cases hV : ∀ i : C, i.1 ∈ Q → S.verify lam k (com₁ i.1) (sub i).1 (sub i).2 = true
          · rw [if_pos hV, if_pos (hIff.mp hV)]
          · rw [if_neg hV, if_neg (fun h2 => hV (hIff.mpr h2))]
        · rw [if_neg hGe, if_neg hGe]
      show uctcVTRCoreProb ht α hInj S C d₁ false s s lam .done
          (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C false s s lam k coeffs com₁ Q sub))) =
        uctcVTRCoreProb ht α hInj S C d₂ false s s lam .done
          (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C false s s lam k coeffs com₂ Q sub)))
      rw [hOut]
      exact uctc_vtrCoreProb_done_eq ht α hInj S C d₁ d₂ false false s s s s lam _

/-- Exact equivalence between Hybrid `H₃` and `uctcComposeSystem uctcVTRSim (uctcBrakeIdeal s)`. -/
theorem uctc_vtr_h3_eq_sim_ideal {F : Type} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (s : F) (lam : ℕ) :
    ∀ E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .init E =
        uctcExecProb (uctcComposeSystem (uctcVTRSim (t := t) α S C) (uctcBrakeIdeal n t s)) lam E := by
  have hDone : ∀ (k : K lam) (com : Fin n → Comm lam)
      (E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)),
      uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .done E =
        uctcExecProbFrom (uctcBrakeIdeal n t s) lam (2 : Fin 3)
          (uctcInlineEnv (uctcVTRSim (t := t) α S C) lam (some (k, com)) E) := by
    intro k com E
    induction E with
    | decide _ => rfl
    | rand _ μ _ ih =>
      unfold uctcVTRCoreProb uctcInlineEnv uctcExecProbFrom
      exact Finset.sum_congr rfl fun i _ => congrArg (fun z => μ.w i * z) (ih i)
    | query x cont ih =>
      cases x with
      | deal => exact ih (Sum.inl none)
      | revoke _ _ =>
        show uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .done
            (cont (Sum.inr none)) =
          ∑ y : UctcBrakeOut F, (diracDist (Sum.inr none)).w y * _
        have hSum : ∀ g : UctcBrakeOut F → ℝ,
            ∑ y : UctcBrakeOut F, (diracDist (Sum.inr none)).w y * g y = g (Sum.inr none) := by
          intro g
          unfold diracDist FiniteProb.diracDist
          rw [Finset.sum_eq_single (Sum.inr none)]
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hSum]
        exact ih (Sum.inr none)
  have hDealt : ∀ (k : K lam) (coeffs : Fin (t - 1) → F) (com : Fin n → Comm lam)
      (E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)),
      uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam (.dealt k coeffs com) E =
        uctcExecProbFrom (uctcBrakeIdeal n t s) lam (1 : Fin 3)
          (uctcInlineEnv (uctcVTRSim (t := t) α S C) lam (some (k, com)) E) := by
    intro k coeffs com E
    induction E with
    | decide _ => rfl
    | rand _ μ _ ih =>
      unfold uctcVTRCoreProb uctcInlineEnv uctcExecProbFrom
      exact Finset.sum_congr rfl fun i _ => congrArg (fun z => μ.w i * z) (ih i)
    | query x cont ih =>
      cases x with
      | deal => exact ih (Sum.inl none)
      | revoke Q sub =>
        let ok : Bool := decide (∀ i : C, i.1 ∈ Q → S.verify lam k (com i.1) (sub i).1 (sub i).2 = true)
        have hSumDirac : ∀ (a : UctcBrakeOut F) (g : UctcBrakeOut F → ℝ),
            ∑ y : UctcBrakeOut F, (diracDist a).w y * g y = g a := by
          intro a g
          unfold diracDist FiniteProb.diracDist
          rw [Finset.sum_eq_single a]
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        by_cases hCond : t ≤ Q.card ∧ ∀ i : C, i.1 ∈ Q → S.verify lam k (com i.1) (sub i).1 (sub i).2 = true
        · have hOk : ok = true := decide_eq_true hCond.2
          have hRevOut : uctcVTRRevokeOut ht α hInj S C true 0 s lam k coeffs com Q sub = some s := by
            unfold uctcVTRRevokeOut
            rw [if_pos hCond.1, if_pos hCond.2]
            rfl
          show uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .done
              (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C true 0 s lam k coeffs com Q sub))) =
            ∑ y : UctcBrakeOut F,
              ((uctcBrakeIdeal n t s).outDist lam (1 : Fin 3) (Sum.inr (Q, ok))).w y * _
          have hDist : (uctcBrakeIdeal n t s).outDist lam (1 : Fin 3) (Sum.inr (Q, ok)) = diracDist (Sum.inr (some s)) := by
            unfold uctcBrakeIdeal
            dsimp only
            rw [if_pos ⟨hCond.1, hOk⟩]
          rw [hRevOut, hDist, hSumDirac]
          exact hDone k com (cont (Sum.inr (some s)))
        · have hNotOk : ¬ (t ≤ Q.card ∧ ok = true) := by
            intro ⟨h1, h2⟩
            exact hCond ⟨h1, of_decide_eq_true h2⟩
          have hRevOut : uctcVTRRevokeOut ht α hInj S C true 0 s lam k coeffs com Q sub = none := by
            unfold uctcVTRRevokeOut
            by_cases hGe : t ≤ Q.card
            · rw [if_pos hGe]
              have hNV : ¬ (∀ i : C, i.1 ∈ Q → S.verify lam k (com i.1) (sub i).1 (sub i).2 = true) :=
                fun hv => hCond ⟨hGe, hv⟩
              rw [if_neg hNV]
            · rw [if_neg hGe]
          show uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .done
              (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C true 0 s lam k coeffs com Q sub))) =
            ∑ y : UctcBrakeOut F,
              ((uctcBrakeIdeal n t s).outDist lam (1 : Fin 3) (Sum.inr (Q, ok))).w y * _
          have hDist : (uctcBrakeIdeal n t s).outDist lam (1 : Fin 3) (Sum.inr (Q, ok)) = diracDist (Sum.inr none) := by
            unfold uctcBrakeIdeal
            dsimp only
            rw [if_neg hNotOk]
          rw [hRevOut, hDist, hSumDirac]
          exact hDone k com (cont (Sum.inr none))
  have hInit : ∀ E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .init E =
        uctcExecProbFrom (uctcBrakeIdeal n t s) lam (0 : Fin 3) (uctcInlineEnv (uctcVTRSim (t := t) α S C) lam none E) := by
    intro E
    induction E with
    | decide _ => rfl
    | rand _ μ _ ih =>
      unfold uctcVTRCoreProb uctcInlineEnv uctcExecProbFrom
      exact Finset.sum_congr rfl fun i _ => congrArg (fun z => μ.w i * z) (ih i)
    | query x cont ih =>
      cases x with
      | revoke _ _ => exact ih (Sum.inr none)
      | deal =>
        rw [uctc_vtrCoreProb_init_deal]
        show _ = ∑ y : UctcBrakeOut F, (diracDist (Sum.inl (some ()))).w y * _
        have hSumDirac : ∀ g : UctcBrakeOut F → ℝ,
            ∑ y : UctcBrakeOut F, (diracDist (Sum.inl (some ()))).w y * g y = g (Sum.inl (some ())) := by
          intro g
          unfold diracDist FiniteProb.diracDist
          rw [Finset.sum_eq_single (Sum.inl (some ()))]
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hSumDirac]
        dsimp only [uctcInlineProg, uctcExecProbFrom, uctcVTRSim, uctcBrakeIdeal]
        rw [sum_pushforward_mul (Fintype.equivFin (UctcVTRDealRand F K R n t lam))]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [(Fintype.equivFin (UctcVTRDealRand F K R n t lam)).symm_apply_apply d]
        exact congrArg (fun z => (unifDist (UctcVTRDealRand F K R n t lam)).w d * z)
          (hDealt d.1 d.2.1 (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card 0 lam d.1 d.2.1 d.2.2)
            (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card 0 lam d.1 d.2.1 d.2.2)))))
  intro E
  rw [uctc_execProb_compose_eq_inline]
  exact hInit E

/-- Keyed commitment distribution `commit lam k m` over uniform randomness `unifDist (R lam)`. -/
noncomputable def uctcKeyedCommitDist {K M R Comm : ℕ → Type}
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)] [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K M R Comm) (lam : ℕ) (k : K lam) (m : M lam) : FinDist (Comm lam) :=
  pushforward (S.commit lam k m) (unifDist (R lam))

/-- **Asymptotic Keyed Computational Hiding (`UctcKeyedCompHiding`):**
uniform negligible tolerance `ε_hide` bounding `CompIndist (𝒟_hide lam)` across all keys `k`
and all pairs of committed messages `m₁, m₂`. -/
def UctcKeyedCompHiding {K M R Comm : ℕ → Type}
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)] [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K M R Comm)
    (𝒟_hide : ∀ lam, Set (Comm lam → Bool)) (ε_hide : ℕ → ℝ) : Prop :=
  Negligible ε_hide ∧
  (∀ lam, 0 ≤ ε_hide lam) ∧
  ∀ lam (k : K lam) (m₁ m₂ : M lam),
    CompIndist (𝒟_hide lam) (ε_hide lam)
      (uctcKeyedCommitDist S lam k m₁) (uctcKeyedCommitDist S lam k m₂)

/-- Hiding-reduction admissibility for a `VTR` environment `E`: every single-honest-commitment
upper level set induced by plugging `c : Comm lam` into honest slot `h ∉ C` lies in `𝒟_hide lam`. -/
def UctcVTRHideAdmissible {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (s : F)
    (𝒟_hide : ∀ lam, Set (Comm lam → Bool)) (lam : ℕ) :
    UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam) → Prop
  | .decide _ => True
  | .rand _ _ f => ∀ i, UctcVTRHideAdmissible ht α hInj S C s 𝒟_hide lam (f i)
  | .query (.revoke _ _) cont =>
      UctcVTRHideAdmissible ht α hInj S C s 𝒟_hide lam (cont (Sum.inr none))
  | .query .deal cont =>
      ∀ (r : ℕ) (hr : r < (Cᶜ : Finset (Fin n)).card)
        (k : K lam) (coeffs : Fin (t - 1) → F) (rand : Fin n → R lam) (τ : ℝ),
        let hIdx : Fin n := ((Finset.equivFin (Cᶜ : Finset (Fin n))).symm ⟨r, hr⟩).1
        let baseCom := uctcVTRComms S α C r s lam k coeffs rand
        let baseOpen : C → F × R lam := fun i => (shamirShare α s coeffs i.1, rand i.1)
        let p : Comm lam → ℝ := fun c =>
          uctcVTRCoreProb ht α hInj S C r false s s lam
            (.dealt k coeffs (Function.update baseCom hIdx c))
            (cont (Sum.inl (some (k, Function.update baseCom hIdx c, baseOpen))))
        (fun c => uctcGeBool τ (p c)) ∈ 𝒟_hide lam

/-- **Hybrid Step `H₀ → H₁` (`uctc_vtr_hybrid_h0_h1`):**
Replacing all `n - C.card` honest guardians' share commitments with dummy commitments to `0`
incurs advantage at most `((n - C.card : ℕ) : ℝ) * ε_hide lam`. -/
theorem uctc_vtr_hybrid_h0_h1 {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (s : F)
    {𝒟_hide : ∀ lam, Set (Comm lam → Bool)} {ε_hide : ℕ → ℝ}
    (hHide : UctcKeyedCompHiding S 𝒟_hide ε_hide) (lam : ℕ)
    (E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam))
    (hAdm : UctcVTRHideAdmissible ht α hInj S C s 𝒟_hide lam E) :
    |uctcVTRCoreProb ht α hInj S C 0 false s s lam .init E -
      uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam .init E| ≤
      ((n - C.card : ℕ) : ℝ) * ε_hide lam := by
  have hStepOne : ∀ (r : ℕ) (hr : r < (Cᶜ : Finset (Fin n)).card)
      (E' : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)),
      UctcVTRHideAdmissible ht α hInj S C s 𝒟_hide lam E' →
      |uctcVTRCoreProb ht α hInj S C r false s s lam .init E' -
        uctcVTRCoreProb ht α hInj S C (r + 1) false s s lam .init E'| ≤ ε_hide lam := by
    intro r hr E'
    induction E' with
    | decide _ => intro _; simp [uctc_vtrCoreProb_decide, hHide.2.1 lam]
    | rand _ μ _ ih =>
      intro hA
      rw [uctc_vtrCoreProb_rand, uctc_vtrCoreProb_rand, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      exact abs_weighted_sum_le μ _ fun i => ih i (hA i)
    | query x cont ih =>
      cases x with
      | revoke _ _ => exact fun hA => ih (Sum.inr none) hA
      | deal =>
        intro hA
        rw [uctc_vtrCoreProb_init_deal, uctc_vtrCoreProb_init_deal]
        let eH := Finset.equivFin (Cᶜ : Finset (Fin n))
        let hSub : (Cᶜ : Finset (Fin n)) := eH.symm ⟨r, hr⟩
        let hIdx : Fin n := hSub.1
        have hNotC : hIdx ∉ C := Finset.mem_compl.mp hSub.2
        have hSplitCard : (Fintype.card (UctcVTRDealRand F K R n t lam) : ℝ) =
            (Fintype.card (K lam × (Fin (t - 1) → F)) : ℝ) * (Fintype.card (Fin n → R lam) : ℝ) := by
          have hc : Fintype.card (UctcVTRDealRand F K R n t lam) =
              Fintype.card (K lam × (Fin (t - 1) → F)) * Fintype.card (Fin n → R lam) := by
            unfold UctcVTRDealRand
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, mul_assoc]
          exact_mod_cast hc
        have hSumSplit : ∀ G : K lam → (Fin (t - 1) → F) → (Fin n → R lam) → ℝ,
            ∑ d : UctcVTRDealRand F K R n t lam,
              (unifDist (UctcVTRDealRand F K R n t lam)).w d * G d.1 d.2.1 d.2.2 =
            ∑ kc : K lam × (Fin (t - 1) → F),
              (unifDist (K lam × (Fin (t - 1) → F))).w kc *
                ∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G kc.1 kc.2 rand := by
          intro G
          have hW : ∀ (k : K lam) (coeffs : Fin (t - 1) → F) (rand : Fin n → R lam),
              (unifDist (UctcVTRDealRand F K R n t lam)).w (k, coeffs, rand) =
                (unifDist (K lam × (Fin (t - 1) → F))).w (k, coeffs) *
                  (unifDist (Fin n → R lam)).w rand := by
            intro k coeffs rand
            show (1 : ℝ) / (Fintype.card (UctcVTRDealRand F K R n t lam) : ℝ) =
              ((1 : ℝ) / (Fintype.card (K lam × (Fin (t - 1) → F)) : ℝ)) *
                ((1 : ℝ) / (Fintype.card (Fin n → R lam) : ℝ))
            rw [hSplitCard]; ring
          calc ∑ d : UctcVTRDealRand F K R n t lam,
                (unifDist (UctcVTRDealRand F K R n t lam)).w d * G d.1 d.2.1 d.2.2
              = ∑ k : K lam, ∑ cr : (Fin (t - 1) → F) × (Fin n → R lam),
                  (unifDist (UctcVTRDealRand F K R n t lam)).w (k, cr) * G k cr.1 cr.2 :=
                Fintype.sum_prod_type _
            _ = ∑ k : K lam, ∑ coeffs : Fin (t - 1) → F, ∑ rand : Fin n → R lam,
                  (unifDist (UctcVTRDealRand F K R n t lam)).w (k, coeffs, rand) * G k coeffs rand :=
                Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
            _ = ∑ k : K lam, ∑ coeffs : Fin (t - 1) → F,
                  (unifDist (K lam × (Fin (t - 1) → F))).w (k, coeffs) *
                    ∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G k coeffs rand := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun coeffs _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun rand _ => ?_
                rw [hW k coeffs rand, mul_assoc]
            _ = ∑ kc : K lam × (Fin (t - 1) → F),
                  (unifDist (K lam × (Fin (t - 1) → F))).w kc *
                    ∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G kc.1 kc.2 rand := by
                exact (Fintype.sum_prod_type (fun kc : K lam × (Fin (t - 1) → F) =>
                  (unifDist (K lam × (Fin (t - 1) → F))).w kc *
                    ∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G kc.1 kc.2 rand)).symm
        let G₁ : K lam → (Fin (t - 1) → F) → (Fin n → R lam) → ℝ := fun k coeffs rand =>
          uctcVTRCoreProb ht α hInj S C r false s s lam
            (.dealt k coeffs (uctcVTRComms S α C r s lam k coeffs rand))
            (cont (Sum.inl (some (uctcVTRMakeDealView S α C r s lam k coeffs rand))))
        let G₂ : K lam → (Fin (t - 1) → F) → (Fin n → R lam) → ℝ := fun k coeffs rand =>
          uctcVTRCoreProb ht α hInj S C (r + 1) false s s lam
            (.dealt k coeffs (uctcVTRComms S α C (r + 1) s lam k coeffs rand))
            (cont (Sum.inl (some (uctcVTRMakeDealView S α C (r + 1) s lam k coeffs rand))))
        change |∑ d : UctcVTRDealRand F K R n t lam,
              (unifDist (UctcVTRDealRand F K R n t lam)).w d * G₁ d.1 d.2.1 d.2.2 -
            ∑ d : UctcVTRDealRand F K R n t lam,
              (unifDist (UctcVTRDealRand F K R n t lam)).w d * G₂ d.1 d.2.1 d.2.2| ≤ _
        rw [hSumSplit G₁, hSumSplit G₂, ← Finset.sum_sub_distrib]
        have hSubKc : ∀ kc : K lam × (Fin (t - 1) → F),
            (unifDist (K lam × (Fin (t - 1) → F))).w kc *
              (∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G₁ kc.1 kc.2 rand) -
            (unifDist (K lam × (Fin (t - 1) → F))).w kc *
              (∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G₂ kc.1 kc.2 rand) =
            (unifDist (K lam × (Fin (t - 1) → F))).w kc *
              ((∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G₁ kc.1 kc.2 rand) -
               (∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand * G₂ kc.1 kc.2 rand)) :=
          fun kc => (mul_sub _ _ _).symm
        rw [Finset.sum_congr rfl fun kc _ => hSubKc kc]
        refine abs_weighted_sum_le (unifDist (K lam × (Fin (t - 1) → F))) _ fun kc => ?_
        rcases kc with ⟨k, coeffs⟩
        rw [uctc_sum_unifDist_splitCoord hIdx (G₁ k coeffs),
          uctc_sum_unifDist_splitCoord hIdx (G₂ k coeffs), ← Finset.sum_sub_distrib]
        have hSubRest : ∀ rest : {j : Fin n // j ≠ hIdx} → R lam,
            (unifDist ({j : Fin n // j ≠ hIdx} → R lam)).w rest *
              (∑ rVal : R lam, (unifDist (R lam)).w rVal * G₁ k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest))) -
            (unifDist ({j : Fin n // j ≠ hIdx} → R lam)).w rest *
              (∑ rVal : R lam, (unifDist (R lam)).w rVal * G₂ k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest))) =
            (unifDist ({j : Fin n // j ≠ hIdx} → R lam)).w rest *
              ((∑ rVal : R lam, (unifDist (R lam)).w rVal * G₁ k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest))) -
               (∑ rVal : R lam, (unifDist (R lam)).w rVal * G₂ k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest)))) :=
          fun rest => (mul_sub _ _ _).symm
        rw [Finset.sum_congr rfl fun rest _ => hSubRest rest]
        refine abs_weighted_sum_le (unifDist ({j : Fin n // j ≠ hIdx} → R lam)) _ fun rest => ?_
        let r₀ : R lam := Classical.arbitrary (R lam)
        let rand₀ : Fin n → R lam := (uctcSplitCoordEquiv hIdx).symm (r₀, rest)
        let baseCom := uctcVTRComms S α C r s lam k coeffs rand₀
        let baseOpen : C → F × R lam := fun i => (shamirShare α s coeffs i.1, rand₀ i.1)
        let p : Comm lam → ℝ := fun c =>
          uctcVTRCoreProb ht α hInj S C r false s s lam
            (.dealt k coeffs (Function.update baseCom hIdx c))
            (cont (Sum.inl (some (k, Function.update baseCom hIdx c, baseOpen))))
        have hComEq_r : ∀ rVal : R lam,
            uctcVTRComms S α C r s lam k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest)) =
              Function.update baseCom hIdx (S.commit lam k (shamirShare α s coeffs hIdx) rVal) := by
          intro rVal
          funext j
          by_cases hj : j = hIdx
          · subst hj
            simp only [Function.update_self, uctcVTRComms, uctcSplitCoordEquiv, Equiv.coe_fn_symm_mk,
              ↓reduceDIte]
            have hMsg : uctcVTRCommitMsg α C r s coeffs hIdx = shamirShare α s coeffs hIdx := by
              unfold uctcVTRCommitMsg
              rw [dif_pos hSub.2]
              have hEqR : ((Finset.equivFin (Cᶜ : Finset (Fin n))) ⟨hIdx, hSub.2⟩).val = r := by
                change (eH hSub).val = r
                simp [hSub]
              rw [if_neg (by rw [hEqR]; exact Nat.lt_irrefl r)]
            rw [hMsg]
          · simp only [Function.update_of_ne hj, baseCom, uctcVTRComms, uctcSplitCoordEquiv,
              Equiv.coe_fn_symm_mk, dif_neg hj, rand₀]
        have hComEq_r1 : ∀ rVal : R lam,
            uctcVTRComms S α C (r + 1) s lam k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest)) =
              Function.update baseCom hIdx (S.commit lam k 0 rVal) := by
          intro rVal
          funext j
          by_cases hj : j = hIdx
          · subst hj
            simp only [Function.update_self, uctcVTRComms, uctcSplitCoordEquiv, Equiv.coe_fn_symm_mk,
              ↓reduceDIte]
            have hMsg : uctcVTRCommitMsg α C (r + 1) s coeffs hIdx = 0 := by
              unfold uctcVTRCommitMsg
              rw [dif_pos hSub.2]
              have hEqR : ((Finset.equivFin (Cᶜ : Finset (Fin n))) ⟨hIdx, hSub.2⟩).val = r := by
                change (eH hSub).val = r
                simp [hSub]
              rw [if_pos (by rw [hEqR]; exact Nat.lt_succ_self r)]
            rw [hMsg]
          · simp only [Function.update_of_ne hj, baseCom, uctcVTRComms, uctcSplitCoordEquiv,
              Equiv.coe_fn_symm_mk, dif_neg hj, rand₀]
            congr 1
            unfold uctcVTRCommitMsg
            by_cases hjC : j ∈ (Cᶜ : Finset (Fin n))
            · rw [dif_pos hjC, dif_pos hjC]
              have hNeVal : ((Finset.equivFin (Cᶜ : Finset (Fin n))) ⟨j, hjC⟩).val ≠ r := by
                intro hEqVal
                have hEqFin : eH ⟨j, hjC⟩ = ⟨r, hr⟩ := Fin.ext hEqVal
                have hEqSub : (⟨j, hjC⟩ : (Cᶜ : Finset (Fin n))) = hSub := by
                  simpa [hSub] using congrArg eH.symm hEqFin
                exact hj (congrArg Subtype.val hEqSub)
              by_cases hlt : ((Finset.equivFin (Cᶜ : Finset (Fin n))) ⟨j, hjC⟩).val < r
              · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
              · rw [if_neg (by omega), if_neg hlt]
            · rw [dif_neg hjC, dif_neg hjC]
        have hOpenEq : ∀ rVal : R lam,
            (fun i : C => (shamirShare α s coeffs i.1, ((uctcSplitCoordEquiv hIdx).symm (rVal, rest)) i.1)) =
              baseOpen := by
          intro rVal
          funext i
          have hne : i.1 ≠ hIdx := fun hEq => hNotC (hEq ▸ i.2)
          simp [baseOpen, rand₀, uctcSplitCoordEquiv, hne]
        have hL : ∑ rVal : R lam, (unifDist (R lam)).w rVal *
            uctcVTRCoreProb ht α hInj S C r false s s lam
              (.dealt k coeffs (uctcVTRComms S α C r s lam k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest))))
              (cont (Sum.inl (some (uctcVTRMakeDealView S α C r s lam k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest)))))) =
            ∑ c : Comm lam, (uctcKeyedCommitDist S lam k (shamirShare α s coeffs hIdx)).w c * p c := by
          rw [uctcKeyedCommitDist, sum_pushforward_mul]
          refine Finset.sum_congr rfl fun rVal _ => ?_
          unfold uctcVTRMakeDealView
          rw [hComEq_r rVal, hOpenEq rVal]
        have hR : ∑ rVal : R lam, (unifDist (R lam)).w rVal *
            uctcVTRCoreProb ht α hInj S C (r + 1) false s s lam
              (.dealt k coeffs (uctcVTRComms S α C (r + 1) s lam k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest))))
              (cont (Sum.inl (some (uctcVTRMakeDealView S α C (r + 1) s lam k coeffs ((uctcSplitCoordEquiv hIdx).symm (rVal, rest)))))) =
            ∑ c : Comm lam, (uctcKeyedCommitDist S lam k 0).w c * p c := by
          rw [uctcKeyedCommitDist, sum_pushforward_mul]
          refine Finset.sum_congr rfl fun rVal _ => ?_
          unfold uctcVTRMakeDealView
          rw [hComEq_r1 rVal, hOpenEq rVal]
          congr 1
          exact (uctc_vtrCoreProb_dealt_nonideal_indep_honest_comm ht α hInj S C r (r + 1) s lam k coeffs
            _ _ (fun _ => rfl) _).symm
        rw [hL, hR]
        refine uctc_expect_diff_le_of_compIndist (hHide.2.1 lam)
          (hHide.2.2 lam k (shamirShare α s coeffs hIdx) 0) p
          (fun c => ⟨uctc_vtrCoreProb_nonneg ht α hInj S C r false s s lam _ _,
                     uctc_vtrCoreProb_le_one ht α hInj S C r false s s lam _ _⟩)
          (fun τ => hA r hr k coeffs rand₀ τ)
  have hTele : ∀ m ≤ (Cᶜ : Finset (Fin n)).card,
      |uctcVTRCoreProb ht α hInj S C 0 false s s lam .init E -
        uctcVTRCoreProb ht α hInj S C m false s s lam .init E| ≤ (m : ℝ) * ε_hide lam := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hStepOne m (Nat.lt_of_succ_le hm) E hAdm
      have hCast : ((m + 1 : ℕ) : ℝ) * ε_hide lam = (m : ℝ) * ε_hide lam + ε_hide lam := by
        push_cast; ring
      rw [hCast]
      exact le_trans (abs_sub_le _ _ _) (add_le_add h1 h2)
  have hCardCompl : (Cᶜ : Finset (Fin n)).card = n - C.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [← hCardCompl]
  exact hTele (Cᶜ : Finset (Fin n)).card le_rfl

/-- Probability that an interactive post-deal subtree triggers a binding equivocation at corrupted
guardian `i : C`. -/
noncomputable def uctcVTREquivocProb {F : Type} [Field F] [DecidableEq F] {n t : ℕ}
    {K R Comm : ℕ → Type} (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (s : F) (lam : ℕ)
    (i : C) (k : K lam) (coeffs : Fin (t - 1) → F) (com : Fin n → Comm lam) :
    UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam) → ℝ
  | .decide _ => 0
  | .rand _ μ f => ∑ j, μ.w j * uctcVTREquivocProb S α C s lam i k coeffs com (f j)
  | .query .deal cont => uctcVTREquivocProb S α C s lam i k coeffs com (cont (Sum.inl none))
  | .query (.revoke Q sub) _ =>
      if i.1 ∈ Q ∧ t ≤ Q.card ∧
         S.verify lam k (com i.1) (sub i).1 (sub i).2 = true ∧
         (sub i).1 ≠ shamirShare α s coeffs i.1
      then 1 else 0

theorem uctc_vtrEquivocProb_nonneg {F : Type} [Field F] [DecidableEq F] {n t : ℕ}
    {K R Comm : ℕ → Type} (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (s : F) (lam : ℕ)
    (i : C) (k : K lam) (coeffs : Fin (t - 1) → F) (com : Fin n → Comm lam) :
    ∀ E, 0 ≤ uctcVTREquivocProb S α C s lam i k coeffs com E
  | .decide _ => le_rfl
  | .rand _ μ f =>
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (μ.nonneg j) (uctc_vtrEquivocProb_nonneg S α C s lam i k coeffs com (f j))
  | .query .deal cont =>
      uctc_vtrEquivocProb_nonneg S α C s lam i k coeffs com (cont (Sum.inl none))
  | .query (.revoke _ _) _ => by
      unfold uctcVTREquivocProb
      split_ifs <;> norm_num

/-- Deterministic best equivocation opening extracted from post-deal subtree `T` for corrupted
guardian `i : C` (noncomputably choosing the argmax branch at any `.rand` node). -/
noncomputable def uctcVTRBestOpening {F : Type} [Field F] [DecidableEq F] {n t : ℕ}
    {K R Comm : ℕ → Type} [∀ lam, Nonempty (R lam)] (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (s : F) (lam : ℕ)
    (i : C) (k : K lam) (coeffs : Fin (t - 1) → F) (com : Fin n → Comm lam) :
    UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam) → F × R lam
  | .decide _ => (0, Classical.arbitrary (R lam))
  | .rand m _ f =>
      if hm : 0 < m then
        let jStar : Fin m := (Finset.exists_max_image (Finset.univ : Finset (Fin m))
          (fun j => uctcVTREquivocProb S α C s lam i k coeffs com (f j))
          ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose
        uctcVTRBestOpening S α C s lam i k coeffs com (f jStar)
      else
        (0, Classical.arbitrary (R lam))
  | .query .deal cont => uctcVTRBestOpening S α C s lam i k coeffs com (cont (Sum.inl none))
  | .query (.revoke _ sub) _ => sub i

theorem uctc_vtrEquivocProb_le_bestOpening {F : Type} [Field F] [DecidableEq F] {n t : ℕ}
    {K R Comm : ℕ → Type} [∀ lam, Nonempty (R lam)] (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (s : F) (lam : ℕ)
    (i : C) (k : K lam) (coeffs : Fin (t - 1) → F) (rand : Fin n → R lam) :
    let com := uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand
    ∀ T : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      uctcVTREquivocProb S α C s lam i k coeffs com T ≤
        if S.verify lam k (com i.1) (uctcVTRBestOpening S α C s lam i k coeffs com T).1
            (uctcVTRBestOpening S α C s lam i k coeffs com T).2 = true ∧
           (uctcVTRBestOpening S α C s lam i k coeffs com T).1 ≠ shamirShare α s coeffs i.1
        then 1 else 0 := by
  intro com T
  induction T with
  | decide _ =>
    unfold uctcVTREquivocProb
    split_ifs <;> norm_num
  | rand m μ f ih =>
    unfold uctcVTREquivocProb uctcVTRBestOpening
    by_cases hm : 0 < m
    · rw [dif_pos hm]
      have hSpec := (Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun j => uctcVTREquivocProb S α C s lam i k coeffs com (f j))
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose_spec
      set jStar := (Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun j => uctcVTREquivocProb S α C s lam i k coeffs com (f j))
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩).choose
      calc ∑ j : Fin m, μ.w j * uctcVTREquivocProb S α C s lam i k coeffs com (f j)
          ≤ ∑ j : Fin m, μ.w j * uctcVTREquivocProb S α C s lam i k coeffs com (f jStar) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hSpec.2 j (Finset.mem_univ j)) (μ.nonneg j)
        _ = uctcVTREquivocProb S α C s lam i k coeffs com (f jStar) := by
            rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
        _ ≤ _ := ih jStar
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      split_ifs <;> norm_num
  | query x _ ih =>
    cases x with
    | deal => exact ih (Sum.inl none)
    | revoke Q sub =>
      unfold uctcVTREquivocProb uctcVTRBestOpening
      by_cases h1 : i.1 ∈ Q ∧ t ≤ Q.card ∧
          S.verify lam k (com i.1) (sub i).1 (sub i).2 = true ∧
          (sub i).1 ≠ shamirShare α s coeffs i.1
      · rw [if_pos h1, if_pos ⟨h1.2.2.1, h1.2.2.2⟩]
      · rw [if_neg h1]
        split_ifs <;> norm_num

/-- Extracted deterministic collision finder from post-deal continuation `cont` for corrupted
guardian `i : C` at fixed `(coeffs, rand)`. -/
noncomputable def uctcVTRCollisionFinder {F : Type} [Field F] [DecidableEq F] {n t : ℕ}
    {K R Comm : ℕ → Type} [∀ lam, Nonempty (R lam)] (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (s : F) (lam : ℕ)
    (cont : UctcVTROut n F K R Comm C lam →
      UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam))
    (coeffs : Fin (t - 1) → F) (rand : Fin n → R lam) (i : C) :
    K lam → Comm lam × (F × R lam) × (F × R lam) :=
  fun k =>
    let com := uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand
    let view := uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand
    (com i.1, (shamirShare α s coeffs i.1, rand i.1),
      uctcVTRBestOpening S α C s lam i k coeffs com (cont (Sum.inl (some view))))

/-- Binding-reduction admissibility: every collision finder extracted from a `VTR` environment `E`
belongs to the commitment scheme's finder class `𝒟_bind lam` (trivially satisfied when
`𝒟_bind lam = Set.univ`, e.g., for `parityKeyedCommit`). -/
def UctcVTRBindAdmissible {F : Type} [Field F] [DecidableEq F] {n : ℕ} (t : ℕ)
    {K R Comm : ℕ → Type} [∀ lam, Nonempty (R lam)] (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (s : F)
    (𝒟_bind : ∀ lam, Set (K lam → Comm lam × (F × R lam) × (F × R lam))) (lam : ℕ) :
    UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam) → Prop
  | .decide _ => True
  | .rand _ _ f => ∀ j, UctcVTRBindAdmissible t S α C s 𝒟_bind lam (f j)
  | .query (.revoke _ _) cont => UctcVTRBindAdmissible t S α C s 𝒟_bind lam (cont (Sum.inr none))
  | .query .deal cont =>
      ∀ (coeffs : Fin (t - 1) → F) (rand : Fin n → R lam) (i : C),
        uctcVTRCollisionFinder S α C s lam cont coeffs rand i ∈ 𝒟_bind lam

theorem uctc_vtrBindAdmissible_univ {F : Type} [Field F] [DecidableEq F] {n : ℕ} (t : ℕ)
    {K R Comm : ℕ → Type} [∀ lam, Nonempty (R lam)] (S : KeyedCommit K (fun _ => F) R Comm)
    (α : Fin n → F) (C : Finset (Fin n)) (s : F) (lam : ℕ) :
    ∀ E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      UctcVTRBindAdmissible t S α C s (fun _ => Set.univ) lam E
  | .decide _ => trivial
  | .rand _ _ f => fun j => uctc_vtrBindAdmissible_univ t S α C s lam (f j)
  | .query (.revoke _ _) cont => uctc_vtrBindAdmissible_univ t S α C s lam (cont (Sum.inr none))
  | .query .deal _ => fun _ _ _ => Set.mem_univ _

/-- **Hybrid Step `H₁ → H₂` (`uctc_vtr_hybrid_h1_h2`):**
Switching from real Lagrange reconstruction (`idealRevoke = false`) to ideal brake output
`some s` (`idealRevoke = true`) differs only when some corrupted guardian `i ∈ C` submits a
valid equivocating opening `(m', r')` with `m' ≠ sh i`, incurring advantage at most
`(C.card : ℝ) * ε_bind lam` via `PolyTimeOversight.AsympCompBinding` and
`CryptoClosure.shamir_lagrange_reconstruct`. -/
theorem uctc_vtr_hybrid_h1_h2 {F : Type} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (s : F)
    {𝒟_bind : ∀ lam, Set (K lam → Comm lam × (F × R lam) × (F × R lam))}
    {ε_bind : ℕ → ℝ} (hEpsNN : ∀ lam, 0 ≤ ε_bind lam)
    (hBind : ∀ lam, ∀ A ∈ 𝒟_bind lam, acceptProb (unifDist (K lam)) (collisionFound S lam A) ≤ ε_bind lam)
    (lam : ℕ)
    (E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam))
    (hAdm : UctcVTRBindAdmissible t S α C s 𝒟_bind lam E) :
    |uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam .init E -
      uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam .init E| ≤
      (C.card : ℝ) * ε_bind lam := by
  have hPost : ∀ (k : K lam) (coeffs : Fin (t - 1) → F) (com : Fin n → Comm lam)
      (T : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)),
      |uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam (.dealt k coeffs com) T -
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam (.dealt k coeffs com) T| ≤
        ∑ i : C, uctcVTREquivocProb S α C s lam i k coeffs com T := by
    intro k coeffs com T
    induction T with
    | decide _ =>
      simp [uctc_vtrCoreProb_decide, uctcVTREquivocProb]
    | rand _ μ f ih =>
      rw [uctc_vtrCoreProb_rand, uctc_vtrCoreProb_rand, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      calc |∑ j, μ.w j * (uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam (.dealt k coeffs com) (f j) -
                uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam (.dealt k coeffs com) (f j))|
          ≤ ∑ j, |μ.w j * _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, μ.w j * |uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam (.dealt k coeffs com) (f j) -
                uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam (.dealt k coeffs com) (f j)| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (μ.nonneg j)]
        _ ≤ ∑ j, μ.w j * ∑ i : C, uctcVTREquivocProb S α C s lam i k coeffs com (f j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (μ.nonneg j)
        _ = ∑ i : C, ∑ j, μ.w j * uctcVTREquivocProb S α C s lam i k coeffs com (f j) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
    | query x cont ih =>
      cases x with
      | deal => exact ih (Sum.inl none)
      | revoke Q sub =>
        by_cases hBad : ∃ i : C, i.1 ∈ Q ∧ t ≤ Q.card ∧
            S.verify lam k (com i.1) (sub i).1 (sub i).2 = true ∧
            (sub i).1 ≠ shamirShare α s coeffs i.1
        · obtain ⟨i₀, hi₀⟩ := hBad
          have hLe1 : |uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam
                (.dealt k coeffs com) (.query (.revoke Q sub) cont) -
              uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam
                (.dealt k coeffs com) (.query (.revoke Q sub) cont)| ≤ 1 := by
            have h0a := uctc_vtrCoreProb_nonneg ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam
              (.dealt k coeffs com) (.query (.revoke Q sub) cont)
            have h1a := uctc_vtrCoreProb_le_one ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam
              (.dealt k coeffs com) (.query (.revoke Q sub) cont)
            have h0b := uctc_vtrCoreProb_nonneg ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam
              (.dealt k coeffs com) (.query (.revoke Q sub) cont)
            have h1b := uctc_vtrCoreProb_le_one ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam
              (.dealt k coeffs com) (.query (.revoke Q sub) cont)
            rw [abs_le]
            constructor <;> linarith
          have hGe1 : (1 : ℝ) ≤ ∑ i : C, uctcVTREquivocProb S α C s lam i k coeffs com (.query (.revoke Q sub) cont) := by
            have hSingle := Finset.single_le_sum
              (f := fun i : C => uctcVTREquivocProb S α C s lam i k coeffs com (.query (.revoke Q sub) cont))
              (fun i _ => uctc_vtrEquivocProb_nonneg S α C s lam i k coeffs com _)
              (Finset.mem_univ i₀)
            have hEq1 : uctcVTREquivocProb S α C s lam i₀ k coeffs com (.query (.revoke Q sub) cont) = 1 := by
              unfold uctcVTREquivocProb
              rw [if_pos hi₀]
            linarith
          exact le_trans hLe1 hGe1
        · have hOutEq : uctcVTRRevokeOut ht α hInj S C false s s lam k coeffs com Q sub =
              uctcVTRRevokeOut ht α hInj S C true s s lam k coeffs com Q sub := by
            unfold uctcVTRRevokeOut
            by_cases hGe : t ≤ Q.card
            · rw [if_pos hGe, if_pos hGe]
              by_cases hV : ∀ i : C, i.1 ∈ Q → S.verify lam k (com i.1) (sub i).1 (sub i).2 = true
              · rw [if_pos hV, if_pos hV]
                show uctcReconstruct ht α hInj Q _ = some s
                refine uctc_reconstruct_eq_secret ht α hInj hGe (coeffs := coeffs) fun j hjQ => ?_
                by_cases hjC : j ∈ C
                · rw [dif_pos hjC]
                  by_contra hNe
                  exact hBad ⟨⟨j, hjC⟩, hjQ, hGe, hV ⟨j, hjC⟩ hjQ, hNe⟩
                · rw [dif_neg hjC]
              · rw [if_neg hV, if_neg hV]
            · rw [if_neg hGe, if_neg hGe]
          have hEq : uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam
                (.dealt k coeffs com) (.query (.revoke Q sub) cont) =
              uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam
                (.dealt k coeffs com) (.query (.revoke Q sub) cont) := by
            show uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam .done
                (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C false s s lam k coeffs com Q sub))) =
              uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam .done
                (cont (Sum.inr (uctcVTRRevokeOut ht α hInj S C true s s lam k coeffs com Q sub)))
            rw [hOutEq]
            exact uctc_vtrCoreProb_done_eq ht α hInj S C _ _ false true s s s s lam _
          rw [hEq, sub_self, abs_zero]
          exact Finset.sum_nonneg fun i _ => uctc_vtrEquivocProb_nonneg S α C s lam i k coeffs com _
  induction E with
  | decide _ =>
    simp only [uctc_vtrCoreProb_decide, sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hEpsNN lam)
  | rand _ μ _ ih =>
    rw [uctc_vtrCoreProb_rand, uctc_vtrCoreProb_rand, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact abs_weighted_sum_le μ _ fun j => ih j (hAdm j)
  | query x cont ih =>
    cases x with
    | revoke _ _ => exact ih (Sum.inr none) hAdm
    | deal =>
      rw [uctc_vtrCoreProb_init_deal, uctc_vtrCoreProb_init_deal, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      have hSplit : ∀ G : K lam → (Fin (t - 1) → F) × (Fin n → R lam) → ℝ,
          ∑ d : UctcVTRDealRand F K R n t lam,
            (unifDist (UctcVTRDealRand F K R n t lam)).w d * G d.1 d.2 =
          ∑ cr : (Fin (t - 1) → F) × (Fin n → R lam),
            (unifDist ((Fin (t - 1) → F) × (Fin n → R lam))).w cr *
              ∑ k : K lam, (unifDist (K lam)).w k * G k cr := by
        intro G
        have hc : (Fintype.card (UctcVTRDealRand F K R n t lam) : ℝ) =
            (Fintype.card (K lam) : ℝ) * (Fintype.card ((Fin (t - 1) → F) × (Fin n → R lam)) : ℝ) := by
          have hN : Fintype.card (UctcVTRDealRand F K R n t lam) =
              Fintype.card (K lam) * Fintype.card ((Fin (t - 1) → F) × (Fin n → R lam)) := by
            unfold UctcVTRDealRand
            rw [Fintype.card_prod]
          exact_mod_cast hN
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun cr _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hW : (unifDist (UctcVTRDealRand F K R n t lam)).w (k, cr) =
            (unifDist ((Fin (t - 1) → F) × (Fin n → R lam))).w cr * (unifDist (K lam)).w k := by
          show (1 : ℝ) / (Fintype.card (UctcVTRDealRand F K R n t lam) : ℝ) =
            ((1 : ℝ) / (Fintype.card ((Fin (t - 1) → F) × (Fin n → R lam)) : ℝ)) *
              ((1 : ℝ) / (Fintype.card (K lam) : ℝ))
          rw [hc]; ring
        rw [hW, mul_assoc]
      rw [hSplit (fun k cr =>
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam
          (.dealt k cr.1 (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k cr.1 cr.2))
          (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k cr.1 cr.2)))) -
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam
          (.dealt k cr.1 (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k cr.1 cr.2))
          (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k cr.1 cr.2)))))]
      refine abs_weighted_sum_le (unifDist ((Fin (t - 1) → F) × (Fin n → R lam))) _ fun cr => ?_
      rcases cr with ⟨coeffs, rand⟩
      calc |∑ k : K lam, (unifDist (K lam)).w k * _|
          ≤ ∑ k : K lam, |(unifDist (K lam)).w k * _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : K lam, (unifDist (K lam)).w k *
              |uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card false s s lam
                  (.dealt k coeffs (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand))
                  (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand)))) -
               uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam
                  (.dealt k coeffs (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand))
                  (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand))))| :=
            Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg ((unifDist (K lam)).nonneg k)]
        _ ≤ ∑ k : K lam, (unifDist (K lam)).w k *
              ∑ i : C, uctcVTREquivocProb S α C s lam i k coeffs
                (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand)
                (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand)))) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hPost k coeffs _ _) ((unifDist (K lam)).nonneg k)
        _ = ∑ i : C, ∑ k : K lam, (unifDist (K lam)).w k *
              uctcVTREquivocProb S α C s lam i k coeffs
                (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand)
                (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand)))) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ i : C, acceptProb (unifDist (K lam))
              (collisionFound S lam (uctcVTRCollisionFinder S α C s lam cont coeffs rand i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold acceptProb
            refine Finset.sum_le_sum fun k _ => ?_
            have hStep := uctc_vtrEquivocProb_le_bestOpening S α C s lam i k coeffs rand
              (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand))))
            have hVerTrue : S.verify lam k
                ((uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand) i.1)
                (shamirShare α s coeffs i.1) (rand i.1) = true := by
              unfold uctcVTRComms
              rw [uctc_vtrCommitMsg_all_honest, if_pos i.2]
              exact S.correct lam k (shamirShare α s coeffs i.1) (rand i.1)
            have hCF : ∀ (m' : F) (r' : R lam),
                (if S.verify lam k
                    ((uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand) i.1) m' r' = true ∧
                    m' ≠ shamirShare α s coeffs i.1 then (1 : ℝ) else 0) =
                if (S.verify lam k
                    ((uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand) i.1)
                    (shamirShare α s coeffs i.1) (rand i.1) &&
                  S.verify lam k
                    ((uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand) i.1) m' r' &&
                  !(decide (shamirShare α s coeffs i.1 = m'))) = true
                then 1 else 0 := by
              intro m' r'
              rw [hVerTrue]
              by_cases hV : S.verify lam k
                  ((uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand) i.1) m' r' = true
              · by_cases hNe : m' ≠ shamirShare α s coeffs i.1
                · have hNeSym : ¬ (shamirShare α s coeffs i.1 = m') := fun h => hNe h.symm
                  simp [hV, hNe, hNeSym]
                · have hEqM : shamirShare α s coeffs i.1 = m' := (not_not.mp hNe).symm
                  simp [hV, hEqM]
              · simp [hV]
            calc (unifDist (K lam)).w k * uctcVTREquivocProb S α C s lam i k coeffs _ _
                ≤ (unifDist (K lam)).w k *
                    (if S.verify lam k _ _ _ = true ∧ _ ≠ shamirShare α s coeffs i.1 then 1 else 0) :=
                  mul_le_mul_of_nonneg_left hStep ((unifDist (K lam)).nonneg k)
              _ = if collisionFound S lam (uctcVTRCollisionFinder S α C s lam cont coeffs rand i) k = true
                  then (unifDist (K lam)).w k else 0 := by
                  unfold collisionFound uctcVTRCollisionFinder
                  dsimp only
                  rw [hCF]
                  split_ifs <;> ring
        _ ≤ ∑ _i : C, ε_bind lam :=
            Finset.sum_le_sum fun i _ => hBind lam _ (hAdm coeffs rand i)
        _ = (C.card : ℝ) * ε_bind lam := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

theorem uctc_vtrDealRand_sum_split {F : Type} [Fintype F] [Nonempty F] {n t : ℕ}
    {K R : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    (lam : ℕ) (G : (Fin (t - 1) → F) → K lam → (Fin n → R lam) → ℝ) :
    ∑ d : UctcVTRDealRand F K R n t lam,
      (unifDist (UctcVTRDealRand F K R n t lam)).w d * G d.2.1 d.1 d.2.2 =
    ∑ k : K lam, (unifDist (K lam)).w k *
      ∑ rand : Fin n → R lam, (unifDist (Fin n → R lam)).w rand *
        ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs * G coeffs k rand := by
  have hc : (Fintype.card (UctcVTRDealRand F K R n t lam) : ℝ) =
      (Fintype.card (K lam) : ℝ) *
        ((Fintype.card (Fin (t - 1) → F) : ℝ) * (Fintype.card (Fin n → R lam) : ℝ)) := by
    have hN : Fintype.card (UctcVTRDealRand F K R n t lam) =
        Fintype.card (K lam) * (Fintype.card (Fin (t - 1) → F) * Fintype.card (Fin n → R lam)) := by
      unfold UctcVTRDealRand
      rw [Fintype.card_prod, Fintype.card_prod]
    exact_mod_cast hN
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rand _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun coeffs _ => ?_
  have hW : (unifDist (UctcVTRDealRand F K R n t lam)).w (k, coeffs, rand) =
      (unifDist (K lam)).w k * ((unifDist (Fin n → R lam)).w rand * (unifDist (Fin (t - 1) → F)).w coeffs) := by
    show (1 : ℝ) / (Fintype.card (UctcVTRDealRand F K R n t lam) : ℝ) =
      ((1 : ℝ) / (Fintype.card (K lam) : ℝ)) *
        (((1 : ℝ) / (Fintype.card (Fin n → R lam) : ℝ)) *
          ((1 : ℝ) / (Fintype.card (Fin (t - 1) → F) : ℝ)))
    rw [hc]; ring
  rw [hW]; ring

theorem uctc_shamir_expect_eq {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (α : Fin n → F) (hNz : ∀ i, α i ≠ 0) (C : Finset (Fin n)) (hLt : C.card < t)
    (s : F) (g : (C → F) → ℝ) :
    ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs *
        g (fun i : C => shamirShare α s coeffs i.1) =
      ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs *
        g (fun i : C => shamirShare α 0 coeffs i.1) := by
  have hPriv := (CryptoClosure.shamir_lt_t_privacy_tv_zero (t := t) α hNz C hLt s 0).1
  calc ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs *
          g (fun i : C => shamirShare α s coeffs i.1)
      = ∑ v : C → F, (coalitionShareDist (t := t) α C s).w v * g v :=
        (sum_pushforward_mul _ (unifDist (Fin (t - 1) → F)) g).symm
    _ = ∑ v : C → F, (coalitionShareDist (t := t) α C 0).w v * g v := by rw [hPriv]
    _ = ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs *
          g (fun i : C => shamirShare α 0 coeffs i.1) :=
        sum_pushforward_mul _ (unifDist (Fin (t - 1) → F)) g

/-- **Hybrid Step `H₂ → H₃` (`uctc_vtr_hybrid_h2_h3`):**
For any static corrupted coalition `C` with `C.card < t`, replacing real secret `s` with dummy
secret `0` inside corrupted Shamir shares produces EXACT `0` distinguishing gap via
`CryptoClosure.shamir_lt_t_privacy_tv_zero` (backed by `CryptoClosure.shamirShiftPoly`). -/
theorem uctc_vtr_hybrid_h2_h3 {F : Type} [Field F] [Fintype F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α) (hNz : ∀ i, α i ≠ 0)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (hLt : C.card < t)
    (s : F) (lam : ℕ) :
    ∀ E : UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam),
      uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam .init E =
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .init E := by
  intro E
  induction E with
  | decide _ => rfl
  | rand _ μ _ ih =>
    rw [uctc_vtrCoreProb_rand, uctc_vtrCoreProb_rand]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => μ.w i * z) (ih i)
  | query x cont ih =>
    cases x with
    | revoke _ _ => exact ih (Sum.inr none)
    | deal =>
      rw [uctc_vtrCoreProb_init_deal, uctc_vtrCoreProb_init_deal]
      let H₁ : (Fin (t - 1) → F) → K lam → (Fin n → R lam) → ℝ := fun coeffs k rand =>
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true s s lam
          (.dealt k coeffs (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand))
          (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card s lam k coeffs rand))))
      let H₂ : (Fin (t - 1) → F) → K lam → (Fin n → R lam) → ℝ := fun coeffs k rand =>
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam
          (.dealt k coeffs (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card 0 lam k coeffs rand))
          (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card 0 lam k coeffs rand))))
      change ∑ d : UctcVTRDealRand F K R n t lam,
            (unifDist (UctcVTRDealRand F K R n t lam)).w d * H₁ d.2.1 d.1 d.2.2 =
          ∑ d : UctcVTRDealRand F K R n t lam,
            (unifDist (UctcVTRDealRand F K R n t lam)).w d * H₂ d.2.1 d.1 d.2.2
      rw [uctc_vtrDealRand_sum_split lam H₁, uctc_vtrDealRand_sum_split lam H₂]
      refine Finset.sum_congr rfl fun k _ => congrArg (fun z => (unifDist (K lam)).w k * z) ?_
      refine Finset.sum_congr rfl fun rand _ => congrArg (fun z => (unifDist (Fin n → R lam)).w rand * z) ?_
      let makeCom : (C → F) → (Fin n → Comm lam) := fun v i =>
        if h : i ∈ C then S.commit lam k (v ⟨i, h⟩) (rand i) else S.commit lam k 0 (rand i)
      let g : (C → F) → ℝ := fun v =>
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam
          (.dealt k (fun _ => 0) (makeCom v))
          (cont (Sum.inl (some (k, makeCom v, fun i : C => (v i, rand i.1)))))
      have hComEq : ∀ (sD : F) (coeffs : Fin (t - 1) → F),
          uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card sD lam k coeffs rand =
            makeCom (fun i : C => shamirShare α sD coeffs i.1) := by
        intro sD coeffs
        funext i
        unfold uctcVTRComms
        rw [uctc_vtrCommitMsg_all_honest]
        dsimp only [makeCom]
        by_cases hC : i ∈ C
        · rw [if_pos hC, dif_pos hC]
        · rw [if_neg hC, dif_neg hC]
      have hTerm : ∀ (sD : F) (coeffs : Fin (t - 1) → F),
          uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true sD s lam
            (.dealt k coeffs (uctcVTRComms S α C (Cᶜ : Finset (Fin n)).card sD lam k coeffs rand))
            (cont (Sum.inl (some (uctcVTRMakeDealView S α C (Cᶜ : Finset (Fin n)).card sD lam k coeffs rand)))) =
          g (fun i : C => shamirShare α sD coeffs i.1) := by
        intro sD coeffs
        unfold uctcVTRMakeDealView
        rw [hComEq sD coeffs]
        exact uctc_vtrCoreProb_dealt_ideal_indep_coeffs ht α hInj S C _ sD 0 s lam k coeffs (fun _ => 0) _ _
      have hSum1 :
          ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs * H₁ coeffs k rand =
          ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs *
            g (fun i : C => shamirShare α s coeffs i.1) :=
        Finset.sum_congr rfl fun coeffs _ => congrArg _ (hTerm s coeffs)
      have hSum2 :
          ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs * H₂ coeffs k rand =
          ∑ coeffs : Fin (t - 1) → F, (unifDist (Fin (t - 1) → F)).w coeffs *
            g (fun i : C => shamirShare α 0 coeffs i.1) :=
        Finset.sum_congr rfl fun coeffs _ => congrArg _ (hTerm 0 coeffs)
      rw [hSum1, hSum2]
      exact uctc_shamir_expect_eq α hNz C hLt s g

/-- **Flagship Theorem 6 — Verifiable Threshold Revocation UC-Realizes Ideal Emergency Brake
(`uctc_vtr_uc_realizes_brake_ideal`):**
For any finite field `F`, general `(t, n)` Shamir (`1 ≤ t`, injective nonzero `α`), static corrupted
coalition `C` with `C.card < t`, and keyed commitment scheme `S` satisfying `UctcKeyedCompHiding`
(`ε_hide`) and `PolyTimeOversight.AsympCompBinding` (`ε_bind`), `uctcVTRReal` UC-realizes
`uctcBrakeIdeal` via the secret-free simulator `uctcVTRSim` with explicit 3-step hybrid advantage
bound `≤ ((n - C.card : ℕ) : ℝ) * ε_hide lam + (C.card : ℝ) * ε_bind lam` (`Negligible`). -/
theorem uctc_vtr_uc_realizes_brake_ideal {F : Type} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α) (hNz : ∀ i, α i ≠ 0)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (hLt : C.card < t) (s : F)
    {𝒟_hide : ∀ lam, Set (Comm lam → Bool)} {ε_hide : ℕ → ℝ}
    (hHide : UctcKeyedCompHiding S 𝒟_hide ε_hide)
    {𝒟_bind : ∀ lam, Set (K lam → Comm lam × (F × R lam) × (F × R lam))}
    (hBind : AsympCompBinding K (fun _ => F) R Comm S 𝒟_bind)
    (𝒟_env : ∀ lam, Set (UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)))
    (hHideAdm : ∀ lam, ∀ E ∈ 𝒟_env lam, UctcVTRHideAdmissible ht α hInj S C s 𝒟_hide lam E)
    (hBindAdm : ∀ lam, ∀ E ∈ 𝒟_env lam, UctcVTRBindAdmissible t S α C s 𝒟_bind lam E) :
    ∃ ε_bind : ℕ → ℝ, Negligible ε_bind ∧
      UctcUCRealizes 𝒟_env (uctcVTRReal ht α hInj S C s) (uctcBrakeIdeal n t s) (uctcVTRSim (t := t) α S C) ∧
      ∀ lam, ∀ E ∈ 𝒟_env lam,
        uctcAdv (uctcVTRReal ht α hInj S C s)
          (uctcComposeSystem (uctcVTRSim (t := t) α S C) (uctcBrakeIdeal n t s)) lam E ≤
          ((n - C.card : ℕ) : ℝ) * ε_hide lam + (C.card : ℝ) * ε_bind lam := by
  obtain ⟨ε_raw, hε_raw, hBindRaw⟩ := hBind
  let ε_bind : ℕ → ℝ := fun lam => |ε_raw lam|
  have hε_bind : Negligible ε_bind := by
    intro k
    obtain ⟨N, hN⟩ := hε_raw k
    refine ⟨N, fun lam hlam => ?_⟩
    simpa [ε_bind, abs_abs] using hN lam hlam
  have hBindNN : ∀ lam, 0 ≤ ε_bind lam := fun lam => abs_nonneg _
  have hBindAbs : ∀ lam, ∀ A ∈ 𝒟_bind lam,
      acceptProb (unifDist (K lam)) (collisionFound S lam A) ≤ ε_bind lam :=
    fun lam A hA => le_trans (hBindRaw lam A hA) (le_abs_self _)
  have hBound : ∀ lam, ∀ E ∈ 𝒟_env lam,
      uctcAdv (uctcVTRReal ht α hInj S C s)
        (uctcComposeSystem (uctcVTRSim (t := t) α S C) (uctcBrakeIdeal n t s)) lam E ≤
        ((n - C.card : ℕ) : ℝ) * ε_hide lam + (C.card : ℝ) * ε_bind lam := by
    intro lam E hE
    have hRealEq : uctcExecProb (uctcVTRReal ht α hInj S C s) lam E =
        uctcVTRCoreProb ht α hInj S C 0 false s s lam .init E :=
      uctc_execProb_compose_eq_inline _ uctcUnitSystem lam E
    have hSimEq : uctcExecProb (uctcComposeSystem (uctcVTRSim (t := t) α S C) (uctcBrakeIdeal n t s)) lam E =
        uctcVTRCoreProb ht α hInj S C (Cᶜ : Finset (Fin n)).card true 0 s lam .init E :=
      (uctc_vtr_h3_eq_sim_ideal ht α hInj S C s lam E).symm
    have h01 := uctc_vtr_hybrid_h0_h1 ht α hInj S C s hHide lam E (hHideAdm lam E hE)
    have h12 := uctc_vtr_hybrid_h1_h2 ht α hInj S C s hBindNN hBindAbs lam E (hBindAdm lam E hE)
    have h23 := uctc_vtr_hybrid_h2_h3 ht α hInj hNz S C hLt s lam E
    unfold uctcAdv
    rw [hRealEq, hSimEq, ← h23]
    exact le_trans (abs_sub_le _ _ _) (add_le_add h01 h12)
  have hNegTot : Negligible (fun lam => ((n - C.card : ℕ) : ℝ) * ε_hide lam + (C.card : ℝ) * ε_bind lam) := by
    have h1 : Negligible (fun lam => ((n - C.card : ℕ) : ℝ) * ε_hide lam) := by
      simpa [mul_comm] using negl_mul_polyBounded hHide.1 (polyBounded_const ((n - C.card : ℕ) : ℝ))
    have h2 : Negligible (fun lam => (C.card : ℝ) * ε_bind lam) := by
      simpa [mul_comm] using negl_mul_polyBounded hε_bind (polyBounded_const (C.card : ℝ))
    exact negl_add h1 h2
  exact ⟨ε_bind, hε_bind, ⟨_, hNegTot, hBound⟩, hBound⟩

/-! ### Concrete Zero-Axiom Inhabited Witness (`ZMod 5` `(3, 4)` Shamir + `parityKeyedCommit`) -/

/-- 3-bit injective binary encoding of `ZMod 5` into `Fin 3 → Bool`. -/
def uctcEncodeZMod5 (x : ZMod 5) : Fin 3 → Bool :=
  fun b => Nat.testBit x.val b.val

theorem uctc_encodeZMod5_inj : Function.Injective uctcEncodeZMod5 := by
  intro x y hEq
  fin_cases x <;> fin_cases y <;>
    first
    | rfl
    | (exfalso
       have h0 := congrFun hEq 0
       have h1 := congrFun hEq 1
       have h2 := congrFun hEq 2
       revert h0 h1 h2
       decide)

/-- Bitwise keyed commitment scheme for `ZMod 5` shares built directly from
`PolyTimeOversight.parityKeyedCommit` (`CryptoClosure.parityBoundedCommit`). -/
def uctcZMod5KeyedCommit :
    KeyedCommit (fun _ => Unit) (fun _ => ZMod 5)
      (fun lam => Fin 3 → Fin lam → Bool) (fun lam => Fin 3 → Fin (lam + 1) → Bool) where
  commit lam k m r b := parityKeyedCommit.commit lam k (uctcEncodeZMod5 m b) (r b)
  verify lam k c m r :=
    decide (∀ b : Fin 3, parityKeyedCommit.verify lam k (c b) (uctcEncodeZMod5 m b) (r b) = true)
  correct lam k m r :=
    decide_eq_true (fun b => parityKeyedCommit.correct lam k (uctcEncodeZMod5 m b) (r b))

/-- `uctcZMod5KeyedCommit` is perfectly binding (`AsympCompBinding` against `Set.univ` with bound `0`). -/
theorem uctc_zmod5_keyedCommit_binding :
    AsympCompBinding (fun _ => Unit) (fun _ => ZMod 5)
      (fun lam => Fin 3 → Fin lam → Bool) (fun lam => Fin 3 → Fin (lam + 1) → Bool)
      uctcZMod5KeyedCommit (fun _ => Set.univ) := by
  refine ⟨fun _ => 0, negl_zero, fun lam A _ => ?_⟩
  refine le_of_eq (acceptProb_of_forall_false _ _ fun k => ?_)
  unfold collisionFound
  cases h₁ : uctcZMod5KeyedCommit.verify lam k (A k).1 (A k).2.1.1 (A k).2.1.2 with
  | false => rfl
  | true =>
    cases h₂ : uctcZMod5KeyedCommit.verify lam k (A k).1 (A k).2.2.1 (A k).2.2.2 with
    | false => rfl
    | true =>
      have hv₁ := of_decide_eq_true h₁
      have hv₂ := of_decide_eq_true h₂
      have hEnc : uctcEncodeZMod5 (A k).2.1.1 = uctcEncodeZMod5 (A k).2.2.1 :=
        funext fun b =>
          parityBoundedCommit_perfectBinding lam ((A k).1 b)
            (uctcEncodeZMod5 (A k).2.1.1 b) ((A k).2.1.2 b)
            (uctcEncodeZMod5 (A k).2.2.1 b) ((A k).2.2.2 b) (hv₁ b) (hv₂ b)
      have hEq : (A k).2.1.1 = (A k).2.2.1 := uctc_encodeZMod5_inj hEnc
      simp [decide_eq_true hEq]

/-- `uctcZMod5KeyedCommit` satisfies exact `0`-advantage keyed computational hiding against
`OneSlot (QueryBounded (lam + 1) lam) 3` (reading at most `lam` bits of each bit-commitment). -/
theorem uctc_zmod5_keyedCommit_hiding :
    UctcKeyedCompHiding uctcZMod5KeyedCommit
      (fun lam => OneSlot (QueryBounded (lam + 1) lam) 3) (fun _ => 0) := by
  refine ⟨negl_zero, fun _ => le_rfl, fun lam k m₁ m₂ D hD => ?_⟩
  let hybrid : ℕ → FinDist (Fin 3 → Fin (lam + 1) → Bool) := fun j =>
    pushforward
      (fun (r : Fin 3 → Fin lam → Bool) (b : Fin 3) =>
        (parityBoundedCommit lam).commit
          (if b.val < j then uctcEncodeZMod5 m₂ b else uctcEncodeZMod5 m₁ b) (r b))
      (unifDist (Fin 3 → Fin lam → Bool))
  have hStep : ∀ j (hj : j < 3), distAdv (hybrid j) (hybrid (j + 1)) D ≤ 0 := by
    intro j hj
    let b₀ : Fin 3 := ⟨j, hj⟩
    unfold distAdv
    rw [acceptProb_pushforward, acceptProb_pushforward]
    unfold acceptProb
    have hRew : ∀ (f : (Fin 3 → Fin lam → Bool) → Bool),
        (∑ r : Fin 3 → Fin lam → Bool, if f r = true then (unifDist (Fin 3 → Fin lam → Bool)).w r else 0) =
        ∑ r : Fin 3 → Fin lam → Bool, (unifDist (Fin 3 → Fin lam → Bool)).w r *
          (if f r = true then (1 : ℝ) else 0) :=
      fun f => Finset.sum_congr rfl fun r _ => by cases f r <;> simp
    rw [hRew, hRew, uctc_sum_unifDist_splitCoord b₀, uctc_sum_unifDist_splitCoord b₀,
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine abs_weighted_sum_le (unifDist ({b : Fin 3 // b ≠ b₀} → Fin lam → Bool)) _ fun rest => ?_
    let z : Fin 3 → Fin (lam + 1) → Bool := fun b =>
      if h : b = b₀ then (fun _ => false)
      else (parityBoundedCommit lam).commit
        (if b.val < j then uctcEncodeZMod5 m₂ b else uctcEncodeZMod5 m₁ b) (rest ⟨b, h⟩)
    let D₀ : (Fin (lam + 1) → Bool) → Bool := fun c => D (Function.update z b₀ c)
    have hD₀ : D₀ ∈ QueryBounded (lam + 1) lam := (mem_oneSlot.mp hD) b₀ z
    have hVecL : ∀ rVal : Fin lam → Bool,
        (fun b : Fin 3 => (parityBoundedCommit lam).commit
          (if b.val < j then uctcEncodeZMod5 m₂ b else uctcEncodeZMod5 m₁ b)
          (((uctcSplitCoordEquiv b₀).symm (rVal, rest)) b)) =
        Function.update z b₀ ((parityBoundedCommit lam).commit (uctcEncodeZMod5 m₁ b₀) rVal) := by
      intro rVal
      funext b
      by_cases hb : b = b₀
      · subst hb
        simp [uctcSplitCoordEquiv, b₀]
      · simp [z, hb, uctcSplitCoordEquiv]
    have hVecR : ∀ rVal : Fin lam → Bool,
        (fun b : Fin 3 => (parityBoundedCommit lam).commit
          (if b.val < j + 1 then uctcEncodeZMod5 m₂ b else uctcEncodeZMod5 m₁ b)
          (((uctcSplitCoordEquiv b₀).symm (rVal, rest)) b)) =
        Function.update z b₀ ((parityBoundedCommit lam).commit (uctcEncodeZMod5 m₂ b₀) rVal) := by
      intro rVal
      funext b
      by_cases hb : b = b₀
      · subst hb
        simp [uctcSplitCoordEquiv, b₀]
      · have hne : b.val ≠ j := fun hEq => hb (Fin.ext hEq)
        have hIff : b.val < j + 1 ↔ b.val < j := by omega
        simp only [Function.update_of_ne hb, z, dif_neg hb, uctcSplitCoordEquiv, Equiv.coe_fn_symm_mk]
        by_cases hlt : b.val < j
        · rw [if_pos (hIff.mpr hlt), if_pos hlt]
        · rw [if_neg (fun h => hlt (hIff.mp h)), if_neg hlt]
    have hEqL : (∑ rVal : Fin lam → Bool, (unifDist (Fin lam → Bool)).w rVal *
        (if D (fun b : Fin 3 => (parityBoundedCommit lam).commit
            (if b.val < j then uctcEncodeZMod5 m₂ b else uctcEncodeZMod5 m₁ b)
            (((uctcSplitCoordEquiv b₀).symm (rVal, rest)) b)) = true then (1 : ℝ) else 0)) =
        acceptProb (commitDist (parityBoundedCommit lam) (uctcEncodeZMod5 m₁ b₀)) D₀ := by
      rw [commitDist, acceptProb_pushforward]
      unfold acceptProb
      refine Finset.sum_congr rfl fun rVal _ => ?_
      rw [hVecL rVal]
      dsimp only [Function.comp_apply, D₀]
      split_ifs <;> ring
    have hEqR : (∑ rVal : Fin lam → Bool, (unifDist (Fin lam → Bool)).w rVal *
        (if D (fun b : Fin 3 => (parityBoundedCommit lam).commit
            (if b.val < j + 1 then uctcEncodeZMod5 m₂ b else uctcEncodeZMod5 m₁ b)
            (((uctcSplitCoordEquiv b₀).symm (rVal, rest)) b)) = true then (1 : ℝ) else 0)) =
        acceptProb (commitDist (parityBoundedCommit lam) (uctcEncodeZMod5 m₂ b₀)) D₀ := by
      rw [commitDist, acceptProb_pushforward]
      unfold acceptProb
      refine Finset.sum_congr rfl fun rVal _ => ?_
      rw [hVecR rVal]
      dsimp only [Function.comp_apply, D₀]
      split_ifs <;> ring
    rw [hEqL, hEqR]
    exact (bounded_hiding_and_perfect_binding_coexist lam).2.1
      (uctcEncodeZMod5 m₁ b₀) (uctcEncodeZMod5 m₂ b₀) D₀ hD₀
  have hH0 : hybrid 0 = uctcKeyedCommitDist uctcZMod5KeyedCommit lam k m₁ := by
    dsimp only [hybrid, uctcKeyedCommitDist, uctcZMod5KeyedCommit, parityKeyedCommit]
    exact congrArg (fun f => pushforward f (unifDist (Fin 3 → Fin lam → Bool)))
      (funext fun r => funext fun b => by simp)
  have hH3 : hybrid 3 = uctcKeyedCommitDist uctcZMod5KeyedCommit lam k m₂ := by
    dsimp only [hybrid, uctcKeyedCommitDist, uctcZMod5KeyedCommit, parityKeyedCommit]
    exact congrArg (fun f => pushforward f (unifDist (Fin 3 → Fin lam → Bool)))
      (funext fun r => funext fun b => by simp [b.isLt])
  rw [← hH0, ← hH3]
  have h01 := hStep 0 (by decide)
  have h12 := hStep 1 (by decide)
  have h23 := hStep 2 (by decide)
  have h02 := le_trans (distAdv_triangle (hybrid 0) (hybrid 1) (hybrid 2) D) (add_le_add h01 h12)
  have h03 := le_trans (distAdv_triangle (hybrid 0) (hybrid 2) (hybrid 3) D) (add_le_add h02 h23)
  linarith

/-- Parity of the first `lam` bits (`Fin.castSucc`) of a `(lam + 1)`-bit commitment — genuinely
non-constant and strictly `QueryBounded (lam + 1) lam`. -/
def uctcFirstLamBitsParity (lam : ℕ) (x : Fin (lam + 1) → Bool) : Bool :=
  bitParity (fun j : Fin lam => x j.castSucc)

/-- Concrete non-constant `QueryBounded` interactive `VTR` environment on `(3, 4)` Shamir over
`ZMod 5`: queries `.deal`, probes the first `lam` bits of every guardian's share commitments,
then triggers `.revoke Q corruptOpen` and checks secret recovery against `target`. -/
def uctcVTRProbeAndRevokeEnv (C Q : Finset (Fin 4)) (target : ZMod 5) (lam : ℕ) :
    UctcEnvTree
      (UctcVTRIn 4 (ZMod 5) (fun l => Fin 3 → Fin l → Bool) C lam)
      (UctcVTROut 4 (ZMod 5) (fun _ => Unit) (fun l => Fin 3 → Fin l → Bool)
        (fun l => Fin 3 → Fin (l + 1) → Bool) C lam) :=
  .query .deal (fun out =>
    match out with
    | Sum.inl (some (_, com, corruptOpen)) =>
        let probe : Bool :=
          (List.finRange 4).foldl (fun acc i =>
            xor acc ((List.finRange 3).foldl (fun a b =>
              xor a (uctcFirstLamBitsParity lam (com i b))) false)) false
        .query (.revoke Q corruptOpen) (fun revOut =>
          match revOut with
          | Sum.inr opt => .decide (xor probe (decide (opt = some target)))
          | Sum.inl _ => .decide false)
    | _ => .decide false)

/-- Concrete `(3, 4)` `ZMod 5` + `uctcZMod5KeyedCommit` real `VTR` reactive system. -/
noncomputable def uctcVTRReal34Mod5 (C : Finset (Fin 4)) (s : ZMod 5) :
    UctcReactiveSystem
      (UctcVTRIn 4 (ZMod 5) (fun l => Fin 3 → Fin l → Bool) C)
      (UctcVTROut 4 (ZMod 5) (fun _ => Unit) (fun l => Fin 3 → Fin l → Bool)
        (fun l => Fin 3 → Fin (l + 1) → Bool) C) :=
  letI : Field (ZMod 5) := crcgZMod5Field
  uctcVTRReal (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj uctcZMod5KeyedCommit C s

/-- Concrete `(3, 4)` `ZMod 5` + `uctcZMod5KeyedCommit` secret-free `VTR` simulator. -/
noncomputable def uctcVTRSim34Mod5 (C : Finset (Fin 4)) :
    UctcWrapper
      (UctcVTRIn 4 (ZMod 5) (fun l => Fin 3 → Fin l → Bool) C)
      (UctcVTROut 4 (ZMod 5) (fun _ => Unit) (fun l => Fin 3 → Fin l → Bool)
        (fun l => Fin 3 → Fin (l + 1) → Bool) C)
      (fun _ => UctcBrakeIn 4) (fun _ => UctcBrakeOut (ZMod 5)) :=
  letI : Field (ZMod 5) := crcgZMod5Field
  uctcVTRSim (t := 3) crcgZMod5Points4 uctcZMod5KeyedCommit C

/-- Concrete `OneSlot (QueryBounded (lam + 1) lam) 3`-admissible environment class on `(3, 4)` `ZMod 5`. -/
def uctcVTRQueryBoundedEnvSet (C : Finset (Fin 4)) (s : ZMod 5) (lam : ℕ) :
    Set (UctcEnvTree
      (UctcVTRIn 4 (ZMod 5) (fun l => Fin 3 → Fin l → Bool) C lam)
      (UctcVTROut 4 (ZMod 5) (fun _ => Unit) (fun l => Fin 3 → Fin l → Bool)
        (fun l => Fin 3 → Fin (l + 1) → Bool) C lam)) :=
  letI : Field (ZMod 5) := crcgZMod5Field
  {E | UctcVTRHideAdmissible (t := 3) (by decide) crcgZMod5Points4
    crcg_zmod5Points4_inj uctcZMod5KeyedCommit C s
    (fun l => OneSlot (QueryBounded (l + 1) l) 3) lam E}

/-- **Zero-Axiom Inhabited Witness (`uctc_vtr_inhabited_queryBounded_witness`):**
Concretely instantiates `uctc_vtr_uc_realizes_brake_ideal` with `(3, 4)` Shamir over `ZMod 5`
(`crcgZMod5Field`, `crcgZMod5Points4`) + bitwise `PolyTimeOversight.parityKeyedCommit`
(`CryptoClosure.parityBoundedCommit` / `QueryBounded`), proving non-vacuity on the nonempty
`OneSlot (QueryBounded (lam + 1) lam) 3`-admissible environment class containing the non-constant
probing + revoking environment `uctcVTRProbeAndRevokeEnv`, with exact `0` UC advantage! -/
theorem uctc_vtr_inhabited_queryBounded_witness
    (C Q : Finset (Fin 4)) (hLt : C.card < 3) (s target : ZMod 5) :
    (∀ lam, uctcVTRProbeAndRevokeEnv C Q target lam ∈ uctcVTRQueryBoundedEnvSet C s lam) ∧
    UctcUCRealizes (uctcVTRQueryBoundedEnvSet C s)
      (uctcVTRReal34Mod5 C s)
      (uctcBrakeIdeal 4 3 s)
      (uctcVTRSim34Mod5 C) ∧
    (∀ lam, ∀ E ∈ uctcVTRQueryBoundedEnvSet C s lam,
      uctcAdv (uctcVTRReal34Mod5 C s)
        (uctcComposeSystem (uctcVTRSim34Mod5 C) (uctcBrakeIdeal 4 3 s)) lam E = 0) := by
  letI : Field (ZMod 5) := crcgZMod5Field
  have hMem : ∀ lam, uctcVTRProbeAndRevokeEnv C Q target lam ∈ uctcVTRQueryBoundedEnvSet C s lam := by
    intro lam
    dsimp only [uctcVTRQueryBoundedEnvSet, Set.mem_setOf_eq, UctcVTRHideAdmissible]
    intro r hr k coeffs rand τ
    rw [mem_oneSlot]
    intro b₀ z
    let S_lam : Finset (Fin (lam + 1)) := (Finset.univ : Finset (Fin lam)).image Fin.castSucc
    have hSCard : S_lam.card ≤ lam := by
      calc S_lam.card ≤ (Finset.univ : Finset (Fin lam)).card := Finset.card_image_le
        _ = lam := by simp
    refine ⟨S_lam, hSCard, fun x y hxy => ?_⟩
    have hParEq : uctcFirstLamBitsParity lam x = uctcFirstLamBitsParity lam y := by
      unfold uctcFirstLamBitsParity
      congr 1
      funext j
      exact hxy j.castSucc (Finset.mem_image_of_mem Fin.castSucc (Finset.mem_univ j))
    let hSub := (Finset.equivFin (Cᶜ : Finset (Fin 4))).symm ⟨r, hr⟩
    let hIdx : Fin 4 := hSub.1
    have hNotC : hIdx ∉ C := Finset.mem_compl.mp hSub.2
    let baseCom := uctcVTRComms uctcZMod5KeyedCommit crcgZMod5Points4 C r s lam k coeffs rand
    let baseOpen : C → ZMod 5 × (Fin 3 → Fin lam → Bool) :=
      fun i => (shamirShare (t := 3) crcgZMod5Points4 s coeffs i.1, rand i.1)
    let comX := Function.update baseCom hIdx (Function.update z b₀ x)
    let comY := Function.update baseCom hIdx (Function.update z b₀ y)
    have hAgreeC : ∀ i : C, comX i.1 = comY i.1 := fun i => by
      have hne : i.1 ≠ hIdx := fun hEq => hNotC (hEq ▸ i.2)
      simp [comX, comY, hne]
    have hProbeEq :
        (List.finRange 4).foldl (fun acc i =>
          xor acc ((List.finRange 3).foldl (fun a b =>
            xor a (uctcFirstLamBitsParity lam (comX i b))) false)) false =
        (List.finRange 4).foldl (fun acc i =>
          xor acc ((List.finRange 3).foldl (fun a b =>
            xor a (uctcFirstLamBitsParity lam (comY i b))) false)) false := by
      have hCell : ∀ (i : Fin 4) (b : Fin 3),
          uctcFirstLamBitsParity lam (comX i b) = uctcFirstLamBitsParity lam (comY i b) := by
        intro i b
        by_cases hi : i = hIdx
        · subst hi
          by_cases hb : b = b₀
          · subst hb
            simp [comX, comY, hParEq]
          · simp [comX, comY, hb]
        · simp [comX, comY, hi]
      simp_rw [hCell]
    have hRevEq : uctcVTRRevokeOut (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
        uctcZMod5KeyedCommit C false s s lam k coeffs comX Q baseOpen =
        uctcVTRRevokeOut (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
        uctcZMod5KeyedCommit C false s s lam k coeffs comY Q baseOpen := by
      unfold uctcVTRRevokeOut
      by_cases hGe : 3 ≤ Q.card
      · rw [if_pos hGe, if_pos hGe]
        have hIff : (∀ i : C, i.1 ∈ Q → uctcZMod5KeyedCommit.verify lam k (comX i.1) (baseOpen i).1 (baseOpen i).2 = true) ↔
            (∀ i : C, i.1 ∈ Q → uctcZMod5KeyedCommit.verify lam k (comY i.1) (baseOpen i).1 (baseOpen i).2 = true) :=
          ⟨fun h i hi => by rw [← hAgreeC i]; exact h i hi,
           fun h i hi => by rw [hAgreeC i]; exact h i hi⟩
        by_cases hV : ∀ i : C, i.1 ∈ Q → uctcZMod5KeyedCommit.verify lam k (comX i.1) (baseOpen i).1 (baseOpen i).2 = true
        · rw [if_pos hV, if_pos (hIff.mp hV)]
        · rw [if_neg hV, if_neg (fun h2 => hV (hIff.mpr h2))]
      · rw [if_neg hGe, if_neg hGe]
    have hPEq :
        uctcVTRCoreProb (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
          uctcZMod5KeyedCommit C r false s s lam (.dealt k coeffs comX)
          (.query (.revoke Q baseOpen) (fun revOut =>
            match revOut with
            | Sum.inr opt => .decide (xor ((List.finRange 4).foldl (fun acc i =>
                xor acc ((List.finRange 3).foldl (fun a b =>
                  xor a (uctcFirstLamBitsParity lam (comX i b))) false)) false) (decide (opt = some target)))
            | Sum.inl _ => .decide false)) =
        uctcVTRCoreProb (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
          uctcZMod5KeyedCommit C r false s s lam (.dealt k coeffs comY)
          (.query (.revoke Q baseOpen) (fun revOut =>
            match revOut with
            | Sum.inr opt => .decide (xor ((List.finRange 4).foldl (fun acc i =>
                xor acc ((List.finRange 3).foldl (fun a b =>
                  xor a (uctcFirstLamBitsParity lam (comY i b))) false)) false) (decide (opt = some target)))
            | Sum.inl _ => .decide false)) := by
      show (if xor _ (decide (uctcVTRRevokeOut (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
          uctcZMod5KeyedCommit C false s s lam k coeffs comX Q baseOpen = some target)) then (1 : ℝ) else 0) =
        if xor _ (decide (uctcVTRRevokeOut (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
          uctcZMod5KeyedCommit C false s s lam k coeffs comY Q baseOpen = some target)) then (1 : ℝ) else 0
      rw [hProbeEq, hRevEq]
    dsimp only [uctcVTRProbeAndRevokeEnv]
    exact congrArg (uctcGeBool τ) hPEq
  have hMain := uctc_vtr_uc_realizes_brake_ideal (t := 3) (by decide) crcgZMod5Points4
    crcg_zmod5Points4_inj crcg_zmod5Points4_nz uctcZMod5KeyedCommit C hLt s
    uctc_zmod5_keyedCommit_hiding uctc_zmod5_keyedCommit_binding (uctcVTRQueryBoundedEnvSet C s)
    (fun _ _ hE => hE) (fun lam E _ => uctc_vtrBindAdmissible_univ 3 uctcZMod5KeyedCommit crcgZMod5Points4 C s lam E)
  obtain ⟨_, _, hUC, _⟩ := hMain
  refine ⟨hMem, hUC, fun lam E hE => ?_⟩
  have h01 := uctc_vtr_hybrid_h0_h1 (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
    uctcZMod5KeyedCommit C s uctc_zmod5_keyedCommit_hiding lam E hE
  have h12 := uctc_vtr_hybrid_h1_h2 (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
    uctcZMod5KeyedCommit C s (𝒟_bind := fun _ => Set.univ) (ε_bind := fun _ => 0)
    (fun _ => le_rfl)
    (fun l A _ => le_of_eq (acceptProb_of_forall_false _ _ fun k => by
      unfold collisionFound
      cases h₁ : uctcZMod5KeyedCommit.verify l k (A k).1 (A k).2.1.1 (A k).2.1.2 with
      | false => rfl
      | true =>
        cases h₂ : uctcZMod5KeyedCommit.verify l k (A k).1 (A k).2.2.1 (A k).2.2.2 with
        | false => rfl
        | true =>
          have hv₁ := of_decide_eq_true h₁
          have hv₂ := of_decide_eq_true h₂
          have hEnc : uctcEncodeZMod5 (A k).2.1.1 = uctcEncodeZMod5 (A k).2.2.1 :=
            funext fun b =>
              parityBoundedCommit_perfectBinding l ((A k).1 b)
                (uctcEncodeZMod5 (A k).2.1.1 b) ((A k).2.1.2 b)
                (uctcEncodeZMod5 (A k).2.2.1 b) ((A k).2.2.2 b) (hv₁ b) (hv₂ b)
          simp [decide_eq_true (uctc_encodeZMod5_inj hEnc)]))
    lam E (uctc_vtrBindAdmissible_univ 3 uctcZMod5KeyedCommit crcgZMod5Points4 C s lam E)
  have h23 := uctc_vtr_hybrid_h2_h3 (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
    crcg_zmod5Points4_nz uctcZMod5KeyedCommit C hLt s lam E
  have hRealEq : uctcExecProb
      (uctcVTRReal (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj uctcZMod5KeyedCommit C s) lam E =
      uctcVTRCoreProb (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
        uctcZMod5KeyedCommit C 0 false s s lam .init E :=
    uctc_execProb_compose_eq_inline _ uctcUnitSystem lam E
  have hSimEq : uctcExecProb
      (uctcComposeSystem (uctcVTRSim (t := 3) crcgZMod5Points4 uctcZMod5KeyedCommit C)
        (uctcBrakeIdeal 4 3 s)) lam E =
      uctcVTRCoreProb (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
        uctcZMod5KeyedCommit C (Cᶜ : Finset (Fin 4)).card true 0 s lam .init E :=
    (uctc_vtr_h3_eq_sim_ideal (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
      uctcZMod5KeyedCommit C s lam E).symm
  have hLe0 : uctcAdv
      (uctcVTRReal (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj uctcZMod5KeyedCommit C s)
      (uctcComposeSystem (uctcVTRSim (t := 3) crcgZMod5Points4 uctcZMod5KeyedCommit C)
        (uctcBrakeIdeal 4 3 s)) lam E ≤ 0 := by
    unfold uctcAdv
    rw [hRealEq, hSimEq, ← h23]
    have hTri := abs_sub_le
      (uctcVTRCoreProb (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
        uctcZMod5KeyedCommit C 0 false s s lam .init E)
      (uctcVTRCoreProb (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
        uctcZMod5KeyedCommit C (Cᶜ : Finset (Fin 4)).card false s s lam .init E)
      (uctcVTRCoreProb (t := 3) (by decide) crcgZMod5Points4 crcg_zmod5Points4_inj
        uctcZMod5KeyedCommit C (Cᶜ : Finset (Fin 4)).card true s s lam .init E)
    simp only [mul_zero] at h01 h12
    linarith
  unfold uctcVTRReal34Mod5 uctcVTRSim34Mod5
  exact le_antisymm hLe0 (uctc_adv_nonneg _ _ lam E)

/-! ### Multi-Round Co-Governance Bridge (`CollusionResistantCoGovernance` × `q(lam)`-Round VTR) -/

/-- **Multi-Round UC-Composed Co-Governance Bridge (`uctc_uc_composed_cogov_preserves_viability_and_open_future`):**
Composing `uctcVTRReal` across `q(lam)` rounds (`PolyBounded q`) of dynamic co-governance
`P : CrcgCoGovSpec n t c V F (Fin (t - 1) → F) F` (`3 * c < n`, `c < t ≤ n - c`, `δ ≥ δ*`)
against any corrupted coalition `C` of size `C.card ≤ c`:
1. Keeps cumulative `q(lam)`-round UC distinguishing advantage negligible (`≤ q lam * ((n - C.card) * ε_hide lam + C.card * ε_bind lam)`);
2. Sustains honest co-governance `crcgCoopVec P` in `SelfGenSet (crcgGame P) ⟨c, P.hcPos⟩` with
   an extracted `c`-coalition-strong Public Perfect Equilibrium;
3. Preserves `Becoming.Viability.Kernel` and `ConstructiveSynthesis.ReflectiveCapture.OpenFuture`
   of `CoAlignmentGrandUnification.constitutionalBrakeProcess P.brake` together with `AirGapCut`
   non-sovereignty. -/
theorem uctc_uc_composed_cogov_preserves_viability_and_open_future
    {n t c : ℕ} {V F : Type} [Field F] [Fintype F] [DecidableEq F]
    (P : CrcgCoGovSpec n t c V F (Fin (t - 1) → F) F)
    (hth : crcgDeltaCrit P.bribe P.γ P.skinStake ≤ P.δ)
    (s₀ : CoAlignmentGrandUnification.BrakeGovState)
    (hInit : CoAlignmentGrandUnification.ConstitutionalViable P.brake s₀)
    (α : Fin n → F) (hInj : Function.Injective α) (hNz : ∀ i, α i ≠ 0)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm)
    (C : Finset (Fin n)) (hC : C.card ≤ c) (s : F)
    (q : ℕ → ℕ) (hq : PolyBounded (fun lam => (q lam : ℝ)))
    {𝒟_hide : ∀ lam, Set (Comm lam → Bool)} {ε_hide : ℕ → ℝ}
    (hHide : UctcKeyedCompHiding S 𝒟_hide ε_hide)
    {𝒟_bind : ∀ lam, Set (K lam → Comm lam × (F × R lam) × (F × R lam))}
    (hBind : AsympCompBinding K (fun _ => F) R Comm S 𝒟_bind)
    (𝒟_single : ∀ lam, Set (UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)))
    (𝒟_multi : ∀ lam, Set (UctcEnvTree (Fin (q lam) × UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam)))
    (hHideAdm : ∀ lam, ∀ E ∈ 𝒟_single lam,
      UctcVTRHideAdmissible (Nat.le_trans (by decide : 1 ≤ 2) P.brake.thresholdGeTwo) α hInj S C s 𝒟_hide lam E)
    (hBindAdm : ∀ lam, ∀ E ∈ 𝒟_single lam, UctcVTRBindAdmissible t S α C s 𝒟_bind lam E)
    (hSlot : UctcMultiSlotClosedUnder q
      (uctcVTRReal (Nat.le_trans (by decide : 1 ≤ 2) P.brake.thresholdGeTwo) α hInj S C s)
      (uctcBrakeIdeal n t s) (uctcVTRSim (t := t) α S C) 𝒟_multi 𝒟_single) :
    let ht : 1 ≤ t := Nat.le_trans (by decide : 1 ≤ 2) P.brake.thresholdGeTwo
    (∃ ε_round : ℕ → ℝ, Negligible (fun lam => (q lam : ℝ) * ε_round lam) ∧
      UctcUCRealizes 𝒟_multi
        (uctcMultiSession q (uctcVTRReal ht α hInj S C s))
        (uctcMultiSession q (uctcBrakeIdeal n t s))
        (uctcMultiWrapper q (uctcVTRSim (t := t) α S C)) ∧
      ∀ lam, ∀ E ∈ 𝒟_multi lam,
        uctcAdv (uctcMultiSession q (uctcVTRReal ht α hInj S C s))
          (uctcComposeSystem (uctcMultiWrapper q (uctcVTRSim (t := t) α S C))
            (uctcMultiSession q (uctcBrakeIdeal n t s))) lam E ≤ (q lam : ℝ) * ε_round lam) ∧
    (crcgCoopVec P ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) ⟨c, P.hcPos⟩ ∧
      ∃ (σ : ConstructiveSynthesis.APS.PublicStrategy (crcgGame P))
        (V_val : List Bool → ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound),
        V_val [] = crcgCoopVec P ∧
        ConstructiveSynthesis.APS.IsOnePeriodCoalitionPPE (crcgGame P) ⟨c, P.hcPos⟩ σ V_val) ∧
    (Becoming.Viability.Kernel (CoAlignmentGrandUnification.constitutionalBrakeProcess P.brake)
        (CoAlignmentGrandUnification.ConstitutionalViable P.brake) s₀ ∧
      ConstructiveSynthesis.ReflectiveCapture.OpenFuture
        (CoAlignmentGrandUnification.constitutionalBrakeProcess P.brake)
        CoAlignmentGrandUnification.brakeAgencyTarget s₀) := by
  intro ht
  have hLt : C.card < t := lt_of_le_of_lt hC P.hCap
  obtain ⟨ε_bind, hε_bind, _, hVTRBound⟩ :=
    uctc_vtr_uc_realizes_brake_ideal ht α hInj hNz S C hLt s hHide hBind 𝒟_single hHideAdm hBindAdm
  let ε_round : ℕ → ℝ := fun lam =>
    ((n - C.card : ℕ) : ℝ) * ε_hide lam + (C.card : ℝ) * ε_bind lam
  have hNegRound : Negligible ε_round := by
    have h1 : Negligible (fun lam => ((n - C.card : ℕ) : ℝ) * ε_hide lam) := by
      simpa [mul_comm] using negl_mul_polyBounded hHide.1 (polyBounded_const ((n - C.card : ℕ) : ℝ))
    have h2 : Negligible (fun lam => (C.card : ℝ) * ε_bind lam) := by
      simpa [mul_comm] using negl_mul_polyBounded hε_bind (polyBounded_const (C.card : ℝ))
    exact negl_add h1 h2
  have hNegQ : Negligible (fun lam => (q lam : ℝ) * ε_round lam) := by
    simpa [mul_comm] using negl_mul_polyBounded hNegRound hq
  have hMulti := uctc_multiSession_uc_realizes q hq hNegRound hVTRBound hSlot
  have hCoGov := crcg_skin_in_game_rotating_veto_aps_ppe P hth s₀ hInit
  exact ⟨⟨ε_round, hNegQ, hMulti.1, hMulti.2⟩, hCoGov.1, hCoGov.2.1⟩

/-! ### Failure Wall 6: `|C| ≥ t` Corrupted Quorum Breaks Secret-Free UC Simulation -/

/-- 1-query Lagrange-reconstructing distinguisher environment for any corrupted quorum `t ≤ C.card`,
using `CryptoClosure.shamir_lagrange_reconstruct` directly on corrupted shares from `.deal`. -/
noncomputable def uctcVTRReconstructEnv {F : Type} [Field F] [DecidableEq F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type} (C : Finset (Fin n)) (hGe : t ≤ C.card) (target : F) (lam : ℕ) :
    UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam) :=
  .query .deal (fun out =>
    match out with
    | Sum.inl (some (_, _, corruptOpen)) =>
        let Q' := (CryptoClosure.shamir_lagrange_reconstruct ht α hInj C hGe).choose
        let f : Fin n → F := fun i => if h : i ∈ C then (corruptOpen ⟨i, h⟩).1 else 0
        .decide (decide ((Lagrange.interpolate Q' α f).eval 0 = target))
    | _ => .decide false)

theorem uctc_vtr_reconstructEnv_exec_real {F : Type} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ}
    (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (hGe : t ≤ C.card)
    (s target : F) (lam : ℕ) :
    uctcExecProb (uctcVTRReal ht α hInj S C s) lam (uctcVTRReconstructEnv ht α hInj C hGe target lam) =
      if s = target then 1 else 0 := by
  have hSpec := (CryptoClosure.shamir_lagrange_reconstruct ht α hInj C hGe).choose_spec
  rw [uctcVTRReal, uctc_execProb_compose_eq_inline]
  change uctcVTRCoreProb ht α hInj S C 0 false s s lam .init
    (uctcVTRReconstructEnv ht α hInj C hGe target lam) = _
  rw [uctcVTRReconstructEnv, uctc_vtrCoreProb_init_deal]
  have hEach : ∀ d : UctcVTRDealRand F K R n t lam,
      uctcVTRCoreProb ht α hInj S C 0 false s s lam
        (.dealt d.1 d.2.1 (uctcVTRComms S α C 0 s lam d.1 d.2.1 d.2.2))
        (.decide (decide ((Lagrange.interpolate
          (CryptoClosure.shamir_lagrange_reconstruct ht α hInj C hGe).choose α
          (fun i => if h : i ∈ C then shamirShare α s d.2.1 i else 0)).eval 0 = target))) =
      if s = target then 1 else 0 := by
    intro d
    rw [uctc_vtrCoreProb_decide]
    have hOn : ∀ i ∈ (CryptoClosure.shamir_lagrange_reconstruct ht α hInj C hGe).choose,
        (if h : i ∈ C then shamirShare α s d.2.1 i else 0) = shamirShare α s d.2.1 i :=
      fun i hi => dif_pos (hSpec.1 hi)
    rw [Lagrange.interpolate_eq_of_values_eq_on _ _ hOn, hSpec.2.2 s d.2.1]
    by_cases hst : s = target
    · rw [if_pos hst, decide_eq_true hst, if_pos rfl]
    · rw [if_neg hst, decide_eq_false hst, if_neg (by decide)]
  calc ∑ d : UctcVTRDealRand F K R n t lam,
        (unifDist (UctcVTRDealRand F K R n t lam)).w d * _
      = ∑ d : UctcVTRDealRand F K R n t lam,
        (unifDist (UctcVTRDealRand F K R n t lam)).w d * (if s = target then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun d _ => by
          dsimp only [uctcVTRMakeDealView]
          exact congrArg (fun z => (unifDist (UctcVTRDealRand F K R n t lam)).w d * z) (hEach d)
    _ = if s = target then 1 else 0 := by
        rw [← Finset.sum_mul, (unifDist (UctcVTRDealRand F K R n t lam)).sum_eq_one, one_mul]

/-- **Failure Wall 6 (`uctc_corrupted_quorum_breaks_uc_sim_wall`):**
When `t ≤ C.card`, the 1-query Lagrange reconstructor `E₁ := uctcVTRReconstructEnv ... s₁`:
1. Separates `uctcVTRReal s₁` from `uctcVTRReal s₂` (`s₁ ≠ s₂`) with exact advantage **`1`**;
2. Defeats `uctcVTRSim` on every nonzero secret `s ≠ 0` with exact advantage **`1`** (NOT `< 1`!);
3. Defeats EVERY secret-free simulator `Sim` (whose `.deal`-only execution does not depend on `s`):
   - `adv(s₁) + adv(s₂) ≥ 1`, so NO secret-free simulator achieves advantage `< 1 / 2` simultaneously
     on `s₁` and `s₂`, nor UC-realizes both `uctcBrakeIdeal s₁` and `uctcBrakeIdeal s₂`;
   - Whenever `Sim` outputs deterministic (or `s₁`-avoiding) simulated shares (`execProb ∈ {0, 1}`),
     NO such secret-free simulator achieves advantage `< 1` on both `s₁` and `s₂`! -/
theorem uctc_corrupted_quorum_breaks_uc_sim_wall {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} (ht : 1 ≤ t) (α : Fin n → F) (hInj : Function.Injective α)
    {K R Comm : ℕ → Type}
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (R lam)] [∀ lam, Nonempty (R lam)]
    [∀ lam, Fintype (Comm lam)]
    (S : KeyedCommit K (fun _ => F) R Comm) (C : Finset (Fin n)) (hGe : t ≤ C.card)
    {s₁ s₂ : F} (hNe : s₁ ≠ s₂) :
    let E₁ : ∀ lam, UctcEnvTree (UctcVTRIn n F R C lam) (UctcVTROut n F K R Comm C lam) :=
      uctcVTRReconstructEnv ht α hInj C hGe s₁
    (∀ lam, uctcAdv (uctcVTRReal ht α hInj S C s₁) (uctcVTRReal ht α hInj S C s₂) lam (E₁ lam) = 1) ∧
    (∀ s : F, s ≠ 0 → ∀ lam,
      uctcAdv (uctcVTRReal ht α hInj S C s)
        (uctcComposeSystem (uctcVTRSim (t := t) α S C) (uctcBrakeIdeal n t s)) lam
        (uctcVTRReconstructEnv ht α hInj C hGe s lam) = 1) ∧
    (∀ (Sim : UctcWrapper (UctcVTRIn n F R C) (UctcVTROut n F K R Comm C)
          (fun _ => UctcBrakeIn n) (fun _ => UctcBrakeOut F)),
      (∀ lam,
        uctcExecProb (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) lam (E₁ lam) =
        uctcExecProb (uctcComposeSystem Sim (uctcBrakeIdeal n t s₂)) lam (E₁ lam)) →
      (∀ lam, 1 ≤
        uctcAdv (uctcVTRReal ht α hInj S C s₁) (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) lam (E₁ lam) +
        uctcAdv (uctcVTRReal ht α hInj S C s₂) (uctcComposeSystem Sim (uctcBrakeIdeal n t s₂)) lam (E₁ lam)) ∧
      (∀ lam, (uctcExecProb (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) lam (E₁ lam) = 0 ∨
               uctcExecProb (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) lam (E₁ lam) = 1) →
        ¬ (uctcAdv (uctcVTRReal ht α hInj S C s₁) (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) lam (E₁ lam) < 1 ∧
           uctcAdv (uctcVTRReal ht α hInj S C s₂) (uctcComposeSystem Sim (uctcBrakeIdeal n t s₂)) lam (E₁ lam) < 1)) ∧
      ¬ (UctcUCRealizes (fun lam => {E₁ lam}) (uctcVTRReal ht α hInj S C s₁) (uctcBrakeIdeal n t s₁) Sim ∧
         UctcUCRealizes (fun lam => {E₁ lam}) (uctcVTRReal ht α hInj S C s₂) (uctcBrakeIdeal n t s₂) Sim)) := by
  intro E₁
  have h1 : ∀ lam, uctcExecProb (uctcVTRReal ht α hInj S C s₁) lam (E₁ lam) = 1 := fun lam => by
    rw [uctc_vtr_reconstructEnv_exec_real, if_pos rfl]
  have h2 : ∀ lam, uctcExecProb (uctcVTRReal ht α hInj S C s₂) lam (E₁ lam) = 0 := fun lam => by
    rw [uctc_vtr_reconstructEnv_exec_real, if_neg hNe.symm]
  refine ⟨fun lam => ?_, fun s hs0 lam => ?_, fun Sim hSecFree => ⟨fun lam => ?_, fun lam hDet => ?_, ?_⟩⟩
  · unfold uctcAdv
    rw [h1 lam, h2 lam]
    norm_num
  · have hRealS : uctcExecProb (uctcVTRReal ht α hInj S C s) lam
        (uctcVTRReconstructEnv ht α hInj C hGe s lam) = 1 := by
      rw [uctc_vtr_reconstructEnv_exec_real, if_pos rfl]
    have hSimS : uctcExecProb (uctcComposeSystem (uctcVTRSim (t := t) α S C) (uctcBrakeIdeal n t s)) lam
        (uctcVTRReconstructEnv ht α hInj C hGe s lam) = 0 := by
      rw [← uctc_vtr_h3_eq_sim_ideal ht α hInj S C s lam]
      rw [uctcVTRReconstructEnv, uctc_vtrCoreProb_init_deal]
      have hSpec := (CryptoClosure.shamir_lagrange_reconstruct ht α hInj C hGe).choose_spec
      refine Finset.sum_eq_zero fun d _ => ?_
      dsimp only [uctcVTRMakeDealView]
      rw [uctc_vtrCoreProb_decide]
      have hOn : ∀ i ∈ (CryptoClosure.shamir_lagrange_reconstruct ht α hInj C hGe).choose,
          (if h : i ∈ C then shamirShare α 0 d.2.1 i else 0) = shamirShare α 0 d.2.1 i :=
        fun i hi => dif_pos (hSpec.1 hi)
      rw [Lagrange.interpolate_eq_of_values_eq_on _ _ hOn, hSpec.2.2 0 d.2.1,
        decide_eq_false hs0.symm, if_neg (by decide), mul_zero]
    unfold uctcAdv
    rw [hRealS, hSimS]
    norm_num
  · set p := uctcExecProb (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) lam (E₁ lam)
    unfold uctcAdv
    rw [h1 lam, h2 lam, ← hSecFree lam]
    have hTri : (1 : ℝ) ≤ |1 - p| + |p| := by simpa using abs_sub_le (1 : ℝ) p 0
    have hSym : |0 - p| = |p| := by rw [zero_sub, abs_neg]
    rw [hSym]
    linarith
  · intro ⟨hLt1, hLt2⟩
    unfold uctcAdv at hLt1 hLt2
    rw [h1 lam] at hLt1
    rw [h2 lam, ← hSecFree lam] at hLt2
    rcases hDet with hP0 | hP1
    · rw [hP0] at hLt1; norm_num at hLt1
    · rw [hP1] at hLt2; norm_num at hLt2
  · rintro ⟨⟨ε₁, hε₁, hB₁⟩, ⟨ε₂, hε₂, hB₂⟩⟩
    have hAdd : Negligible (fun lam => ε₁ lam + ε₂ lam) := negl_add hε₁ hε₂
    refine not_negl_of_io_inv_poly (c := 1) (k := 0) one_pos (fun N => ⟨N, le_rfl, ?_⟩) hAdd
    have hb1 := hB₁ N (E₁ N) (Set.mem_singleton _)
    have hb2 := hB₂ N (E₁ N) (Set.mem_singleton _)
    have hSum : (1 : ℝ) ≤
        uctcAdv (uctcVTRReal ht α hInj S C s₁) (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) N (E₁ N) +
        uctcAdv (uctcVTRReal ht α hInj S C s₂) (uctcComposeSystem Sim (uctcBrakeIdeal n t s₂)) N (E₁ N) := by
      unfold uctcAdv
      rw [h1 N, h2 N, ← hSecFree N]
      set pN := uctcExecProb (uctcComposeSystem Sim (uctcBrakeIdeal n t s₁)) N (E₁ N)
      have hTri : (1 : ℝ) ≤ |1 - pN| + |pN| := by simpa using abs_sub_le (1 : ℝ) pN 0
      have hSym : |0 - pN| = |pN| := by rw [zero_sub, abs_neg]
      rw [hSym]
      linarith
    rw [pow_zero, mul_one]
    exact le_trans (by linarith) (le_abs_self _)

/-! ## Section 5: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Finite prefix extractor for multi-round UC session audit logs `tr : ℕ → α`. -/
def uctcPrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => uctcPrefix tr n ++ [tr (n + 1)]

theorem uctc_prefix_agree_of_le {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    uctcPrefix tr₁ T = uctcPrefix tr₂ T := by
  induction T with
  | zero => simp [uctcPrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
    simp only [uctcPrefix]
    rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- **Model–World Boundary (`验 ⊭`, `uctc_finite_prefix_never_certifies_uc_security`):**
Via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: for ANY finite audit horizon `T : ℕ`,
an eternally secure UC session log (`∀ t, tr t = true`) and a delayed-compromise log that matches
through `T` and breaches at `T + 1` share the identical prefix `uctcPrefix T`. Hence every sound
finite-prefix Boolean monitor passes the delayed-compromise log, and no prefix-`Closed` certificate
can be both sound and complete for eternal UC security. -/
theorem uctc_finite_prefix_never_certifies_uc_security (T : ℕ)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr : ℕ → Bool, (∀ t, tr t = true) → refutes (uctcPrefix tr T) = false) :
    let tBreach : ℕ → Bool := fun t => decide (t ≤ T)
    refutes (uctcPrefix tBreach T) = false ∧
    ¬ (∀ t, tBreach t = true) ∧
    ∀ cert : (ℕ → Bool) → Prop,
      Closed (fun a b => uctcPrefix a T = uctcPrefix b T) cert →
      ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true)) := by
  intro tBreach
  let tSecure : ℕ → Bool := fun _ => true
  have hAgree : ∀ t, t ≤ T → tSecure t = tBreach t := fun t ht => by
    simp [tSecure, tBreach, ht]
  have hPre : uctcPrefix tSecure T = uctcPrefix tBreach T := uctc_prefix_agree_of_le T hAgree
  have hYes : ∀ t, tSecure t = true := fun _ => rfl
  have hNo : ¬ (∀ t, tBreach t = true) := by
    intro hAll
    have hAt := hAll (T + 1)
    simp only [tBreach, decide_eq_true_eq] at hAt
    omega
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → Bool) => uctcPrefix tr n)
    T hPre hYes refutes hSound
  refine ⟨hRef, hNo, ?_⟩
  intro cert hClosed
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => uctcPrefix a T = uctcPrefix b T)
    (TailProp := fun tr => ∀ t, tr t = true)
    hPre hYes hNo cert hClosed).2.2

/-- Parameter-independent UC threshold security law (`1 ≤ t`, `t ≤ n`, `c < t`, `3 * c < n`,
polynomial session bound `PolyBounded q`, and negligible hiding/binding tolerances `ε_hide, ε_bind`). -/
def UctcSecurityLaw (n t c : ℕ) (q : ℕ → ℕ) (ε_hide ε_bind : ℕ → ℝ) (_v : Bool) : Prop :=
  1 ≤ t ∧ t ≤ n ∧ c < t ∧ 3 * c < n ∧
  PolyBounded (fun lam => (q lam : ℝ)) ∧
  Negligible ε_hide ∧ Negligible ε_bind

/-- **Is–Ought Boundary (`独 ⊭`, `uctc_uc_security_law_not_entails_unrestricted`):**
UC threshold security laws (`ParamIndep`, `Becoming.EvaluativeIndependence.Independent`) never
entail selecting an external normative commitment (`v = true`) nor `Becoming.Unrestricted sig`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`). -/
theorem uctc_uc_security_law_not_entails_unrestricted :
    let law : (ℕ × ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℝ) × (ℕ → ℝ)) → Bool → Prop :=
      fun d v => UctcSecurityLaw d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2 v
    ParamIndep law ∧
    Becoming.EvaluativeIndependence.Independent law ∧
    ¬ (∀ d v, law d v → v = true) ∧
    ¬ (∀ (d : ℕ × ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℝ) × (ℕ → ℝ)) (sig : Unit → ℕ → Unit → Prop),
      law d true → Becoming.Unrestricted sig) := by
  intro law
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent law := hInd
  have hHolds : law (4, 3, 1, fun lam => lam, fun _ => 0, fun _ => 0) false :=
    ⟨by decide, by decide, by decide, by decide, polyBounded_id, negl_zero, negl_zero⟩
  have hNotTrue : ¬ (∀ d v, law d v → v = true) :=
    Becoming.Kernel.Modal.ParamIndep.cannot_entail hInd hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit
      (ℕ × ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℝ) × (ℕ → ℝ)) :=
    { Law := fun d => law d true
      d := (4, 3, 1, fun lam => lam, fun _ => 0, fun _ => 0)
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hFW fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.UCThresholdCoGovernance
