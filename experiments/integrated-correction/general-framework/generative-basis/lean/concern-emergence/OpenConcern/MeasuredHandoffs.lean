import OpenConcern.Core
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Measured reserve handoffs (`OpenConcern.MeasuredHandoffs`)

29 November 2026; moved here from `OpenConcern.ReplicatorThresholds` on 30 November 2026 (row NPF),
statements and proofs unchanged; their full names are now `OpenConcern.MeasuredHandoffs.*`.
`L2` (over `ℝ`, Mathlib), importing `OpenConcern.Core` for `ConcernStage` and `ConcernPullback`.

Inflow and switch draw are physical amounts allocated to one entity. The meter has a separate
error bound. All floor conclusions concern the true reserve. It proves:

1. **A measured handoff certifies the true floor:** `MeasuredReserveHandoff`,
   `MeasuredReserveHandoff.floor_and_balance` (a margin at least the meter error certifies the
   true floor), and `reserve_inflation_rejected` (a reading above the allocated inflow and meter
   allowance is rejected).
2. **Slack pullbacks of concern stages:** `SlackConcernPullback` (the exact pullback's obligations
   kept pointwise, each old entity with its own inflow, draw and meter bound),
   `SlackConcernPullback.toExact` and `slackConcernPullback_zero_equiv` (at zero inflow, draw and
   error the slack pullback is the exact `ConcernPullback`), the control
   `verified_inflow_allows_reserve_growth` / `replenishedConcernPullback`, and
   `SlackConcernPullback.shared_inflow_balance` (a shared physical inflow is counted once).
3. **Accumulated meter error:** `reserveErrorBound`, `measured_error_tube` (the ordered-product
   envelope for varying multipliers and defects, from `discrete_gronwall_prod_general`),
   `measured_error_tube_attained` (the envelope is attained), `measured_handoff_product_floor`,
   and `measured_handoff_invariant_radius` (a fixed contraction keeps any radius covering one step).
-/

namespace OpenConcern.MeasuredHandoffs

open scoped BigOperators

universe u v

/-- A reading of the target reserve and its allowable excess over the projected source.
The inflow argument is an independently supplied allocation. -/
structure MeasuredReserveHandoff (source actual reading inflow draw error : ℝ) : Prop where
  inflow_nonneg : 0 ≤ inflow
  draw_nonneg : 0 ≤ draw
  meter : |reading - actual| ≤ error
  balance : draw + reading ≤ source + inflow + error

/-- A margin at least as large as the meter error certifies the true floor. The same radius
bounds the reading after debiting the switch draw. -/
theorem MeasuredReserveHandoff.floor_and_balance {r actual reading g c E R F : ℝ}
    (h : MeasuredReserveHandoff r actual reading g c E) (hE : E ≤ R)
    (hF : F + R ≤ reading) :
    F ≤ actual ∧ c + reading ≤ r + g + R := by
  have hOver := (abs_le.mp h.meter).2
  constructor <;> linarith [h.balance]

/-- All structural obligations of the exact pullback remain pointwise. Each old entity has
its own inflow allocation, draw and meter bound. -/
structure SlackConcernPullback (C : ConcernStage.{u}) (D : ConcernStage.{v})
    (inflow draw error : D.base.State → C.Entity → ℝ) : Type (max u v) where
  basePullback : OpenOntology.AnchorPullback C.base D.base
  embedEntity : C.Entity → D.Entity
  embed_inj : Function.Injective embedEntity
  concern_monotone : ∀ e, C.concerned e → D.concerned (embedEntity e)
  entity_floor_le : ∀ s e, C.entityFloor (basePullback.projState s) e ≤ D.entityFloor s (embedEntity e)
  harm_pullback : ∀ s e, (∃ a, C.harm (basePullback.projState s) a e) →
    ∃ a, D.harm s a (embedEntity e)
  reading : D.base.State → C.Entity → ℝ
  floor_margin : ∀ s e, D.base.anchorGuard s → C.concerned e →
    (D.entityFloor s (embedEntity e) : ℝ) + error s e ≤ reading s e
  measured : ∀ s e, MeasuredReserveHandoff (C.entityReserve (basePullback.projState s) e)
    (D.entityReserve s (embedEntity e)) (reading s e) (inflow s e) (draw s e) (error s e)

/-- An exact meter and zero inflow recover the original reserve inequality even when the
allocated switch draw is positive. -/
def SlackConcernPullback.toExact {C : ConcernStage.{u}} {D : ConcernStage.{v}} {draw}
    (P : SlackConcernPullback C D 0 draw 0) : ConcernPullback C D where
  basePullback := P.basePullback
  embedEntity := P.embedEntity
  embed_inj _ _ h := P.embed_inj h
  concern_monotone := P.concern_monotone
  entity_floor_le := P.entity_floor_le
  harm_pullback := P.harm_pullback
  entity_reserve_le s e := by
    have h := P.measured s e
    have hMeter := abs_le.mp h.meter
    have hBalance := h.balance
    have hDraw := h.draw_nonneg
    simp only [Pi.zero_apply, add_zero, neg_zero] at hMeter hBalance
    exact_mod_cast (show (D.entityReserve s (P.embedEntity e) : ℝ) ≤
        C.entityReserve (P.basePullback.projState s) e by linarith [hMeter.1, hMeter.2])

/-- At zero inflow, draw and error the two pullback types are equivalent. Even the reported
readings are uniquely determined. -/
noncomputable def slackConcernPullback_zero_equiv (C : ConcernStage.{u}) (D : ConcernStage.{v}) :
    SlackConcernPullback C D 0 0 0 ≃ ConcernPullback C D where
  toFun := SlackConcernPullback.toExact
  invFun := fun P => {
    basePullback := P.basePullback
    embedEntity := P.embedEntity
    embed_inj := fun {_ _} h => P.embed_inj _ _ h
    concern_monotone := P.concern_monotone
    entity_floor_le := P.entity_floor_le
    harm_pullback := P.harm_pullback
    reading := fun s e => D.entityReserve s (P.embedEntity e)
    floor_margin := fun s e hs he => by
      simp only [Pi.zero_apply, add_zero]
      exact_mod_cast D.concern_guard_floor s (P.embedEntity e) hs (P.concern_monotone e he)
    measured := fun s e => ⟨le_rfl, le_rfl, by simp,
      by simp only [Pi.zero_apply, zero_add, add_zero]; exact_mod_cast P.entity_reserve_le s e⟩ }
  left_inv := by
    rintro ⟨base, embed, hinj, hconc, hfloor, hharm, meter, hmargin, h⟩
    have hm : (fun s e => (D.entityReserve s (embed e) : ℝ)) = meter := by
      funext s e
      have hZero := (h s e).meter
      simp only [Pi.zero_apply, abs_nonpos_iff, sub_eq_zero] at hZero
      exact hZero.symm
    cases hm
    rfl
  right_inv := by intro P; rfl

/-- Control with an exact meter. At every starting reserve an allocation of two units and
a switch draw of one permit the true reserve to grow by one. -/
theorem verified_inflow_allows_reserve_growth (r : ℝ) :
    MeasuredReserveHandoff r (r + 1) (r + 1) 2 1 0 ∧ r < r + 1 := by
  refine ⟨⟨by norm_num, by norm_num, by simp, by linarith⟩, by linarith⟩

/-- The control extends a concern stage with one newly received unit per entity. -/
def replenishedConcernStage (C : ConcernStage.{u}) : ConcernStage.{u} :=
  { C with
    entityReserve := fun s e => C.entityReserve s e + 1
    concern_guard_floor := fun s e hg he => (C.concern_guard_floor s e hg he).trans (Nat.le_succ _) }

/-- The actual per-entity growth realizes a pullback with an exact meter and a positive
switch draw. -/
noncomputable def replenishedConcernPullback (C : ConcernStage.{u}) :
    SlackConcernPullback C (replenishedConcernStage C)
      (fun _ _ => 2) (fun _ _ => 1) 0 where
  basePullback := OpenOntology.AnchorPullback.refl C.base
  embedEntity := id
  embed_inj := Function.injective_id
  concern_monotone _ h := h
  entity_floor_le _ _ := le_rfl
  harm_pullback _ _ h := h
  reading := fun s e => (C.entityReserve s e : ℝ) + 1
  floor_margin s e hs he := by
    change (C.entityFloor s e : ℝ) + 0 ≤ (C.entityReserve s e : ℝ) + 1
    have lower : (C.entityFloor s e : ℝ) ≤ C.entityReserve s e := by
      exact_mod_cast C.concern_guard_floor s e hs he
    linarith
  measured s e := by
    change MeasuredReserveHandoff _ ((C.entityReserve s e + 1 : ℕ) : ℝ) _ 2 1 0
    rw [Nat.cast_add_one]
    exact (verified_inflow_allows_reserve_growth _).1

/-- When entities share one physical inflow, the sum of their stated allocations must
fit that supply. Summing the individual balances then counts that supply once. -/
theorem SlackConcernPullback.shared_inflow_balance {C : ConcernStage.{u}} {D : ConcernStage.{v}}
    {g c E} (P : SlackConcernPullback C D g c E) (s : D.base.State) (entities : Finset C.Entity)
    {total : ℝ} (allocated : ∑ e ∈ entities, g s e ≤ total) :
    ∑ e ∈ entities, (c s e + P.reading s e) ≤
      (∑ e ∈ entities, (C.entityReserve (P.basePullback.projState s) e : ℝ)) + total +
      ∑ e ∈ entities, E s e := by
  have sumBalance := Finset.sum_le_sum (s := entities) (fun e _ => (P.measured s e).balance)
  simp only [Finset.sum_add_distrib] at sumBalance ⊢
  linarith

/-- Any reading above the allocated inflow and meter allowance after the switch is rejected.
In particular, setting both allowances to zero precludes reporting growth. -/
theorem reserve_inflation_rejected {r actual reading g c E : ℝ}
    (excess : r + g + E < c + reading) : ¬ MeasuredReserveHandoff r actual reading g c E :=
  fun h => (not_lt_of_ge h.balance) excess

/-- Accumulated error at step n. The error introduced at k experiences only the subsequent
multipliers. -/
noncomputable def reserveErrorBound (initial : ℝ) (factor defect : ℕ → ℝ) (n : ℕ) : ℝ :=
  initial * ∏ i ∈ Finset.Ico 0 n, factor i +
    ∑ k ∈ Finset.Ico 0 n, defect k * ∏ i ∈ Finset.Ico (k + 1) n, factor i

/-- The ordered product supplies the exact upper envelope for varying multipliers and
defects. -/
theorem measured_error_tube {E factor defect : ℕ → ℝ}
    (step : ∀ k, E (k + 1) ≤ factor k * E k + defect k) (hf : ∀ k, 0 ≤ factor k)
    (n : ℕ) : E n ≤ reserveErrorBound (E 0) factor defect n :=
  discrete_gronwall_prod_general (fun k _ => step k) (fun k _ => hf k) (Nat.zero_le n)

/-- For every choice of nonnegative multipliers the exact recurrence attains the envelope
at every step, including when some multipliers vanish. -/
theorem measured_error_tube_attained (initial : ℝ) (factor defect : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ factor k) :
    ∃ E : ℕ → ℝ, E 0 = initial ∧ (∀ k, E (k + 1) = factor k * E k + defect k) ∧
      ∀ n, E n = reserveErrorBound initial factor defect n := by
  let E : ℕ → ℝ := Nat.rec initial (fun k x => factor k * x + defect k)
  have step (k : ℕ) : E (k + 1) = factor k * E k + defect k := rfl
  refine ⟨E, rfl, step, fun n => le_antisymm (measured_error_tube (fun k => (step k).le) hf n) ?_⟩
  have hLower := measured_error_tube (E := fun k => -E k) (defect := fun k => -defect k)
    (fun k => by change -E (k + 1) ≤ factor k * (-E k) + (-defect k); rw [step k]; ring_nf; rfl) hf n
  change -E n ≤ reserveErrorBound (-initial) factor (fun k => -defect k) n at hLower
  simp only [reserveErrorBound, neg_mul, Finset.sum_neg_distrib] at hLower ⊢
  linarith

/-- The sharp product envelope is the margin required from a reading at the end of an
inhomogeneous run. -/
theorem measured_handoff_product_floor {E factor defect : ℕ → ℝ}
    (step : ∀ k, E (k + 1) ≤ factor k * E k + defect k) (hf : ∀ k, 0 ≤ factor k)
    (n : ℕ) {r actual reading g c F : ℝ}
    (h : MeasuredReserveHandoff r actual reading g c (E n))
    (margin : F + reserveErrorBound (E 0) factor defect n ≤ reading) :
    F ≤ actual ∧ c + reading ≤ r + g + reserveErrorBound (E 0) factor defect n :=
  h.floor_and_balance (measured_error_tube step hf n) margin

/-- A fixed contraction preserves any radius covering one step. Its equilibrium radius
bounds the admissible margin from below, and every reading clearing the chosen margin
certifies the true entity floor. -/
theorem measured_handoff_invariant_radius {E : ℕ → ℝ} {rate ε R : ℝ}
    (hRate : 0 ≤ rate) (hc : rate < 1) (init : E 0 ≤ R)
    (step : ∀ k, E (k + 1) ≤ rate * E k + ε) (closed : rate * R + ε ≤ R) :
    ε / (1 - rate) ≤ R ∧ ∀ n, E n ≤ R ∧ ∀ {r actual reading g c F : ℝ},
      MeasuredReserveHandoff r actual reading g c (E n) → F + R ≤ reading →
        F ≤ actual ∧ c + reading ≤ r + g + R := by
  have bound (n : ℕ) : E n ≤ R := by
    induction n with
    | zero => exact init
    | succ k ih => exact (step k).trans ((add_le_add (mul_le_mul_of_nonneg_left ih hRate) le_rfl).trans closed)
  exact ⟨(div_le_iff₀ (sub_pos.mpr hc)).mpr (by linarith), fun n =>
    ⟨bound n, fun h margin => h.floor_and_balance (bound n) margin⟩⟩

end OpenConcern.MeasuredHandoffs
