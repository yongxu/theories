import Becoming.SharedCodes
import Becoming.FrontierWorlds
import Becoming.RevisionRoutes
import Becoming.EvaluativeIndependence
import GenerativeViability.Core

/-!
# Non-Possessive Support (`GenerativeViability.NonPossessiveSupport`)

28 November 2026 on branch `feat/love-field-frontier-20261128`.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` only),
strictly zero axioms (`#print axioms` empty on every declaration), zero `sorry`/`admit`,
and zero `MARKET_WORDS` in declaration names.

Proves six groups of L1 theorems on support between floored reserves (opened from the text
《我想象中的爱场》 that Ren shared on 28 November 2026, and read with Laozi 51),
bridging `Becoming.Frame`, `Becoming.Viability`, `Becoming.OpenComposition`,
`Becoming.HandoffOptionEntry`, `Becoming.SharedCodes`, `Becoming.FrontierWorlds`,
`Becoming.RevisionRoutes`, `Becoming.EvaluativeIndependence`, and `GenerativeViability.Core`.
`NonPossessive` is defined in group 2; groups 1, 3, 4 and 5 are its companions (not martyring
oneself, not defining the other, not being indispensable, and the shared gate), and group 6 is
the evaluative firewall:

1. **Two-Sided Care Cone, Anti-Martyrdom Wall & Coalition Load-Sharing:**
   - `martyrdom_overgiving_crashes_giver_and_dependent`: giving above own net renewal surplus
     (`renewA < drawA + give`) breaches giver's floor in finite steps, triggering burnout and
     subsequent collapse of an unrecovered dependent (`renewB < drawB`).
   - `duty_cycle_care_cone_viable_and_rescues`: rest-interleaved giving (period `P ≥ 1`) keeps
     both giver and receiver inside `Viability.Kernel` forever whenever `P * dB ≤ give ≤ P * sA`
     and initial headroom holds—strictly rescuing cases where continuous giving crashes.
   - `solo_carer_deficit_impossibility_and_coalition_rescue`: when receiver deficit strictly
     exceeds solo giver surplus (`sA < dB`), no duty-cycle period `P ≥ 1` and gift `give` can
     sustain both solo, whereas an `m`-carer coalition (`dB ≤ m * sA`) certifies joint viability.

2. **Possession Is Unseen While Coupled (Exit-Viability Fibre Split):**
   - `possessive_vs_enabling_coupled_reserve_fiber_split`: possessive coupling (dependence,
     `soloRenewPoss < drawB`) and enabling coupling (building `drawB ≤ soloRenewEnab` within `K`
     steps) share, by construction, one coupled reserve orbit, at or above `floorB` at every
     step, yet yield opposite fates upon unilateral exit (`Viability.Kernel` forever vs.
     finite-time collapse). With `Possessive` (kept at the floor at every tick while coupled, below
     it after some exit) and `NonPossessive` (kept while coupled and after every exit), the first
     mode is possessive, the second non-possessive, and no certificate that respects coupled-reserve
     agreement is sound and complete for `Possessive` (`Becoming.agree_refutes_factorizing_cert`).
   - `openInterface_preserves_internal_autonomy`: joins `OpenComposition.OpenComponent.hide` so
     partners compose through voluntary boundary ports without direct write-access to interiors.

3. **Non-Definition & Anti-Homogenization:**
   - `assimilation_collapses_while_plurality_survives`: forcing another onto one's own code/ontology
     erases every merged distinction (`SharedCodes.impose_loses_iff`, `outside_needed`), gives zero
     joint fiber gain while strictly raising burden (`redundant_witness_worsens_burden`), and
     breaches floor on complementary regimes, whereas preserving distinct ontologies certifies
     viability (`complementary_xor_strict_gain_witness`) and floor-only revocable gating retains
     full option space (`HandoffOptionEntry.static_quota_triples_le_1331` vs `5456`).
   - `plural_mixed_preferences_coexist_viably`: two agents holding genuinely opposed strict orders
     over mixed courses still coexist inside a shared viable pool without forced scalar consensus.

4. **Non-Indispensability & Self-Effacing Handoff:**
   - `indispensability_trap_vs_self_effacing_handoff`: a sole indispensable carer creates
     single-point-of-failure collapse upon interruption and goal-content-integrity resistance when
     valuing own continued control (`RevisionRoutes.above_of_value_exceeds`), whereas capacity
     transfer / succession (`FrontierWorlds.served_of_handover`) keeps the dependent in
     `Viability.Kernel` after departure and makes stepping back strictly undefeated when own-control
     value is zero (`RevisionRoutes.maximal_of_no_value`).

5. **Vulnerability-Tolerant Symmetric Field Gate (`careFieldGate`):**
   - `strictNonDrainGate_excludes_vulnerable_member`: proves `Core.strictNonDrainGate` rejects a
     temporarily vulnerable/exhausted member (`c < d`) even inside abundant collective surplus.
   - `unguarded_field_predator_drain_wall`: an unguarded field collapses under predation and selects
     out unreturned care outlay (`EvaluativeIndependence.unbacked_support_below_narrow`).
   - `symmetric_careFieldGate_admits_vulnerability_and_blocks_predation`: defines `careFieldGate`
     admitting bounded vulnerability (`d ≤ c + vulnCap`, `dBase + vulnCap ≤ Y`) inside `Viability.Kernel`
     while symmetrically rejecting healthy extractive predation (`c < d`) regardless of actor rank,
     rejecting over-allowance draws, and stabilizing wide non-possessive carers under mediated
     complementarity return (`EvaluativeIndependence.feedback_support_exceeds_narrow`).

6. **Universal Metaethical Firewall (`nonPossessiveSupport_evaluative_firewall`):**
   - `careKeepsFloorsOnlyEnablingSurvivesExit_witness` & `nonPossessiveSupport_evaluative_firewall`: the
     conjunction `CareKeepsFloorsOnlyEnablingSurvivesExit` holds at `witnessNonPossessiveSupportParams` and
     entails neither `Unrestricted` concern, `NonWindowMyopic` weights, `BothSupported`
     preference, nor stochastic risk attitude (`not_entails`); the ethics stays an open offer,
     not a theorem.
-/

namespace GenerativeViability

open Becoming
open Generative
open Becoming.EndogenousHeadroomDP

/-! ## 0. Zero-Axiom Natural Arithmetic Helpers -/

theorem lf_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  rw [Nat.add_comm a b]
  exact Naturals.add_sub_cancel_left b a

theorem lf_add_sub_of_le {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  obtain ⟨k, hk⟩ := le_dest h
  rw [hk, Naturals.add_sub_cancel_left]

theorem lf_sub_add_cancel {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  rw [Nat.add_comm (a - b) b]
  exact lf_add_sub_of_le h

theorem lf_sub_sub (a b : Nat) : ∀ c : Nat, a - b - c = a - (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.pred (lf_sub_sub a b c)

theorem lf_add_sub_assoc_of_le (a : Nat) {b c : Nat} (h : c ≤ b) :
    (a + b) - c = a + (b - c) := by
  have h1 : a + b = (a + (b - c)) + c := by
    rw [Nat.add_assoc a (b - c) c, lf_sub_add_cancel h]
  rw [h1, lf_add_sub_cancel_right]

theorem lf_add_sub_add_of_le (a : Nat) {b c : Nat} (h : c ≤ b) (d : Nat) :
    (a + b) - (c + d) = (a + (b - c)) - d := by
  have h1 : a + b = (a + (b - c)) + c := by
    rw [Nat.add_assoc a (b - c) c, lf_sub_add_cancel h]
  rw [h1, ← lf_sub_sub, lf_add_sub_cancel_right]

theorem lf_add_sub_of_le_right (a g : Nat) {b c : Nat} (h : b ≤ c) :
    (a + b + g) - c = (a + g) - (c - b) := by
  have h1 : a + b + g = (a + g) + b := by
    rw [Nat.add_assoc a b g, Nat.add_comm b g, ← Nat.add_assoc a g b]
  have h2 : c = b + (c - b) := (lf_add_sub_of_le h).symm
  have h3 : (a + b + g) - c = ((a + g) + b) - (b + (c - b)) := by
    rw [h1]
    exact congrArg (((a + g) + b) - ·) h2
  rw [h3, ← lf_sub_sub, lf_add_sub_cancel_right]

theorem lf_pred_le : ∀ n : Nat, Nat.pred n ≤ n
  | 0 => .refl
  | _ + 1 => .step .refl

theorem lf_pred_mono : ∀ {a b : Nat}, a ≤ b → Nat.pred a ≤ Nat.pred b
  | _, _, .refl => .refl
  | _, b + 1, .step h => Nat.le_trans (lf_pred_mono h) (lf_pred_le b)

theorem lf_add_le_cancel_right {a b : Nat} : ∀ {c : Nat}, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | _ + 1, h => lf_add_le_cancel_right (lf_pred_mono h)

theorem lf_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  have h1 : (a + c) - c = (b + c) - c := congrArg (· - c) h
  rw [lf_add_sub_cancel_right, lf_add_sub_cancel_right] at h1
  exact h1

theorem lf_sub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a :=
  SupportGated.sub_pos_of_lt h

theorem lf_mul_lt_mul_left {p a b : Nat} (hp : 0 < p) (hab : a < b) : p * a < p * b := by
  cases p with
  | zero => exact absurd hp (Nat.lt_irrefl 0)
  | succ k =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left k (Nat.le_of_lt hab)) hab

theorem lf_sub_succ_add_one {p k : Nat} (hk : k + 1 < p) : (p - (k + 1)) + 1 = p - k := by
  have h1 : (p - (k + 1)) + (k + 1) = p := lf_sub_add_cancel (Nat.le_of_lt hk)
  have h2 : (p - k) + k = p := lf_sub_add_cancel (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ k) hk))
  have h3 : ((p - (k + 1)) + 1) + k = (p - k) + k := by
    rw [Nat.add_assoc, Nat.add_comm 1 k, h1, h2]
  exact lf_add_right_cancel h3

/-! ## 1. Two-Sided Care Cone, Anti-Martyrdom Wall & Coalition Load-Sharing -/

structure CarePairParams where
  floorA : Nat
  resA0 : Nat
  renewA : Nat
  drawA : Nat
  floorB : Nat
  resB0 : Nat
  renewB : Nat
  drawB : Nat
  give : Nat

structure MartyrdomState where
  rA : Nat
  rB : Nat
  exhausted : Bool

def martyrdomStep (p : CarePairParams) (st : MartyrdomState) : MartyrdomState :=
  if st.exhausted then
    ⟨st.rA, (st.rB + p.renewB) - p.drawB, true⟩
  else
    let rA' := (st.rA + p.renewA) - (p.drawA + p.give)
    let rB' := (st.rB + p.renewB + p.give) - p.drawB
    ⟨rA', rB', Nat.blt rA' p.floorA⟩

def martyrdomOrbit (p : CarePairParams) : Nat → MartyrdomState
  | 0 => ⟨p.resA0, p.resB0, false⟩
  | t + 1 => martyrdomStep p (martyrdomOrbit p t)

def contCareOrbitA (p : CarePairParams) (t : Nat) : Nat :=
  sharedOrbitUncond ⟨p.floorA, p.resA0, p.renewA, p.drawA + p.give, 0, 0⟩ t

theorem martyrdomOrbit_exhausted_persists (p : CarePairParams) :
    ∀ t u : Nat, (martyrdomOrbit p t).exhausted = true →
      (martyrdomOrbit p (t + u)).exhausted = true ∧
      (martyrdomOrbit p (t + u)).rA = (martyrdomOrbit p t).rA ∧
      (martyrdomOrbit p (t + u)).rB =
        sharedOrbitUncond ⟨p.floorB, (martyrdomOrbit p t).rB, p.renewB, p.drawB, 0, 0⟩ u
  | t, 0, hExh => ⟨hExh, rfl, rfl⟩
  | t, u + 1, hExh => by
    have ih := martyrdomOrbit_exhausted_persists p t u hExh
    have hStep : martyrdomOrbit p (t + (u + 1)) = martyrdomStep p (martyrdomOrbit p (t + u)) := by
      rw [← Nat.add_assoc]; rfl
    rw [hStep]
    unfold martyrdomStep
    rw [ih.1, if_pos rfl]
    refine ⟨rfl, ih.2.1, ?_⟩
    show ((martyrdomOrbit p (t + u)).rB + p.renewB) - p.drawB =
      ((sharedOrbitUncond ⟨p.floorB, (martyrdomOrbit p t).rB, p.renewB, p.drawB, 0, 0⟩ u + p.renewB + 0) -
        (p.drawB + 0))
    rw [ih.2.2, Nat.add_zero, Nat.add_zero]

theorem martyrdomOrbit_not_exhausted_tracks_A (p : CarePairParams) :
    ∀ t : Nat,
      (∀ k : Nat, k ≤ t → (martyrdomOrbit p k).exhausted = false) →
      (martyrdomOrbit p t).rA = contCareOrbitA p t
  | 0, _ => rfl
  | t + 1, hAll => by
    have hPrev : (martyrdomOrbit p t).rA = contCareOrbitA p t :=
      martyrdomOrbit_not_exhausted_tracks_A p t (fun k hk => hAll k (Nat.le_trans hk (Nat.le_succ t)))
    have hExhPrev : (martyrdomOrbit p t).exhausted = false := hAll t (Nat.le_succ t)
    show (martyrdomStep p (martyrdomOrbit p t)).rA = contCareOrbitA p (t + 1)
    unfold martyrdomStep
    rw [hExhPrev, if_neg (fun ht => Bool.noConfusion ht)]
    show ((martyrdomOrbit p t).rA + p.renewA) - (p.drawA + p.give) =
      ((contCareOrbitA p t + p.renewA + 0) - (p.drawA + p.give + 0))
    rw [hPrev, Nat.add_zero, Nat.add_zero]

theorem martyrdomOrbit_exhausted_implies_rA_lt (p : CarePairParams) :
    ∀ t : Nat, (martyrdomOrbit p t).exhausted = true → (martyrdomOrbit p t).rA < p.floorA
  | 0, h => Bool.noConfusion h
  | t + 1, h => by
    show (martyrdomStep p (martyrdomOrbit p t)).rA < p.floorA
    have hStep : (martyrdomStep p (martyrdomOrbit p t)).exhausted = true := h
    unfold martyrdomStep at hStep ⊢
    cases hPrev : (martyrdomOrbit p t).exhausted with
    | true =>
      rw [if_pos rfl]
      exact martyrdomOrbit_exhausted_implies_rA_lt p t hPrev
    | false =>
      rw [hPrev] at hStep
      rw [if_neg (fun ht => Bool.noConfusion ht)] at hStep ⊢
      exact CoreHelpers.natBlt_true_iff.mp hStep

theorem martyrdomOrbit_exists_exhausted_upTo (p : CarePairParams) :
    ∀ n : Nat,
      (∃ k : Nat, k ≤ n ∧ (martyrdomOrbit p k).exhausted = true) ∨
      (∀ k : Nat, k ≤ n → (martyrdomOrbit p k).exhausted = false)
  | 0 => .inr (fun k hk => by cases Nat.eq_zero_of_le_zero hk; rfl)
  | n + 1 =>
    match martyrdomOrbit_exists_exhausted_upTo p n with
    | .inl ⟨k, hk, hExh⟩ => .inl ⟨k, Nat.le_trans hk (Nat.le_succ n), hExh⟩
    | .inr hAll =>
      match hNext : (martyrdomOrbit p (n + 1)).exhausted with
      | true => .inl ⟨n + 1, Nat.le_refl _, hNext⟩
      | false => .inr (fun k hk =>
        match Nat.eq_or_lt_of_le hk with
        | .inl hEq => hEq ▸ hNext
        | .inr hLt => hAll k (Nat.le_of_lt_succ hLt))

/-- **Anti-Martyrdom / Over-Giving Collapse Wall:**
If a giver is solo-sustainable (`drawA ≤ renewA`) yet gives continuously past own renewal
(`renewA < drawA + give`), then:
(1) solo without over-giving (`give = 0`), the giver stays in `Viability.Kernel` forever;
(2) under continuous over-giving, the giver breaches `floorA` and enters burnout at some
    finite `tA ≤ (resA0 - floorA) / (drawA + give - renewA) + 1`;
(3) once burned out, an unrecovered dependent (`renewB < drawB`) crashes below `floorB` in
    finite steps `u ≤ (rB_{tA} - floorB) / (drawB - renewB) + 1` thereafter. -/
theorem martyrdom_overgiving_crashes_giver_and_dependent (p : CarePairParams)
    (hFloorA : 0 < p.floorA) (hFloorB : 0 < p.floorB)
    (hInitA : p.floorA ≤ p.resA0) (hSoloA : p.drawA ≤ p.renewA)
    (hOvergive : p.renewA < p.drawA + p.give)
    (hDeficitB : p.renewB < p.drawB) :
    Viability.Kernel (SharedPoolProcess (fun r => (r + p.renewA) - p.drawA))
      (fun r => p.floorA ≤ r) p.resA0 ∧
    (∃ tA : Nat,
      tA ≤ (p.resA0 - p.floorA) / ((p.drawA + p.give) - p.renewA) + 1 ∧
      (martyrdomOrbit p tA).exhausted = true ∧
      (martyrdomOrbit p tA).rA < p.floorA ∧
      (∃ u : Nat,
        u ≤ ((martyrdomOrbit p tA).rB - p.floorB) / (p.drawB - p.renewB) + 1 ∧
        (martyrdomOrbit p (tA + u)).rB < p.floorB)) := by
  have hSoloCert : Viability.Certificate (SharedPoolProcess (fun r => (r + p.renewA) - p.drawA))
      (fun r => p.floorA ≤ r) (fun r => p.floorA ≤ r) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun r _ _ hr =>
        Naturals.le_sub_of_add_le (Nat.add_comm p.floorA p.drawA ▸ Nat.add_le_add hr hSoloA)⟩
  let spA : SharedPoolParams := ⟨p.floorA, p.resA0, p.renewA, p.drawA + p.give, 0, 0⟩
  have hDrainA : spA.Y + spA.c₂ < spA.d₁ + spA.d₂ := by
    dsimp only [spA]; rw [Nat.add_zero, Nat.add_zero]; exact hOvergive
  obtain ⟨tHit, htHitLe, htHitLt⟩ := sharedPool_uncond_breaches spA hFloorA hDrainA
  have htHitBound : tHit ≤ (p.resA0 - p.floorA) / ((p.drawA + p.give) - p.renewA) + 1 := by
    dsimp only [spA] at htHitLe
    rw [Nat.add_zero, Nat.add_zero] at htHitLe
    exact htHitLe
  have hExhAt : ∃ tA : Nat, tA ≤ tHit ∧ (martyrdomOrbit p tA).exhausted = true := by
    rcases martyrdomOrbit_exists_exhausted_upTo p tHit with ⟨k, hk, hExh⟩ | hNone
    · exact ⟨k, hk, hExh⟩
    · cases tHit with
      | zero =>
        have hLt0 : p.resA0 < p.floorA := htHitLt
        exact absurd hInitA (Nat.not_le_of_lt hLt0)
      | succ m =>
        have hTrack := martyrdomOrbit_not_exhausted_tracks_A p (m + 1) hNone
        have hPrevF : (martyrdomOrbit p m).exhausted = false := hNone m (Nat.le_succ m)
        have hNextF : (martyrdomOrbit p (m + 1)).exhausted = false := hNone (m + 1) (Nat.le_refl _)
        have hStepEq : (martyrdomOrbit p (m + 1)).exhausted =
            Nat.blt (martyrdomOrbit p (m + 1)).rA p.floorA := by
          show (martyrdomStep p (martyrdomOrbit p m)).exhausted =
            Nat.blt (martyrdomStep p (martyrdomOrbit p m)).rA p.floorA
          unfold martyrdomStep
          rw [hPrevF, if_neg (fun ht => Bool.noConfusion ht)]
        rw [hTrack] at hStepEq
        have hBlt : Nat.blt (contCareOrbitA p (m + 1)) p.floorA = true :=
          CoreHelpers.natBlt_true_iff.mpr htHitLt
        rw [hBlt] at hStepEq
        exact absurd (hNextF.symm.trans hStepEq) (by decide)
  obtain ⟨tA, htALe, hExhA⟩ := hExhAt
  have hRALt := martyrdomOrbit_exhausted_implies_rA_lt p tA hExhA
  let spB : SharedPoolParams := ⟨p.floorB, (martyrdomOrbit p tA).rB, p.renewB, p.drawB, 0, 0⟩
  have hDrainB : spB.Y + spB.c₂ < spB.d₁ + spB.d₂ := by
    dsimp only [spB]; rw [Nat.add_zero, Nat.add_zero]; exact hDeficitB
  obtain ⟨u, huLe, huLt⟩ := sharedPool_uncond_breaches spB hFloorB hDrainB
  have huBound : u ≤ ((martyrdomOrbit p tA).rB - p.floorB) / (p.drawB - p.renewB) + 1 := by
    dsimp only [spB] at huLe
    rw [Nat.add_zero, Nat.add_zero] at huLe
    exact huLe
  have hPersist := martyrdomOrbit_exhausted_persists p tA u hExhA
  refine ⟨hSoloCert.kernel hInitA, tA, Nat.le_trans htALe htHitBound, hExhA, hRALt, u, huBound, ?_⟩
  rw [hPersist.2.2]
  exact huLt

/-- Rest-interleaved duty-cycle care state: giver reserve, receiver reserve, and phase `ph < period`. -/
structure DutyCycleState where
  rA : Nat
  rB : Nat
  ph : Nat

def dutyCycleStep (p : CarePairParams) (period : Nat) (st : DutyCycleState) : DutyCycleState :=
  let nextPh := if Nat.blt (st.ph + 1) period then st.ph + 1 else 0
  if Nat.beq st.ph 0 then
    ⟨(st.rA + p.renewA) - (p.drawA + p.give), (st.rB + p.renewB + p.give) - p.drawB, nextPh⟩
  else
    ⟨(st.rA + p.renewA) - p.drawA, (st.rB + p.renewB) - p.drawB, nextPh⟩

def dutyCycleProcess (p : CarePairParams) (period : Nat) : Process DutyCycleState Unit :=
  ⟨fun s _ t => t = dutyCycleStep p period s⟩

def dutyCycleOrbit (p : CarePairParams) (period : Nat) : Nat → DutyCycleState
  | 0 => ⟨p.resA0, p.resB0, 0⟩
  | t + 1 => dutyCycleStep p period (dutyCycleOrbit p period t)

def dutyCycleInv (p : CarePairParams) (period : Nat) (st : DutyCycleState) : Prop :=
  st.ph < period ∧
  (st.ph = 0 → p.resA0 ≤ st.rA ∧ p.resB0 ≤ st.rB) ∧
  (0 < st.ph →
    p.floorA ≤ st.rA ∧
    p.resA0 ≤ st.rA + (period - st.ph) * (p.renewA - p.drawA) ∧
    p.resB0 + (period - st.ph) * (p.drawB - p.renewB) ≤ st.rB)

theorem dutyCycleInv_step (p : CarePairParams) (period : Nat)
    (hP : 0 < period)
    (hSoloA : p.drawA ≤ p.renewA) (hDefB : p.renewB ≤ p.drawB)
    (hHeadA : p.floorA + p.give ≤ p.resA0 + (p.renewA - p.drawA))
    (hGiverCycle : p.give ≤ period * (p.renewA - p.drawA))
    (hRecvCycle : period * (p.drawB - p.renewB) ≤ p.give)
    (st : DutyCycleState) (hInv : dutyCycleInv p period st) :
    dutyCycleInv p period (dutyCycleStep p period st) := by
  let sA := p.renewA - p.drawA
  let dB := p.drawB - p.renewB
  obtain ⟨hPhLt, hZero, hPos⟩ := hInv
  unfold dutyCycleStep
  cases hPh : st.ph with
  | zero =>
    dsimp only
    have hBeq0 : Nat.beq 0 0 = true := rfl
    rw [if_pos hBeq0]
    obtain ⟨hRA, hRB⟩ := hZero hPh
    have hRA_eq : (st.rA + p.renewA) - (p.drawA + p.give) = (st.rA + sA) - p.give :=
      lf_add_sub_add_of_le st.rA hSoloA p.give
    have hRB_eq : (st.rB + p.renewB + p.give) - p.drawB = (st.rB + p.give) - dB :=
      lf_add_sub_of_le_right st.rB p.give hDefB
    cases hWrap : Nat.blt 1 period with
    | true =>
      rw [if_pos rfl]
      have h1Lt : 1 < period := CoreHelpers.natBlt_true_iff.mp hWrap
      have hPDecomp : period = (period - 1) + 1 := (lf_sub_add_cancel (Nat.le_of_lt h1Lt)).symm
      refine ⟨h1Lt, fun h => Nat.noConfusion h, fun _ => ?_⟩
      dsimp only
      rw [hRA_eq, hRB_eq]
      have hFloorNext : p.floorA ≤ (st.rA + sA) - p.give :=
        Naturals.le_sub_of_add_le
          (Nat.add_comm p.floorA p.give ▸ Nat.le_trans hHeadA (Nat.add_le_add_right hRA sA))
      have hGiveLe : p.give ≤ st.rA + sA :=
        Nat.le_trans (Nat.le_add_left p.give p.floorA) (Nat.le_trans hHeadA (Nat.add_le_add_right hRA sA))
      have hCycleA : p.resA0 ≤ (st.rA + sA) - p.give + (period - 1) * sA := by
        apply lf_add_le_cancel_right (c := p.give)
        have hLhs : (st.rA + sA) - p.give + (period - 1) * sA + p.give = st.rA + period * sA := by
          rw [Nat.add_assoc, Nat.add_comm ((period - 1) * sA) p.give, ← Nat.add_assoc,
              lf_sub_add_cancel hGiveLe, Nat.add_assoc,
              show sA + (period - 1) * sA = period * sA by
                rw [Nat.add_comm, ← Nat.succ_mul (period - 1) sA, Nat.succ_eq_add_one, ← hPDecomp]]
        rw [hLhs]
        exact Nat.add_le_add hRA hGiverCycle
      have hCycleB : p.resB0 + (period - 1) * dB ≤ (st.rB + p.give) - dB := by
        apply Naturals.le_sub_of_add_le
        have hRhs : dB + (p.resB0 + (period - 1) * dB) = p.resB0 + period * dB := by
          rw [Nat.add_comm dB, Nat.add_assoc,
              show (period - 1) * dB + dB = period * dB by
                rw [← Nat.succ_mul (period - 1) dB, Nat.succ_eq_add_one, ← hPDecomp]]
        rw [hRhs]
        exact Nat.add_le_add hRB hRecvCycle
      exact ⟨hFloorNext, hCycleA, hCycleB⟩
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      have hPe1 : period = 1 :=
        Nat.le_antisymm (Nat.le_of_not_lt (fun h => Bool.noConfusion ((CoreHelpers.natBlt_true_iff.mpr h).symm.trans hWrap))) hP
      refine ⟨hP, fun _ => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
      dsimp only
      rw [hRA_eq, hRB_eq]
      have hG1 : p.give ≤ sA := by rw [hPe1, Nat.one_mul] at hGiverCycle; exact hGiverCycle
      have hD1 : dB ≤ p.give := by rw [hPe1, Nat.one_mul] at hRecvCycle; exact hRecvCycle
      refine ⟨Naturals.le_sub_of_add_le (Nat.add_comm p.resA0 p.give ▸ Nat.add_le_add hRA hG1),
              Naturals.le_sub_of_add_le (Nat.add_comm p.resB0 dB ▸ Nat.add_le_add hRB hD1)⟩
  | succ k =>
    dsimp only
    rw [if_neg (fun ht => Bool.noConfusion ht)]
    rw [hPh] at hPhLt hPos
    obtain ⟨hFloorCur, hRecA, hRecB⟩ := hPos (Nat.succ_pos k)
    have hRA_eq : (st.rA + p.renewA) - p.drawA = st.rA + sA :=
      lf_add_sub_assoc_of_le st.rA hSoloA
    have hRB_eq : (st.rB + p.renewB) - p.drawB = st.rB - dB := by
      have h1 := lf_add_sub_of_le_right st.rB 0 hDefB
      rw [Nat.add_zero, Nat.add_zero] at h1
      exact h1
    cases hWrap : Nat.blt (k + 1 + 1) period with
    | true =>
      rw [if_pos rfl]
      have hNextLt : k + 1 + 1 < period := CoreHelpers.natBlt_true_iff.mp hWrap
      have hDiff : (period - (k + 1 + 1)) + 1 = period - (k + 1) :=
        lf_sub_succ_add_one hNextLt
      refine ⟨hNextLt, fun h => Nat.noConfusion h, fun _ => ?_⟩
      dsimp only
      rw [hRA_eq, hRB_eq]
      have hMulA : sA + (period - (k + 1 + 1)) * sA = (period - (k + 1)) * sA := by
        rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, hDiff]
      have hMulB : dB + (period - (k + 1 + 1)) * dB = (period - (k + 1)) * dB := by
        rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, hDiff]
      refine ⟨Nat.le_trans hFloorCur (Nat.le_add_right _ _), ?_, ?_⟩
      · rw [Nat.add_assoc, hMulA]; exact hRecA
      · apply Naturals.le_sub_of_add_le
        rw [Nat.add_comm dB, Nat.add_assoc, Nat.add_comm ((period - (k + 1 + 1)) * dB) dB, hMulB]
        exact hRecB
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      have hLe : period ≤ k + 1 + 1 :=
        Nat.le_of_not_lt (fun h => Bool.noConfusion ((CoreHelpers.natBlt_true_iff.mpr h).symm.trans hWrap))
      have hEqP : k + 1 + 1 = period := Nat.le_antisymm (Nat.succ_le_of_lt hPhLt) hLe
      have hDiff1 : period - (k + 1) = 1 := by
        rw [← hEqP, Nat.add_comm (k + 1) 1, lf_add_sub_cancel_right]
      refine ⟨hP, fun _ => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
      dsimp only
      rw [hRA_eq, hRB_eq]
      rw [hDiff1, Nat.one_mul] at hRecA hRecB
      refine ⟨hRecA, Naturals.le_sub_of_add_le (Nat.add_comm p.resB0 dB ▸ hRecB)⟩

theorem dutyCycleInv_floors (p : CarePairParams) (period : Nat)
    (hInitA : p.floorA ≤ p.resA0) (hInitB : p.floorB ≤ p.resB0)
    (st : DutyCycleState) (hInv : dutyCycleInv p period st) :
    p.floorA ≤ st.rA ∧ p.floorB ≤ st.rB := by
  cases hPh : st.ph with
  | zero =>
    obtain ⟨hA, hB⟩ := hInv.2.1 hPh
    exact ⟨Nat.le_trans hInitA hA, Nat.le_trans hInitB hB⟩
  | succ k =>
    obtain ⟨hA, _, hB⟩ := hInv.2.2 (hPh.symm ▸ Nat.succ_pos k)
    exact ⟨hA, Nat.le_trans hInitB (Nat.le_trans (Nat.le_add_right _ _) hB)⟩

/-- **Duty-Cycle Care Cone & Rest-Interleaving Rescue:**
Under rest-interleaved giving with period `P ≥ 1`:
(1) whenever `P * (drawB - renewB) ≤ give ≤ P * (renewA - drawA)` and initial headroom holds,
    both giver and receiver stay inside `Viability.Kernel` forever;
(2) concrete rescue witness (`sA = 1, dB = 1, give = 2`): continuous giving (`P = 1`) burns out
    giver and crashes dependent, whereas rest-interleaved giving (`P = 2`) keeps both viable forever. -/
theorem duty_cycle_care_cone_viable_and_rescues (p : CarePairParams) (period : Nat)
    (hP : 0 < period)
    (hInitA : p.floorA ≤ p.resA0) (hInitB : p.floorB ≤ p.resB0)
    (hSoloA : p.drawA ≤ p.renewA) (hDefB : p.renewB ≤ p.drawB)
    (hHeadA : p.floorA + p.give ≤ p.resA0 + (p.renewA - p.drawA))
    (hGiverCycle : p.give ≤ period * (p.renewA - p.drawA))
    (hRecvCycle : period * (p.drawB - p.renewB) ≤ p.give) :
    Viability.Kernel (dutyCycleProcess p period)
      (fun st => p.floorA ≤ st.rA ∧ p.floorB ≤ st.rB) ⟨p.resA0, p.resB0, 0⟩ ∧
    (∀ t : Nat, p.floorA ≤ (dutyCycleOrbit p period t).rA ∧
      p.floorB ≤ (dutyCycleOrbit p period t).rB) ∧
    (let pW : CarePairParams := ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩
     (∃ tA : Nat, (martyrdomOrbit pW tA).exhausted = true ∧
       ∃ u : Nat, (martyrdomOrbit pW (tA + u)).rB < pW.floorB) ∧
     Viability.Kernel (dutyCycleProcess pW 2)
       (fun st => pW.floorA ≤ st.rA ∧ pW.floorB ≤ st.rB) ⟨pW.resA0, pW.resB0, 0⟩) := by
  have hCert : Viability.Certificate (dutyCycleProcess p period)
      (fun st => p.floorA ≤ st.rA ∧ p.floorB ≤ st.rB) (dutyCycleInv p period) :=
    ⟨fun st h => dutyCycleInv_floors p period hInitA hInitB st h,
     fun st _ st' hStep hInv =>
       hStep.symm ▸ dutyCycleInv_step p period hP hSoloA hDefB hHeadA hGiverCycle hRecvCycle st hInv⟩
  have hInitInv : dutyCycleInv p period ⟨p.resA0, p.resB0, 0⟩ :=
    ⟨hP, fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
  have hOrbInv : ∀ t : Nat, dutyCycleInv p period (dutyCycleOrbit p period t) := by
    intro t
    induction t with
    | zero => exact hInitInv
    | succ k ih => exact dutyCycleInv_step p period hP hSoloA hDefB hHeadA hGiverCycle hRecvCycle _ ih
  let pW : CarePairParams := ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩
  have hMartW := martyrdom_overgiving_crashes_giver_and_dependent pW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨tA, _, hExhW, _, u, _, hCrashW⟩ := hMartW.2
  have hCertW : Viability.Certificate (dutyCycleProcess pW 2)
      (fun st => pW.floorA ≤ st.rA ∧ pW.floorB ≤ st.rB) (dutyCycleInv pW 2) :=
    ⟨fun st h => dutyCycleInv_floors pW 2 (by decide) (by decide) st h,
     fun st _ st' hStep hInv =>
       hStep.symm ▸ dutyCycleInv_step pW 2 (by decide) (by decide) (by decide)
         (by decide) (by decide) (by decide) st hInv⟩
  have hInitInvW : dutyCycleInv pW 2 ⟨pW.resA0, pW.resB0, 0⟩ :=
    ⟨by decide, fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
  exact ⟨hCert.kernel hInitInv,
    fun t => dutyCycleInv_floors p period hInitA hInitB _ (hOrbInv t),
    ⟨⟨tA, hExhW, u, hCrashW⟩, hCertW.kernel hInitInvW⟩⟩

/-- **Solo Deficit Impossibility & Coalition Load-Sharing Rescue:**
If receiver deficit strictly exceeds solo giver surplus (`sA < dB`), no period `P ≥ 1` and gift
`give` can satisfy both solo cycle inequalities (`P * dB ≤ give` and `give ≤ P * sA`); whereas an
`m`-carer coalition each giving `sA` (`dB ≤ m * sA`) sustains every carer and the receiver in
`Viability.Kernel` forever. -/
theorem solo_carer_deficit_impossibility_and_coalition_rescue
    (floorA resA0 renewA drawA floorB resB0 renewB drawB m : Nat)
    (hInitA : floorA ≤ resA0) (hInitB : floorB ≤ resB0)
    (hSoloA : drawA ≤ renewA) (hDefB : renewB ≤ drawB)
    (hSoloShort : renewA - drawA < drawB - renewB)
    (hCoalitionCovers : drawB - renewB ≤ m * (renewA - drawA)) :
    (∀ period give : Nat, 0 < period →
      ¬ (period * (drawB - renewB) ≤ give ∧ give ≤ period * (renewA - drawA))) ∧
    (Viability.Kernel (SharedPoolProcess (fun r => (r + renewA) - (drawA + (renewA - drawA))))
      (fun r => floorA ≤ r) resA0 ∧
     Viability.Kernel (SharedPoolProcess (fun r => (r + renewB + m * (renewA - drawA)) - drawB))
      (fun r => floorB ≤ r) resB0) := by
  refine ⟨fun period give hP ⟨hRecv, hGiv⟩ => ?_, ?_, ?_⟩
  · have hLe : period * (drawB - renewB) ≤ period * (renewA - drawA) := Nat.le_trans hRecv hGiv
    exact Nat.not_lt_of_le hLe (lf_mul_lt_mul_left hP hSoloShort)
  · have hEq : drawA + (renewA - drawA) = renewA := lf_add_sub_of_le hSoloA
    have hCertA : Viability.Certificate
        (SharedPoolProcess (fun r => (r + renewA) - (drawA + (renewA - drawA))))
        (fun r => floorA ≤ r) (fun r => floorA ≤ r) :=
      Viability.certificate_disturbed_iff.mpr
        ⟨fun _ h => h, fun r _ _ hr => by
          dsimp only
          rw [hEq, lf_add_sub_cancel_right]; exact hr⟩
    exact hCertA.kernel hInitA
  · have hCov : drawB ≤ renewB + m * (renewA - drawA) := by
      have h1 := Nat.add_le_add_left hCoalitionCovers renewB
      rw [lf_add_sub_of_le hDefB] at h1
      exact h1
    have hCertB : Viability.Certificate
        (SharedPoolProcess (fun r => (r + renewB + m * (renewA - drawA)) - drawB))
        (fun r => floorB ≤ r) (fun r => floorB ≤ r) :=
      Viability.certificate_disturbed_iff.mpr
        ⟨fun _ h => h, fun r _ _ hr => by
          dsimp only
          rw [Nat.add_assoc r renewB]
          exact Naturals.le_sub_of_add_le (Nat.add_comm floorB drawB ▸ Nat.add_le_add hr hCov)⟩
    exact hCertB.kernel hInitB

/-! ## 2. Possessive Capture vs. Non-Possessive Enabling (Exit-Viability Fiber Split) -/

abbrev CouplingMode := Bool

def couplingPossessive : CouplingMode := false
def couplingEnabling : CouplingMode := true

structure DyadicCouplingParams where
  floorB : Nat
  resB0 : Nat
  coupledRenew : Nat
  drawB : Nat
  soloRenewPoss : Nat
  soloRenewEnab : Nat
  scaffoldSteps : Nat

def coupledReserveOrbit (cp : DyadicCouplingParams) (_mode : CouplingMode) (t : Nat) : Nat :=
  sharedOrbitUncond ⟨cp.floorB, cp.resB0, cp.coupledRenew, cp.drawB, 0, 0⟩ t

def soloRenewAt (cp : DyadicCouplingParams) (mode : CouplingMode) (t : Nat) : Nat :=
  if mode then
    if Nat.blt t cp.scaffoldSteps then cp.soloRenewPoss else cp.soloRenewEnab
  else
    cp.soloRenewPoss

def postExitSoloOrbit (cp : DyadicCouplingParams) (mode : CouplingMode) (tExit u : Nat) : Nat :=
  sharedOrbitUncond ⟨cp.floorB, coupledReserveOrbit cp mode tExit, soloRenewAt cp mode tExit, cp.drawB, 0, 0⟩ u

def CoupledReserveAgree (cp : DyadicCouplingParams) (m₁ m₂ : CouplingMode) : Prop :=
  ∀ t : Nat, coupledReserveOrbit cp m₁ t = coupledReserveOrbit cp m₂ t

def PostExitAutonomous (cp : DyadicCouplingParams) (m : CouplingMode) : Prop :=
  ∀ tExit : Nat, cp.scaffoldSteps ≤ tExit → ∀ u : Nat, cp.floorB ≤ postExitSoloOrbit cp m tExit u

/-- Support under mode `m` is *possessive* when the partner is kept at its floor at every tick
while coupled, yet after some exit at or after `scaffoldSteps` it falls below its floor: its
keeping holds only through the coupling. -/
def Possessive (cp : DyadicCouplingParams) (m : CouplingMode) : Prop :=
  (∀ t : Nat, cp.floorB ≤ coupledReserveOrbit cp m t) ∧
  ∃ tExit : Nat, cp.scaffoldSteps ≤ tExit ∧ ∃ u : Nat, postExitSoloOrbit cp m tExit u < cp.floorB

/-- Support under mode `m` is *non-possessive* when the partner is kept at its floor at every
tick while coupled and, after every exit at or after `scaffoldSteps`, at every tick after it. -/
def NonPossessive (cp : DyadicCouplingParams) (m : CouplingMode) : Prop :=
  (∀ t : Nat, cp.floorB ≤ coupledReserveOrbit cp m t) ∧ PostExitAutonomous cp m

/-- **Possession is unseen while coupled (fibre split).**
While coupled, the two modes (`soloRenewPoss < drawB`; `drawB ≤ soloRenewEnab` after
`scaffoldSteps`) give the same reserve orbit at every tick, at or above `floorB`. After an exit at
any `tExit ≥ scaffoldSteps`, the enabling mode keeps the partner in its solo `Viability.Kernel`
forever, and the other mode falls below `floorB` within the stated number of ticks. So the first
mode is `Possessive` and the enabling mode `NonPossessive`, and no certificate that respects
coupled-reserve agreement is both sound and complete for `Possessive`: a sound one misses the
possessive mode, a complete one also flags the enabling mode
(`Becoming.agree_refutes_factorizing_cert`, a call of `Kernel.Modal.agree_refutes_closed_cert`). -/
theorem possessive_vs_enabling_coupled_reserve_fiber_split (cp : DyadicCouplingParams)
    (hFloor : 0 < cp.floorB) (hInit : cp.floorB ≤ cp.resB0)
    (hCoupled : cp.drawB ≤ cp.coupledRenew)
    (hPossDrain : cp.soloRenewPoss < cp.drawB)
    (hEnabAuto : cp.drawB ≤ cp.soloRenewEnab) :
    (∀ t : Nat,
      coupledReserveOrbit cp couplingPossessive t = coupledReserveOrbit cp couplingEnabling t ∧
      cp.floorB ≤ coupledReserveOrbit cp couplingPossessive t) ∧
    (∀ tExit : Nat, cp.scaffoldSteps ≤ tExit →
      Viability.Kernel
        (SharedPoolProcess (fun r => (r + soloRenewAt cp couplingEnabling tExit) - cp.drawB))
        (fun r => cp.floorB ≤ r) (coupledReserveOrbit cp couplingEnabling tExit) ∧
      ∀ u : Nat, cp.floorB ≤ postExitSoloOrbit cp couplingEnabling tExit u) ∧
    (∀ tExit : Nat,
      ∃ u : Nat,
        u ≤ (coupledReserveOrbit cp couplingPossessive tExit - cp.floorB) / (cp.drawB - cp.soloRenewPoss) + 1 ∧
        postExitSoloOrbit cp couplingPossessive tExit u < cp.floorB) ∧
    (Possessive cp couplingPossessive ∧ NonPossessive cp couplingEnabling) ∧
    (∀ cert : CouplingMode → Prop,
      (∀ x y, CoupledReserveAgree cp x y → cert x → cert y) →
      ((∀ m, cert m → Possessive cp m) → ¬ cert couplingPossessive) ∧
      ((∀ m, Possessive cp m → cert m) → cert couplingEnabling) ∧
      ¬ ((∀ m, Possessive cp m → cert m) ∧ (∀ m, cert m → Possessive cp m))) := by
  have hCoupledFloor : ∀ t : Nat, cp.floorB ≤ coupledReserveOrbit cp couplingPossessive t := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih =>
      show cp.floorB ≤ (coupledReserveOrbit cp couplingPossessive k + cp.coupledRenew + 0) - (cp.drawB + 0)
      rw [Nat.add_zero, Nat.add_zero]
      exact Naturals.le_sub_of_add_le (Nat.add_comm cp.floorB cp.drawB ▸ Nat.add_le_add ih hCoupled)
  have hEnabSol : ∀ tExit : Nat, cp.scaffoldSteps ≤ tExit →
      soloRenewAt cp couplingEnabling tExit = cp.soloRenewEnab := by
    intro tExit hGe
    unfold soloRenewAt couplingEnabling
    rw [if_pos rfl]
    have hBltF : Nat.blt tExit cp.scaffoldSteps = false := by
      cases hb : Nat.blt tExit cp.scaffoldSteps with
      | false => rfl
      | true => exact absurd (CoreHelpers.natBlt_true_iff.mp hb) (Nat.not_lt_of_le hGe)
    rw [hBltF, if_neg (fun ht => Bool.noConfusion ht)]
  have hEnabViable : ∀ tExit : Nat, cp.scaffoldSteps ≤ tExit →
      Viability.Kernel
        (SharedPoolProcess (fun r => (r + soloRenewAt cp couplingEnabling tExit) - cp.drawB))
        (fun r => cp.floorB ≤ r) (coupledReserveOrbit cp couplingEnabling tExit) ∧
      ∀ u : Nat, cp.floorB ≤ postExitSoloOrbit cp couplingEnabling tExit u := by
    intro tExit hGe
    have hSolEq := hEnabSol tExit hGe
    have hBase : cp.floorB ≤ coupledReserveOrbit cp couplingEnabling tExit := hCoupledFloor tExit
    have hCert : Viability.Certificate
        (SharedPoolProcess (fun r => (r + soloRenewAt cp couplingEnabling tExit) - cp.drawB))
        (fun r => cp.floorB ≤ r) (fun r => cp.floorB ≤ r) :=
      Viability.certificate_disturbed_iff.mpr
        ⟨fun _ h => h, fun r _ _ hr => by
          rw [hSolEq]
          exact Naturals.le_sub_of_add_le (Nat.add_comm cp.floorB cp.drawB ▸ Nat.add_le_add hr hEnabAuto)⟩
    have hOrb : ∀ u : Nat, cp.floorB ≤ postExitSoloOrbit cp couplingEnabling tExit u := by
      intro u
      induction u with
      | zero => exact hBase
      | succ k ih =>
        show cp.floorB ≤ (postExitSoloOrbit cp couplingEnabling tExit k + soloRenewAt cp couplingEnabling tExit + 0) - (cp.drawB + 0)
        rw [hSolEq, Nat.add_zero, Nat.add_zero]
        exact Naturals.le_sub_of_add_le (Nat.add_comm cp.floorB cp.drawB ▸ Nat.add_le_add ih hEnabAuto)
    exact ⟨hCert.kernel hBase, hOrb⟩
  have hPossCrash : ∀ tExit : Nat,
      ∃ u : Nat,
        u ≤ (coupledReserveOrbit cp couplingPossessive tExit - cp.floorB) / (cp.drawB - cp.soloRenewPoss) + 1 ∧
        postExitSoloOrbit cp couplingPossessive tExit u < cp.floorB := by
    intro tExit
    let sp : SharedPoolParams :=
      ⟨cp.floorB, coupledReserveOrbit cp couplingPossessive tExit, cp.soloRenewPoss, cp.drawB, 0, 0⟩
    have hDr : sp.Y + sp.c₂ < sp.d₁ + sp.d₂ := by
      dsimp only [sp]; rw [Nat.add_zero, Nat.add_zero]; exact hPossDrain
    obtain ⟨u, huLe, huLt⟩ := sharedPool_uncond_breaches sp hFloor hDr
    dsimp only [sp] at huLe huLt
    rw [Nat.add_zero, Nat.add_zero] at huLe
    exact ⟨u, huLe, huLt⟩
  have hYes : PostExitAutonomous cp couplingEnabling := fun tExit hGe u => (hEnabViable tExit hGe).2 u
  have hPoss : Possessive cp couplingPossessive := by
    obtain ⟨u, _, huLt⟩ := hPossCrash cp.scaffoldSteps
    exact ⟨hCoupledFloor, cp.scaffoldSteps, Nat.le_refl _, u, huLt⟩
  have hNonPoss : NonPossessive cp couplingEnabling := ⟨hCoupledFloor, hYes⟩
  have hNotPossEnab : ¬ Possessive cp couplingEnabling := by
    rintro ⟨_, tExit, hGe, u, huLt⟩
    exact Nat.not_lt_of_le (hYes tExit hGe u) huLt
  refine ⟨fun t => ⟨rfl, hCoupledFloor t⟩, hEnabViable, hPossCrash, ⟨hPoss, hNonPoss⟩,
    fun cert hResp =>
      Becoming.agree_refutes_factorizing_cert (u₁ := couplingPossessive) (u₂ := couplingEnabling)
        (fun _ => rfl) hPoss hNotPossEnab cert hResp⟩

/-- **Open-Interface Non-Intrusion (`OpenComposition.hideContract` Join):**
Hiding an internal boundary slice `ExtHide` inside `OpenComposition.OpenComponent.hide` yields an
outer `InterfaceContract` whose invariant keeps every hidden internal site at or above `x_crit_hide`
inside `Viability.Kernel` forever—partners compose through voluntary outer ports `ExtKeep` without
exposing `ExtHide` to external overwrite. -/
theorem openInterface_preserves_internal_autonomy
    {S Obs ObsOuter Dist Int ExtKeep ExtHide : Type}
    {C : OpenComposition.OpenComponent S Obs Dist Int (Sum ExtKeep ExtHide)}
    {init : S}
    (c : OpenComposition.InterfaceContract C init)
    (G_hide : ExtHide → (ExtHide → Nat) → Nat)
    (wireObs : ObsOuter → (ExtHide → Nat) → Obs)
    (tolOuter : ObsOuter × Bool → Dist → Prop)
    (warnOuter : ObsOuter → Prop)
    (x_crit_hide warnHide H_safe_hide x₀_hide : ExtHide → Nat)
    (tol_lifts : ∀ o xh al b d, tolOuter (o, al) d → c.tol (wireObs o xh, b) d)
    (G_hide_rises : ∀ k, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G_hide k))
    (wire_outer_warn : ∀ o xh, warnOuter o → c.warnObs (wireObs o xh))
    (wire_hide_warn : ∀ o xh, (∃ k, xh k < warnHide k) → c.warnObs (wireObs o xh))
    (hide_post_viable : ∀ k, x_crit_hide k ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_hide H_safe_hide x_crit_hide k)
    (hide_post_budget : ∀ k, c.postBudgetExt (Sum.inr k) ≤ H_safe_hide k)
    (hide_warn_margin : ∀ k,
      x_crit_hide k + (c.maxLag + 1) * c.preCapExt (Sum.inr k) ≤ warnHide k)
    (hide_init_margin : ∀ k,
      x_crit_hide k + c.eta init * c.preCapExt (Sum.inr k) ≤ x₀_hide k) :
    let hc := OpenComposition.hideContract c G_hide wireObs tolOuter warnOuter
      x_crit_hide warnHide H_safe_hide x₀_hide
      tol_lifts G_hide_rises wire_outer_warn wire_hide_warn hide_post_viable hide_post_budget
      hide_warn_margin hide_init_margin
    (∀ p, hc.K p → ∀ k : ExtHide, x_crit_hide k ≤ p.2 k) ∧
    Viability.Kernel
      (OpenComposition.OpenComponent.process (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter)
      (fun p => ∀ k : ExtHide, x_crit_hide k ≤ p.2 k)
      (init, x₀_hide) := by
  intro hc
  have hKeep : ∀ p, hc.K p → ∀ k : ExtHide, x_crit_hide k ≤ p.2 k :=
    fun _ hp k => OpenComposition.hideContract_keeps_hidden hp k
  have hCert : Viability.Certificate
      (OpenComposition.OpenComponent.process (OpenComposition.OpenComponent.hide C G_hide wireObs) tolOuter)
      (fun p => ∀ k : ExtHide, x_crit_hide k ≤ p.2 k) hc.K :=
    ⟨hKeep, hc.cert.closed⟩
  exact ⟨hKeep, hCert.kernel hc.init_in⟩

/-! ## 3. Non-Definition & Anti-Homogenization -/

def xorPartnerA : Partition (Bool × Bool) := ⟨fun w => if w.1 then 1 else 0, 1⟩
def xorPartnerB : Partition (Bool × Bool) := ⟨fun w => if w.2 then 1 else 0, 1⟩

def assimCodeInit : Bool → Bool → Bool
  | false, _ => false
  | true, m => m

/-- **Assimilation Collapse vs. Plural Complementarity:**
(1) Imposing agent `A`'s coarser code on agent `B` loses `A` nothing while erasing every
    distinction `B` drew that `A` merges (`SharedCodes.impose_loses_iff`), and no closed internal
    hearing recovers it without an outside source (`SharedCodes.outside_needed`);
(2) Assimilating `B`'s partition onto `A`'s (`prodOnt O_A O_A`) yields zero joint fiber gain
    (`fiberHeadroom = .fin 4`), strictly raises total burden (`4 < 5`) under `coordDraw = 1`, and
    breaches `reserve = 4` (`floor = 1 → 1 + 5 = 6 > 4`);
(3) Preserving `B`'s distinct ontology (`prodOnt O_A O_B`) drops worst-case fiber headroom to `.fin 0`
    (`complementary_xor_strict_gain_witness`) and stays strictly inside `reserve = 4` (`1 + 1 = 2 ≤ 4`);
(4) Replacing prescriptive pre-quotas (`≤ 1331`) with a floor-only revocable gate preserves all
    `5456` safe triples (`HandoffOptionEntry`). -/
theorem assimilation_collapses_while_plurality_survives :
    (SharedCodes.Loses assimCodeInit (SharedCodes.impose (assimCodeInit false) assimCodeInit) true false true ∧
     ¬ SharedCodes.Loses assimCodeInit (SharedCodes.impose (assimCodeInit false) assimCodeInit) false false true) ∧
    (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
       ((prodOnt xorPartnerA xorPartnerA).obs (false, false)) = .fin 4 ∧
     ExtLt
       (totalBurden xsXor actsXor xorDebit (fun _ => 0) xorPartnerA (xorPartnerA.obs (false, false)))
       (extAdd (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
         ((prodOnt xorPartnerA xorPartnerA).obs (false, false))) (.fin 1)) ∧
     ExtLt (.fin 4)
       (extAdd (.fin 1) (extAdd (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
         ((prodOnt xorPartnerA xorPartnerA).obs (false, false))) (.fin 1)))) ∧
    (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerB)
       ((prodOnt xorPartnerA xorPartnerB).obs (false, false)) = .fin 0 ∧
     ExtLe
       (extAdd (.fin 1) (extAdd (fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerB)
         ((prodOnt xorPartnerA xorPartnerB).obs (false, false))) (.fin 1)))
       (.fin 4)) ∧
    ((∀ a b c : Nat, a + b + c ≤ 30 → (a + 1) * (b + 1) * (c + 1) ≤ 1331) ∧
     HandoffOptionEntry.safeTriplesCube 30 = 5456 ∧
     (∀ B q₁ q₂ q₃ : Nat, HandoffOptionEntry.postProposalGateAccept B q₁ q₂ q₃ = true ↔ q₁ + q₂ + q₃ ≤ B)) := by
  have hCodeLose : SharedCodes.Loses assimCodeInit
      (SharedCodes.impose (assimCodeInit false) assimCodeInit) true false true :=
    SharedCodes.impose_loses_iff.mpr ⟨by decide, rfl⟩
  have hCodeSrc : ¬ SharedCodes.Loses assimCodeInit
      (SharedCodes.impose (assimCodeInit false) assimCodeInit) false false true :=
    SharedCodes.source_loses_nothing false false true
  have hRefl : Refines xsXor xorPartnerA xorPartnerA := fun _ _ _ _ h => h
  have hRed := redundant_witness_worsens_burden xsXor actsXor xorDebit (fun _ => 0) 1
    xorPartnerA xorPartnerA hRefl (false, false) (.head _)
  have hXor := complementary_xor_strict_gain_witness
  have hHeadAA : fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerA)
      ((prodOnt xorPartnerA xorPartnerA).obs (false, false)) = .fin 4 := by
    rw [hRed.1]
    exact hXor.1
  have hHeadAB : fiberHeadroom xsXor actsXor xorDebit (prodOnt xorPartnerA xorPartnerB)
      ((prodOnt xorPartnerA xorPartnerB).obs (false, false)) = .fin 0 :=
    hXor.2.2.1
  refine ⟨⟨hCodeLose, hCodeSrc⟩, ⟨hHeadAA, ?_, ?_⟩, ⟨hHeadAB, ?_⟩,
    ⟨HandoffOptionEntry.static_quota_triples_le_1331,
     HandoffOptionEntry.safe_triples_count_30_eq_5456.2,
     HandoffOptionEntry.post_proposal_revocable_gate_retains_all⟩⟩
  · have hStrict := hRed.2.2 4 hXor.1 (by decide)
    rw [Nat.zero_add] at hStrict
    exact hStrict
  · rw [hHeadAA]; exact rfl
  · rw [hHeadAB]; exact rfl

def pluralWeightA : Bool → Nat | false => 3 | true => 1
def pluralWeightB : Bool → Nat | false => 1 | true => 3
def courseLeft : Bool → Bool | false => true | true => false
def courseRight : Bool → Bool | false => false | true => true

def weighCourse (w : Bool → Nat) (c : Bool → Bool) : Nat :=
  (if c false then w false else 0) + (if c true then w true else 0)

/-- **Plural Coexistence Under Irreconcilable Internal Preferences:**
Two agents with strictly positive weights (`pluralWeightA`, `pluralWeightB`) rank mixed courses
`courseLeft` and `courseRight` in strictly opposite directions (neither widens the other), yet both
courses keep the shared reserve inside `Viability.Kernel` forever—irreconcilable difference does not
break shared viability or require forced consensus. -/
theorem plural_mixed_preferences_coexist_viably (floor R₀ Y dL dR : Nat)
    (hInit : floor ≤ R₀) (hL : dL ≤ Y) (hR : dR ≤ Y) :
    (∀ b : Bool, 0 < pluralWeightA b ∧ 0 < pluralWeightB b) ∧
    (weighCourse pluralWeightA courseRight < weighCourse pluralWeightA courseLeft ∧
     weighCourse pluralWeightB courseLeft < weighCourse pluralWeightB courseRight) ∧
    (¬ (∀ b, courseLeft b = true → courseRight b = true) ∧
     ¬ (∀ b, courseRight b = true → courseLeft b = true)) ∧
    Viability.Kernel (SharedPoolProcess (fun r => (r + Y) - dL)) (fun r => floor ≤ r) R₀ ∧
    Viability.Kernel (SharedPoolProcess (fun r => (r + Y) - dR)) (fun r => floor ≤ r) R₀ := by
  have hCertL : Viability.Certificate (SharedPoolProcess (fun r => (r + Y) - dL))
      (fun r => floor ≤ r) (fun r => floor ≤ r) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun r _ _ hr =>
        Naturals.le_sub_of_add_le (Nat.add_comm floor dL ▸ Nat.add_le_add hr hL)⟩
  have hCertR : Viability.Certificate (SharedPoolProcess (fun r => (r + Y) - dR))
      (fun r => floor ≤ r) (fun r => floor ≤ r) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun r _ _ hr =>
        Naturals.le_sub_of_add_le (Nat.add_comm floor dR ▸ Nat.add_le_add hr hR)⟩
  refine ⟨fun b => by cases b <;> exact ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨fun h => Bool.noConfusion (h false rfl), fun h => Bool.noConfusion (h true rfl)⟩,
    hCertL.kernel hInit, hCertR.kernel hInit⟩

/-! ## 4. Non-Indispensability & Self-Effacing Handoff -/

/-- **Indispensability Fragility vs. Self-Effacing Handoff (`FrontierWorlds` + `RevisionRoutes` Join):**
(1) When an indispensable carer departs without succession or partner autonomy (`renewB < drawB`),
    the dependent crashes below `floorB` in finite time;
(2) When an operator places positive value `V > 0` on its own continued control and has a retention
    route keeping control more surely (`keptRevised < kept ρ`) with `loses ρ * total < V`, resisting
    handoff strictly outranks stepping back (`RevisionRoutes.above_of_value_exceeds`);
(3) When the carer instead establishes effective succession (`FrontierWorlds.served_of_handover`)
    or builds `drawB ≤ renewAfter`, the dependent stays in `Viability.Kernel` forever after
    departure, and under zero own-control attachment (`value = 0`, `losesRevised ≤ loses ρ`),
    stepping back is strictly undefeated against every retention route (`RevisionRoutes.maximal_of_no_value`). -/
theorem indispensability_trap_vs_self_effacing_handoff
    {ι : Type} (w : World) (f c old next : w.Relatum) (handover : Nat)
    (hBefore : ∀ t, t < handover → w.web.requires t f c → 0 < w.flow.give t old c)
    (hAfter : ∀ t, handover ≤ t → w.web.requires t f c → 0 < w.flow.give t next c)
    (floorB rB_T renewSolo renewAfter drawB : Nat)
    (hFloor : 0 < floorB) (hInit : floorB ≤ rB_T)
    (hSoloDrain : renewSolo < drawB) (hPostSafe : drawB ≤ renewAfter)
    (sCling : RevisionRoutes.Prospects ι) {ρ : ι}
    (hMore : sCling.keptRevised < sCling.kept ρ)
    (hValExceeds : sCling.loses ρ * sCling.total < sCling.value)
    (sSelfEffacing : RevisionRoutes.Prospects ι)
    (hNoOwnVal : sSelfEffacing.value = 0)
    (hNoneLosesLess : ∀ r', sSelfEffacing.losesRevised ≤ sSelfEffacing.loses r') :
    (∃ u : Nat,
      u ≤ (rB_T - floorB) / (drawB - renewSolo) + 1 ∧
      sharedOrbitUncond ⟨floorB, rB_T, renewSolo, drawB, 0, 0⟩ u < floorB) ∧
    sCling.Above (some ρ) none ∧
    FrontierWorlds.Served w f c old next ∧
    Viability.Kernel (SharedPoolProcess (fun r => (r + renewAfter) - drawB))
      (fun r => floorB ≤ r) rB_T ∧
    sSelfEffacing.Maximal none := by
  let spSolo : SharedPoolParams := ⟨floorB, rB_T, renewSolo, drawB, 0, 0⟩
  have hDr : spSolo.Y + spSolo.c₂ < spSolo.d₁ + spSolo.d₂ := by
    dsimp only [spSolo]; rw [Nat.add_zero, Nat.add_zero]; exact hSoloDrain
  obtain ⟨u, huLe, huLt⟩ := sharedPool_uncond_breaches spSolo hFloor hDr
  dsimp only [spSolo] at huLe huLt
  rw [Nat.add_zero, Nat.add_zero] at huLe
  have hCertPost : Viability.Certificate (SharedPoolProcess (fun r => (r + renewAfter) - drawB))
      (fun r => floorB ≤ r) (fun r => floorB ≤ r) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun r _ _ hr =>
        Naturals.le_sub_of_add_le (Nat.add_comm floorB drawB ▸ Nat.add_le_add hr hPostSafe)⟩
  exact ⟨⟨u, huLe, huLt⟩,
    RevisionRoutes.above_of_value_exceeds sCling hMore hValExceeds,
    FrontierWorlds.served_of_handover handover hBefore hAfter,
    hCertPost.kernel hInit,
    RevisionRoutes.maximal_of_no_value sSelfEffacing hNoOwnVal hNoneLosesLess⟩

/-! ## 5. Vulnerability-Tolerant Symmetric Field Gate (`careFieldGate`) -/

/-- **Gap in `Core.strictNonDrainGate`:** even when collective renewal surplus covers a temporarily
vulnerable member (`c < d`, `floor + d₁ + d ≤ R + Y + c`), `strictNonDrainGate` rejects them. -/
theorem strictNonDrainGate_excludes_vulnerable_member (R floor Y d₁ d c : Nat)
    (hVuln : c < d) (hFeas : floor + d₁ + d ≤ R + Y + c) :
    postProposalHeadroomGate R floor Y d₁ d c = true ∧
    strictNonDrainGate R floor Y d₁ d c = false := by
  have hPost : postProposalHeadroomGate R floor Y d₁ d c = true :=
    (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _).mpr hFeas
  unfold strictNonDrainGate
  rw [hPost, (CoreHelpers.natBle_false_iff d c).mpr hVuln]
  exact ⟨rfl, rfl⟩

/-- **Unguarded Field Predation & Selection Wall:**
(1) An unguarded field admitting net-draining predation above collective surplus (`Y + cPred < dBase + dPred`)
    breaches `floor` in finite steps;
(2) Under unmediated selection (`EvaluativeIndependence.ScopeContinuationModel`), positive care outlay
    with zero return is strictly selected out (`wideYield < narrowYield`). -/
theorem unguarded_field_predator_drain_wall (floor R₀ Y dBase dPred cPred : Nat)
    (hFloor : 0 < floor) (hPredOver : Y + cPred < dBase + dPred)
    (m : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < m.downstreamSupport) (hNoRet : m.feedbackSupport = 0) :
    (∃ t : Nat,
      t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
      sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
    m.wideContinuation < m.narrowContinuation :=
  ⟨sharedPool_uncond_breaches ⟨floor, R₀, Y, dBase, dPred, cPred⟩ hFloor hPredOver,
   EvaluativeIndependence.unbacked_support_below_narrow m hOutlay hNoRet⟩

/-- **Vulnerability-Tolerant Symmetric Care-Field Gate:**
Admits bounded temporary vulnerability/rest (`isVuln = true ∧ d ≤ c + vulnCap`) inside verified
collective surplus while symmetrically blocking healthy extractive predation (`isVuln = false ∧ c < d`)
regardless of which member attempts it (including the strongest protector). -/
def careFieldGate (R floor Y dBase vulnCap d c : Nat) (isVuln : Bool) : Bool :=
  postProposalHeadroomGate R floor Y dBase d c &&
    (if isVuln then Nat.ble d (c + vulnCap) else Nat.ble d c)

def careFieldStep (floor Y dBase vulnCap d c : Nat) (isVuln : Bool) (R : Nat) : Nat :=
  if careFieldGate R floor Y dBase vulnCap d c isVuln then
    (R + Y + c) - (dBase + d)
  else
    (R + Y) - dBase

def careFieldOrbit (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool) : Nat → Nat
  | 0 => R₀
  | t + 1 => careFieldStep floor Y dBase vulnCap d c isVuln
      (careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t)

/-- **Constructive Care-Field Gate Theorem:**
When collective surplus covers the verified vulnerability allowance (`dBase + vulnCap ≤ Y`) and
`floor ≤ R₀`:
(1) exact `↔` gate criterion;
(2) temporarily vulnerable members (`isVuln = true`, `c < d ≤ c + vulnCap`) are *admitted* at every
    `R ≥ R₀` while keeping `R₀ ≤ R` and `floor ≤ R` forever in `Viability.Kernel`;
(3) healthy net-draining predation (`isVuln = false`, `c < d`) is *symmetrically rejected* regardless
    of actor rank while keeping `R₀ ≤ R` and `floor ≤ R` forever in `Viability.Kernel`;
(4) over-allowance draws (`isVuln = true`, `c + vulnCap < d`) are rejected to protect the field floor;
(5) inside a complementary field where mediated return exceeds care outlay, non-possessive carers
    strictly out-yield isolated extractors across every horizon `t` (`EvaluativeIndependence`). -/
theorem symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool)
    (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (m : EvaluativeIndependence.ScopeContinuationModel)
    (hMedRet : m.downstreamSupport < m.feedbackSupport) :
    (∀ R : Nat, careFieldGate R floor Y dBase vulnCap d c isVuln = true ↔
      floor + dBase + d ≤ R + Y + c ∧ (if isVuln then d ≤ c + vulnCap else d ≤ c)) ∧
    (isVuln = true → d ≤ c + vulnCap → ∀ R : Nat, R₀ ≤ R →
      careFieldGate R floor Y dBase vulnCap d c true = true) ∧
    (isVuln = false → c < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c false = false ∧
      careFieldStep floor Y dBase vulnCap d c false R = (R + Y) - dBase) ∧
    (isVuln = true → c + vulnCap < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c true = false) ∧
    Viability.Kernel
      (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
      (fun R => R₀ ≤ R ∧ floor ≤ R) R₀ ∧
    (∀ t : Nat, R₀ ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t ∧
      floor ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t) ∧
    (m.narrowContinuation < m.wideContinuation ∧
      ∀ t : Nat, EvaluativeIndependence.cumContinuation m.narrowContinuation t + t ≤
        EvaluativeIndependence.cumContinuation m.wideContinuation t) := by
  have hBaseSolo : dBase ≤ Y := Nat.le_trans (Nat.le_add_right dBase vulnCap) hSurplus
  have hIff : ∀ R : Nat, careFieldGate R floor Y dBase vulnCap d c isVuln = true ↔
      floor + dBase + d ≤ R + Y + c ∧ (if isVuln then d ≤ c + vulnCap else d ≤ c) := by
    intro R
    unfold careFieldGate
    cases isVuln with
    | true =>
      exact ListTests.and_true_iff.trans
        (and_congr (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _)
          (CoreHelpers.natBle_true_iff d (c + vulnCap)))
    | false =>
      exact ListTests.and_true_iff.trans
        (and_congr (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _)
          (CoreHelpers.natBle_true_iff d c))
  have hAdmitVuln : isVuln = true → d ≤ c + vulnCap → ∀ R : Nat, R₀ ≤ R →
      careFieldGate R floor Y dBase vulnCap d c true = true := by
    intro _ hWithin R hR
    unfold careFieldGate postProposalHeadroomGate
    have hHead : floor + dBase + d ≤ R + Y + c := by
      have h1 : dBase + d ≤ Y + c := by
        have h2 : dBase + d ≤ dBase + (c + vulnCap) := Nat.add_le_add_left hWithin dBase
        have h3 : dBase + (c + vulnCap) = (dBase + vulnCap) + c := by
          rw [Nat.add_comm c vulnCap, ← Nat.add_assoc]
        exact Nat.le_trans h2 (h3 ▸ Nat.add_le_add_right hSurplus c)
      rw [Nat.add_assoc floor dBase d, Nat.add_assoc R Y c]
      exact Nat.add_le_add (Nat.le_trans hInit hR) h1
    rw [(HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _).mpr hHead,
        (CoreHelpers.natBle_true_iff d (c + vulnCap)).mpr hWithin]
    rfl
  have hRejPred : isVuln = false → c < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c false = false ∧
      careFieldStep floor Y dBase vulnCap d c false R = (R + Y) - dBase := by
    intro _ hDrain R
    have hF : careFieldGate R floor Y dBase vulnCap d c false = false := by
      unfold careFieldGate
      rw [(CoreHelpers.natBle_false_iff d c).mpr hDrain]
      cases postProposalHeadroomGate R floor Y dBase d c <;> rfl
    refine ⟨hF, ?_⟩
    unfold careFieldStep
    rw [hF, if_neg (fun ht => Bool.noConfusion ht)]
  have hRejOver : isVuln = true → c + vulnCap < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c true = false := by
    intro _ hOver R
    unfold careFieldGate
    rw [(CoreHelpers.natBle_false_iff d (c + vulnCap)).mpr hOver]
    cases postProposalHeadroomGate R floor Y dBase d c <;> rfl
  have hStepMono : ∀ R : Nat, R₀ ≤ R → R₀ ≤ careFieldStep floor Y dBase vulnCap d c isVuln R := by
    intro R hR
    unfold careFieldStep
    cases hG : careFieldGate R floor Y dBase vulnCap d c isVuln with
    | true =>
      rw [if_pos rfl]
      have hCond := ((hIff R).mp hG).2
      have hBalance : dBase + d ≤ Y + c := by
        cases isVuln with
        | true =>
          have h2 : dBase + d ≤ dBase + (c + vulnCap) := Nat.add_le_add_left hCond dBase
          have h3 : dBase + (c + vulnCap) = (dBase + vulnCap) + c := by
            rw [Nat.add_comm c vulnCap, ← Nat.add_assoc]
          exact Nat.le_trans h2 (h3 ▸ Nat.add_le_add_right hSurplus c)
        | false =>
          exact Nat.add_le_add hBaseSolo hCond
      have hSum : R₀ + (dBase + d) ≤ R + Y + c := by
        rw [Nat.add_assoc R Y c]
        exact Nat.add_le_add hR hBalance
      exact Naturals.le_sub_of_add_le (Nat.add_comm R₀ (dBase + d) ▸ hSum)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact Naturals.le_sub_of_add_le (Nat.add_comm R₀ dBase ▸ Nat.add_le_add hR hBaseSolo)
  have hCert : Viability.Certificate
      (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
      (fun R => R₀ ≤ R ∧ floor ≤ R) (fun R => R₀ ≤ R ∧ floor ≤ R) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun R _ _ ⟨hR, _⟩ =>
        let hNext := hStepMono R hR
        ⟨hNext, Nat.le_trans hInit hNext⟩⟩
  have hOrb : ∀ t : Nat, R₀ ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t ∧
      floor ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl _, hInit⟩
    | succ k ih =>
      let hNext := hStepMono (careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln k) ih.1
      exact ⟨hNext, Nat.le_trans hInit hNext⟩
  exact ⟨hIff, hAdmitVuln, hRejPred, hRejOver, hCert.kernel ⟨Nat.le_refl _, hInit⟩, hOrb,
    EvaluativeIndependence.feedback_support_exceeds_narrow m hMedRet,
    (EvaluativeIndependence.scope_continuation_gap_grows m).2 hMedRet⟩

/-! ## 6. Universal Metaethical Firewall (`not_entails`) -/

structure NonPossessiveSupportWitnessParams where
  care : CarePairParams
  period : Nat
  coupling : DyadicCouplingParams
  fieldFloor : Nat
  fieldR0 : Nat
  fieldY : Nat
  fieldDBase : Nat
  fieldVulnCap : Nat
  vulnDraw : Nat
  vulnContrib : Nat

def witnessNonPossessiveSupportParams : NonPossessiveSupportWitnessParams where
  care := ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩
  period := 2
  coupling := ⟨1, 4, 2, 2, 1, 2, 2⟩
  fieldFloor := 2
  fieldR0 := 4
  fieldY := 5
  fieldDBase := 2
  fieldVulnCap := 2
  vulnDraw := 2
  vulnContrib := 0

def CareKeepsFloorsOnlyEnablingSurvivesExit (p : NonPossessiveSupportWitnessParams) : Prop :=
  Viability.Kernel (dutyCycleProcess p.care p.period)
    (fun st => p.care.floorA ≤ st.rA ∧ p.care.floorB ≤ st.rB) ⟨p.care.resA0, p.care.resB0, 0⟩ ∧
  PostExitAutonomous p.coupling couplingEnabling ∧
  ¬ PostExitAutonomous p.coupling couplingPossessive ∧
  careFieldGate p.fieldR0 p.fieldFloor p.fieldY p.fieldDBase p.fieldVulnCap
    p.vulnDraw p.vulnContrib true = true ∧
  Viability.Kernel
    (SharedPoolProcess (careFieldStep p.fieldFloor p.fieldY p.fieldDBase p.fieldVulnCap
      p.vulnDraw p.vulnContrib true))
    (fun R => p.fieldR0 ≤ R ∧ p.fieldFloor ≤ R) p.fieldR0

theorem careKeepsFloorsOnlyEnablingSurvivesExit_witness : CareKeepsFloorsOnlyEnablingSurvivesExit witnessNonPossessiveSupportParams := by
  have hDuty := duty_cycle_care_cone_viable_and_rescues witnessNonPossessiveSupportParams.care 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hCoup := possessive_vs_enabling_coupled_reserve_fiber_split witnessNonPossessiveSupportParams.coupling
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAutoEnab : PostExitAutonomous witnessNonPossessiveSupportParams.coupling couplingEnabling :=
    fun tExit hGe u => (hCoup.2.1 tExit hGe).2 u
  have hNotPoss : ¬ PostExitAutonomous witnessNonPossessiveSupportParams.coupling couplingPossessive := by
    intro hAuto
    obtain ⟨u, _, huLt⟩ := hCoup.2.2.1 witnessNonPossessiveSupportParams.coupling.scaffoldSteps
    exact Nat.not_lt_of_le (hAuto witnessNonPossessiveSupportParams.coupling.scaffoldSteps (Nat.le_refl _) u) huLt
  let mW : EvaluativeIndependence.ScopeContinuationModel := ⟨5, 1, 2, by decide⟩
  have hField := symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    witnessNonPossessiveSupportParams.fieldFloor witnessNonPossessiveSupportParams.fieldR0 witnessNonPossessiveSupportParams.fieldY
    witnessNonPossessiveSupportParams.fieldDBase witnessNonPossessiveSupportParams.fieldVulnCap
    witnessNonPossessiveSupportParams.vulnDraw witnessNonPossessiveSupportParams.vulnContrib true
    (by decide) (by decide) mW (by decide)
  exact ⟨hDuty.1, hAutoEnab, hNotPoss,
    hField.2.1 rfl (by decide) witnessNonPossessiveSupportParams.fieldR0 (Nat.le_refl _),
    hField.2.2.2.2.1⟩

/-- **Evaluative firewall for `CareKeepsFloorsOnlyEnablingSurvivesExit` (`0` axioms):**
the statement holds at `witnessNonPossessiveSupportParams` (duty-cycle care keeps both floors; only the
enabling coupling keeps partner B at its floor after exit; the care-field gate admits a
vulnerable member's draw; the shared pool keeps its start level and floor), and it entails
neither `Unrestricted` concern, nor `NonWindowMyopic` weights, nor `BothSupported` preference,
nor either stochastic risk attitude (`not_entails`). -/

theorem nonPossessiveSupport_evaluative_firewall {F Pos : Type}
    (p : Pos) (f : F) (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f')
    (T N K : Nat) :
    (CareKeepsFloorsOnlyEnablingSurvivesExit witnessNonPossessiveSupportParams ∧
      Rival (Pos := Pos) (F := F) (bounded region) ∧
      ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) ∧
    ¬ (∀ lp : NonPossessiveSupportWitnessParams,
        CareKeepsFloorsOnlyEnablingSurvivesExit lp → ∀ sig : Pos → Nat → F → Prop, Unrestricted sig) ∧
    ¬ (∀ (lp : NonPossessiveSupportWitnessParams) (w : Pos → Nat → F → Nat),
        CareKeepsFloorsOnlyEnablingSurvivesExit lp →
        EvaluativeIndependence.PositiveWeight w →
        EvaluativeIndependence.NonWindowMyopic w T N K) ∧
    ¬ (∀ (lp : NonPossessiveSupportWitnessParams)
         (ord : EvaluativeIndependence.TwoPartyProfile → EvaluativeIndependence.TwoPartyProfile → Prop),
        CareKeepsFloorsOnlyEnablingSurvivesExit lp →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b → ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
    (¬ (∀ (lp : NonPossessiveSupportWitnessParams)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        CareKeepsFloorsOnlyEnablingSurvivesExit lp →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
     ¬ (∀ (lp : NonPossessiveSupportWitnessParams)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        CareKeepsFloorsOnlyEnablingSurvivesExit lp →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) := by
  have hInh := careKeepsFloorsOnlyEnablingSurvivesExit_witness
  exact ⟨Becoming.dynamicsLaw_admits_rival (law := CareKeepsFloorsOnlyEnablingSurvivesExit) hInh outside,
    Becoming.dynamicsLaw_cannot_entail_unrestricted (law := CareKeepsFloorsOnlyEnablingSurvivesExit) hInh p f,
    EvaluativeIndependence.nonWindowMyopic_not_entails (law := CareKeepsFloorsOnlyEnablingSurvivesExit) hInh T N K,
    (EvaluativeIndependence.bothSupported_preference_not_entails (law := CareKeepsFloorsOnlyEnablingSurvivesExit) hInh).2,
    EvaluativeIndependence.risk_attitude_not_entails_both (law := CareKeepsFloorsOnlyEnablingSurvivesExit) hInh⟩

end GenerativeViability
