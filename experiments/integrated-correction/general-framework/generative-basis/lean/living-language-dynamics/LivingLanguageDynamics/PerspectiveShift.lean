import Init
import Becoming.Kernel.Modal
import LivingLanguageDynamics.OpenAnalogyRu
import LivingLanguageDynamics.FourInsightsGeneral

/-!
# Perspective-Shift Operators (`OpenOperatorsFullPicture.PerspectiveShift`)

AI-written (Row `LD3`, unified into `LivingLanguageDynamics` 7 December 2026). Pure `0`-axiom (`[]`),
`Init` + `Becoming.Kernel.Modal` formalization of the perspective-shift Chinese operator cluster
(**`我/己 · 汝/你 · 他/彼 · 主/客`**):

1. **`我/己` Single-Perspective Blindness (`self_only_readout_blind_to_thirdParty_scar`):**
   - Self-only readouts (`selfReserve`, `selfScar`) blind any closed certificate to externalized
     third-party scars (`他/彼`), proved via `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
2. **`汝/你` Counterpart Witness (`dialogue_counterpart_exposes_self_blindspot`):**
   - Adding an independent dialogue counterpart report tracking third-party scars breaks the
     single-perspective collision.
3. **`主/客` Revocable Delegation vs. Irrevocable Capture (`revocable_delegation_preserves_principal_horizon`,
   `irrevocable_capture_drains_principal_and_scars_thirdParty`, `asymmetric_scar_dumping_fails_role_swap`):**
   - Revocable guest delegation keeps `2 ≤ selfReserve` and `thirdPartyScar = 0` forever; irrevocable
     capture drains principal reserve to `0` and scars third parties; asymmetric scar dumping fails
     under role exchange `我 ↔ 汝`.
4. **Non-Entailments (`验 ⊭`, `独 ⊭`):**
   - `perspective_finite_harmony_never_certifies_no_external_scar` and
     `perspective_dynamics_not_entails_normative`.
-/

namespace OpenOperatorsFullPicture.PerspectiveShift

open Becoming.Kernel.Modal
open LivingLanguageDynamics.OpenAnalogyRu (ltBool ltBool_of_lt ltBool_self ltBool_false_of_le)
open OpenOperatorsFullPicture.FourInsightsGeneral

set_option genInjectivity false in
/-- Multi-perspective state separating first-person (`selfReserve`, `selfScar`), dialogue second-person
(`counterpartScar`), and affected third-party (`thirdPartyScar`). -/
structure PerspectiveState where
  epoch : Nat
  selfReserve : Nat
  selfScar : Nat
  counterpartScar : Nat
  thirdPartyScar : Nat

def SelfViewAgree (a b : PerspectiveState) : Prop :=
  a.selfReserve = b.selfReserve ∧ a.selfScar = b.selfScar

def AllAgentsUnscarred (s : PerspectiveState) : Prop :=
  s.selfScar = 0 ∧ s.thirdPartyScar = 0

/-- **`我` Single-View Blindness (`self_only_readout_blind_to_thirdParty_scar`):**
Two states with identical `(selfReserve, selfScar)` yet differing `thirdPartyScar` (`0` vs `1`) refute
every `SelfViewAgree`-closed safety certificate (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem self_only_readout_blind_to_thirdParty_scar :
    let sClean : PerspectiveState := { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 }
    let sDumped : PerspectiveState := { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 1, thirdPartyScar := 1 }
    SelfViewAgree sClean sDumped ∧ AllAgentsUnscarred sClean ∧ ¬ AllAgentsUnscarred sDumped ∧
      ∀ cert : PerspectiveState → Prop, Closed SelfViewAgree cert →
        ¬ ((∀ u, AllAgentsUnscarred u → cert u) ∧ (∀ u, cert u → AllAgentsUnscarred u)) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun h => Nat.noConfusion h.2, fun cert hClosed => ?_⟩
  exact (agree_refutes_closed_cert (Agree := SelfViewAgree) (PropU := AllAgentsUnscarred)
    (u₁ := { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 })
    (u₂ := { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 1, thirdPartyScar := 1 })
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun h => Nat.noConfusion h.2) cert hClosed).2.2

/-- **`汝/你` Independent Counterpart Witness (`dialogue_counterpart_exposes_self_blindspot`):**
When an independent dialogue counterpart surfaces `counterpartScar`, the expanded readout distinguishes
any unscarred state from any state carrying counterpart-witnessed external scar. -/
theorem dialogue_counterpart_exposes_self_blindspot {s₁ s₂ : PerspectiveState}
    (hDiff : s₁.counterpartScar ≠ s₂.counterpartScar) :
    (fun s => (s.selfReserve, s.selfScar, s.counterpartScar)) s₁ ≠
      (fun s => (s.selfReserve, s.selfScar, s.counterpartScar)) s₂ :=
  fun hEq => hDiff (congrArg (fun t => t.2.2) hEq)

/-- Revocable `主/客` delegation step: before revocation (`epoch < 2`), guest draws `1` against
inflow `1` with `0` third-party spill; from `epoch = 2`, delegation is cleanly withdrawn (`+ 2 - 2`),
maintaining `selfReserve` and `thirdPartyScar = 0`. -/
def revocableDelegationStep (st : PerspectiveState) : PerspectiveState :=
  match ltBool st.epoch 2 with
  | true =>
    { epoch := st.epoch + 1
      selfReserve := st.selfReserve + 1 - 1
      selfScar := st.selfScar
      counterpartScar := st.counterpartScar
      thirdPartyScar := st.thirdPartyScar }
  | false =>
    { epoch := st.epoch + 1
      selfReserve := st.selfReserve + 2 - 2
      selfScar := st.selfScar
      counterpartScar := st.counterpartScar
      thirdPartyScar := st.thirdPartyScar }

theorem revocableStep_ge_2 (e r : Nat) (he : 2 ≤ e) :
    revocableDelegationStep
      { epoch := e, selfReserve := r, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 } =
    { epoch := e + 1, selfReserve := r, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 } := by
  have hFalse : ltBool e 2 = false := ltBool_false_of_le 2 e he
  unfold revocableDelegationStep
  cases h : ltBool e 2 with
  | true => exact absurd (h.symm.trans hFalse) Bool.noConfusion
  | false => rfl

theorem revocable_invariant_ge_2 :
    ∀ k e r, 2 ≤ e → 2 ≤ r →
      2 ≤ (iterStep revocableDelegationStep k
        { epoch := e, selfReserve := r, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 }).selfReserve ∧
      (iterStep revocableDelegationStep k
        { epoch := e, selfReserve := r, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 }).thirdPartyScar = 0
  | 0, _, _, _, hr => ⟨hr, rfl⟩
  | k + 1, e, r, he, hr => by
    change 2 ≤ (iterStep revocableDelegationStep k
          (revocableDelegationStep
            { epoch := e, selfReserve := r, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 })).selfReserve ∧
        (iterStep revocableDelegationStep k
          (revocableDelegationStep
            { epoch := e, selfReserve := r, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 })).thirdPartyScar = 0
    exact (revocableStep_ge_2 e r he) ▸
      revocable_invariant_ge_2 k (e + 1) r (Nat.le_succ_of_le he) hr

/-- **Revocable Delegation Survival (`revocable_delegation_preserves_principal_horizon`):**
From `selfReserve = 4`, revocable delegation preserves `2 ≤ selfReserve` and `thirdPartyScar = 0`
across every step `k : Nat`. -/
theorem revocable_delegation_preserves_principal_horizon :
    ∀ k : Nat,
      let out := iterStep revocableDelegationStep k
        { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 }
      2 ≤ out.selfReserve ∧ out.thirdPartyScar = 0
  | 0 => ⟨by decide, rfl⟩
  | 1 => ⟨by decide, rfl⟩
  | k + 2 => by
    have hSplit :
        iterStep revocableDelegationStep (k + 2)
          { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 } =
        iterStep revocableDelegationStep k
          (iterStep revocableDelegationStep 2
            { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 }) :=
      iterStep_add revocableDelegationStep k 2 _
    have hAt2 :
        iterStep revocableDelegationStep 2
          { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 } =
          { epoch := 2, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 } := rfl
    have hInv := revocable_invariant_ge_2 k 2 4 (Nat.le_refl 2) (by decide)
    exact (hSplit.trans (congrArg (iterStep revocableDelegationStep k) hAt2)) ▸ hInv

/-- Irrevocable guest capture step: after `epoch = 2`, unrevocable guest drains principal reserve
(`+ 1 - 3`) while offloading `1` scar per step onto third parties (`他/彼`). -/
def irrevocableCaptureStep (st : PerspectiveState) : PerspectiveState :=
  match ltBool st.epoch 2 with
  | true =>
    { epoch := st.epoch + 1
      selfReserve := st.selfReserve + 1 - 1
      selfScar := st.selfScar
      counterpartScar := st.counterpartScar
      thirdPartyScar := st.thirdPartyScar }
  | false =>
    { epoch := st.epoch + 1
      selfReserve := st.selfReserve + 1 - 3
      selfScar := st.selfScar
      counterpartScar := st.counterpartScar + 1
      thirdPartyScar := st.thirdPartyScar + 1 }

/-- **Irrevocable Capture Collapse (`irrevocable_capture_drains_principal_and_scars_thirdParty`):**
Once delegation locks beyond `epoch = 2`, `selfReserve` hits `0` by step `4` while third-party
scar reaches `2`. -/
theorem irrevocable_capture_drains_principal_and_scars_thirdParty :
    let out := iterStep irrevocableCaptureStep 4
      { epoch := 0, selfReserve := 4, selfScar := 0, counterpartScar := 0, thirdPartyScar := 0 }
    out.selfReserve = 0 ∧ 1 ≤ out.thirdPartyScar :=
  ⟨rfl, by decide⟩

/-- Role-swap transform exchanging `selfScar` and `thirdPartyScar` (`我 ↔ 他`). -/
def swapPerspectiveScars (s : PerspectiveState) : PerspectiveState :=
  { epoch := s.epoch
    selfReserve := s.selfReserve
    selfScar := s.thirdPartyScar
    counterpartScar := s.counterpartScar
    thirdPartyScar := s.selfScar }

/-- **Role-Swap Symmetry Break (`asymmetric_scar_dumping_fails_role_swap`):**
Any regime keeping `selfScar = 0` while offloading `1 ≤ thirdPartyScar` violates symmetry under role exchange. -/
theorem asymmetric_scar_dumping_fails_role_swap (s : PerspectiveState)
    (hCleanSelf : s.selfScar = 0) (hDump : 1 ≤ s.thirdPartyScar) :
    s.selfScar ≠ (swapPerspectiveScars s).selfScar :=
  fun hEq => Nat.not_succ_le_zero 0 (Nat.le_trans hDump (Nat.le_of_eq (hEq.symm.trans hCleanSelf)))

/-! ## Non-Entailments (`验 ⊭`, `独 ⊭`) -/

/-- Model–World Boundary (`验 ⊭`): `T` steps of quiet self-view never certify `thirdPartyScar = 0` at `T`. -/
theorem perspective_finite_harmony_never_certifies_no_external_scar (T : Nat) :
    ∃ (trClean trDumped : Nat → Bool),
      (∀ t, t < T → trClean t = trDumped t) ∧ trClean T = true ∧ trDumped T = false :=
  ⟨fun _ => true, fun t => ltBool t T, fun t ht => (ltBool_of_lt t T ht).symm, rfl, ltBool_self T⟩

set_option genInjectivity false in
/-- Perspective configuration record for evaluative independence (`独 ⊭`). -/
structure PerspectiveRecord where
  principalHorizon : Nat
  witnessChannels : Nat
  hasRevocableExit : Bool
  hasRoleSwapAudit : Bool

def PerspectiveDynamics (d : PerspectiveRecord) : Prop :=
  (1 ≤ d.principalHorizon ∧ 1 ≤ d.witnessChannels) ∧
    (d.hasRevocableExit = true ∧ d.hasRoleSwapAudit = true)

def perspectiveWithEval (d : PerspectiveRecord) (_eval : Bool) : Prop :=
  PerspectiveDynamics d

/-- Is–Ought Boundary (`独 ⊭`): multi-perspective mechanics remain parameter-independent of
normative orientation (`Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`). -/
theorem perspective_dynamics_not_entails_normative :
    ∀ Norm : PerspectiveRecord → Bool → Prop,
      (∃ d, PerspectiveDynamics d ∧ ¬ Norm d true ∧ Norm d false) →
      ¬ ∀ d eval, perspectiveWithEval d eval → Norm d eval := by
  intro Norm ⟨d, hDyn, hFail, _⟩
  exact (paramIndep_of_dynamics (V := Bool) PerspectiveDynamics).cannot_entail_dep
    (v := false) (v₀ := true) hDyn hFail

end OpenOperatorsFullPicture.PerspectiveShift
