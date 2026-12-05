import GenerativeViability.HoldBeforeSteeringTheory

/-!
# Parametric OrderedFlowSpec Pillar II (`GenerativeViability.HoldBeforeSteeringOrdered`)

Split leaf for `GenerativeViability.HoldBeforeSteering`: Pillar II `OrderedFlowSpec`.
-/

namespace GenerativeViability.HoldBeforeSteering

open Becoming
open Becoming.EndogenousHeadroomDP
open GenerativeViability.Core
open GenerativeViability.ReserveCoupledReading

/-! ## 8b. Parametric Cross-Substrate Pillar II (`OrderedFlowSpec`) -/

structure OrderedFlowSpec (V : Type) where
  scale : Viability.OrderedScale V
  floor : V
  lag : Nat
  dFast : V
  dHold : V
  dSafe : V
  dGate : V
  renewSafe : V
  obsBurden : V
  ifaceDraw : V
  disturbDraw : V
  stepRes : V → V → V → V
  iterAdd : Nat → V → V
  add_comm : ∀ a b : V, scale.add a b = scale.add b a
  add_assoc : ∀ a b c : V, scale.add (scale.add a b) c = scale.add a (scale.add b c)
  iterAdd_zero : ∀ d : V, iterAdd 0 d = scale.zero
  iterAdd_succ : ∀ n : Nat, ∀ d : V, iterAdd (n + 1) d = scale.add (iterAdd n d) d
  iterAdd_add_le : ∀ n : Nat, ∀ a b : V,
    scale.le (scale.add (iterAdd n a) (iterAdd n b)) (iterAdd n (scale.add a b))
  iterAdd_mono : ∀ n : Nat, ∀ {a b : V}, scale.le a b → scale.le (iterAdd n a) (iterAdd n b)
  step_preserves : ∀ r b renew draw : V,
    scale.le draw renew → scale.le b r → scale.le b (stepRes r renew draw)
  step_consume : ∀ r rem d : V,
    scale.le (scale.add rem d) r → scale.le rem (stepRes r scale.zero d)
  dFast_nonneg : scale.le scale.zero dFast
  dHold_nonneg : scale.le scale.zero dHold
  dGate_nonneg : scale.le scale.zero dGate
  obs_nonneg : scale.le scale.zero obsBurden
  iface_nonneg : scale.le scale.zero ifaceDraw
  disturb_nonneg : scale.le scale.zero disturbDraw

structure ScaleFlowState (V : Type) where
  mode : Fin 3
  remLag : Nat
  res : V

def scaleTotalObsTerm {V : Type} (spec : OrderedFlowSpec V) : V :=
  spec.scale.add spec.obsBurden (spec.scale.add spec.ifaceDraw spec.disturbDraw)

def scaleHoldTotalDraw {V : Type} (spec : OrderedFlowSpec V) : V :=
  spec.scale.add
    (spec.scale.add spec.dFast (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
    (scaleTotalObsTerm spec)

def scaleSteerTotalDraw {V : Type} (spec : OrderedFlowSpec V) : V :=
  spec.scale.add
    (spec.scale.add (spec.iterAdd spec.lag spec.dFast) spec.dGate)
    (scaleTotalObsTerm spec)

def scaleHoldStep {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : ScaleFlowState V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩
    | 1 => ⟨f3_2, 0, spec.stepRes st.res spec.scale.zero
        (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec))⟩
    | k + 2 => ⟨f3_1, k + 1, spec.stepRes st.res spec.scale.zero spec.dFast⟩
  | 1 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩
    | 1 => ⟨f3_2, 0, spec.stepRes st.res spec.scale.zero
        (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec))⟩
    | k + 2 => ⟨f3_1, k + 1, spec.stepRes st.res spec.scale.zero spec.dHold⟩
  | _ => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩

def scaleSteerStep {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : ScaleFlowState V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩
    | 1 => ⟨f3_2, 0, spec.stepRes st.res spec.scale.zero
        (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec))⟩
    | k + 2 => ⟨f3_0, k + 1, spec.stepRes st.res spec.scale.zero spec.dFast⟩
  | _ => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩

def scaleFlowProcess {V : Type} (step : ScaleFlowState V → ScaleFlowState V) :
    Generative.Process (ScaleFlowState V) Unit :=
  Viability.disturbed (fun st (_ : Unit) => step st) (fun _ => True)

def scaleFlowOrbit {V : Type} (step : ScaleFlowState V → ScaleFlowState V)
    (s₀ : ScaleFlowState V) : Nat → ScaleFlowState V
  | 0 => s₀
  | t + 1 => step (scaleFlowOrbit step s₀ t)

theorem scaleFlowOrbit_shift {V : Type} (step : ScaleFlowState V → ScaleFlowState V)
    (s₀ : ScaleFlowState V) :
    ∀ t : Nat, scaleFlowOrbit step s₀ (t + 1) = scaleFlowOrbit step (step s₀) t
  | 0 => rfl
  | t + 1 => congrArg step (scaleFlowOrbit_shift step s₀ t)

theorem kernel_scaleFlowOrbit {V : Type} (step : ScaleFlowState V → ScaleFlowState V)
    (guard : ScaleFlowState V → Prop) :
    ∀ (t : Nat) (s₀ : ScaleFlowState V),
      Viability.Kernel (scaleFlowProcess step) guard s₀ →
      guard (scaleFlowOrbit step s₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, s₀, hK => by
    rw [scaleFlowOrbit_shift]
    exact kernel_scaleFlowOrbit step guard t (step s₀)
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

def scaleHoldRequired {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => spec.scale.zero
    | 1 => spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec)
    | k + 2 => spec.scale.add
        (spec.scale.add spec.dFast (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec)
  | 1 =>
    match st.remLag with
    | 0 => spec.scale.zero
    | k + 1 => spec.scale.add
        (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
        (scaleTotalObsTerm spec)
  | _ => spec.scale.zero

def scaleHoldInv {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : Prop :=
  spec.scale.le (spec.scale.add spec.floor (scaleHoldRequired spec st)) st.res

def scaleSteerRequired {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => spec.scale.zero
    | k + 1 => spec.scale.add
        (spec.scale.add (spec.iterAdd (k + 1) spec.dFast) spec.dGate)
        (scaleTotalObsTerm spec)
  | _ => spec.scale.zero

def scaleSteerInv {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : Prop :=
  spec.scale.le (spec.scale.add spec.floor (scaleSteerRequired spec st)) st.res

theorem scale_add_nonneg {V : Type} (M : Viability.OrderedScale V) {a b : V}
    (ha : M.le M.zero a) (hb : M.le M.zero b) : M.le M.zero (M.add a b) := by
  have h := M.add_le_add ha hb
  rwa [M.zero_add] at h

theorem scale_iterAdd_nonneg {V : Type} (spec : OrderedFlowSpec V) {d : V}
    (hd : spec.scale.le spec.scale.zero d) :
    ∀ n : Nat, spec.scale.le spec.scale.zero (spec.iterAdd n d)
  | 0 => by rw [spec.iterAdd_zero]; exact spec.scale.le_refl _
  | n + 1 => by
    rw [spec.iterAdd_succ]
    exact scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec hd n) hd

theorem scaleTotalObsTerm_nonneg {V : Type} (spec : OrderedFlowSpec V) :
    spec.scale.le spec.scale.zero (scaleTotalObsTerm spec) :=
  scale_add_nonneg spec.scale spec.obs_nonneg
    (scale_add_nonneg spec.scale spec.iface_nonneg spec.disturb_nonneg)

theorem scaleHoldRequired_nonneg {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) :
    spec.scale.le spec.scale.zero (scaleHoldRequired spec st) := by
  unfold scaleHoldRequired
  cases st.mode.val with
  | zero =>
    cases st.remLag with
    | zero => exact spec.scale.le_refl _
    | succ r1 =>
      cases r1 with
      | zero =>
        exact scale_add_nonneg spec.scale
          (scale_add_nonneg spec.scale spec.dFast_nonneg spec.dGate_nonneg)
          (scaleTotalObsTerm_nonneg spec)
      | succ k =>
        exact scale_add_nonneg spec.scale
          (scale_add_nonneg spec.scale spec.dFast_nonneg
            (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (k + 1)) spec.dGate_nonneg))
          (scaleTotalObsTerm_nonneg spec)
  | succ m1 =>
    cases m1 with
    | zero =>
      cases st.remLag with
      | zero => exact spec.scale.le_refl _
      | succ k =>
        exact scale_add_nonneg spec.scale
          (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (k + 1)) spec.dGate_nonneg)
          (scaleTotalObsTerm_nonneg spec)
    | succ _ => exact spec.scale.le_refl _

theorem scaleSteerRequired_nonneg {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) :
    spec.scale.le spec.scale.zero (scaleSteerRequired spec st) := by
  unfold scaleSteerRequired
  cases st.mode.val with
  | zero =>
    cases st.remLag with
    | zero => exact spec.scale.le_refl _
    | succ k =>
      exact scale_add_nonneg spec.scale
        (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dFast_nonneg (k + 1)) spec.dGate_nonneg)
        (scaleTotalObsTerm_nonneg spec)
  | succ _ => exact spec.scale.le_refl _

theorem scaleHoldInv_certificate {V : Type} (spec : OrderedFlowSpec V)
    (hSafe : spec.scale.le spec.dSafe spec.renewSafe) :
    Viability.Certificate (scaleFlowProcess (scaleHoldStep spec))
      (fun st => spec.scale.le spec.floor st.res) (scaleHoldInv spec) := by
  refine ⟨fun st hInv => ?_, fun st _ st' hStep hInv => ?_⟩
  · have hGe : spec.scale.le spec.floor (spec.scale.add spec.floor (scaleHoldRequired spec st)) := by
      have h := spec.scale.add_le_add (spec.scale.le_refl spec.floor) (scaleHoldRequired_nonneg spec st)
      rwa [spec.scale.add_zero] at h
    exact spec.scale.le_trans hGe hInv
  · rcases hStep with ⟨_, rfl⟩
    rcases st with ⟨mode, remLag, res⟩
    unfold scaleHoldInv scaleHoldRequired at hInv
    unfold scaleHoldInv scaleHoldRequired scaleHoldStep
    dsimp only at hInv ⊢
    cases hm : mode.val with
    | zero =>
      rw [hm] at hInv
      cases remLag with
      | zero =>
        dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
      | succ rem1 =>
        cases rem1 with
        | zero =>
          dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
          rw [spec.scale.add_zero]
          exact spec.step_consume res spec.floor
            (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec)) hInv
        | succ k =>
          dsimp only [scaleHoldRequired, f3_1] at hInv ⊢
          have hRearr : spec.scale.add
              (spec.scale.add spec.floor
                (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
                  (scaleTotalObsTerm spec)))
              spec.dFast =
              spec.scale.add spec.floor
                (spec.scale.add
                  (spec.scale.add spec.dFast
                    (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate))
                  (scaleTotalObsTerm spec)) := by
            rw [spec.add_assoc spec.floor _ spec.dFast,
                spec.add_comm _ spec.dFast,
                ← spec.add_assoc spec.dFast _ (scaleTotalObsTerm spec),
                ← spec.add_assoc]
          exact spec.step_consume res _ spec.dFast (hRearr.symm ▸ hInv)
    | succ m1 =>
      cases m1 with
      | zero =>
        rw [hm] at hInv
        cases remLag with
        | zero =>
          dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
          rw [spec.scale.add_zero] at hInv ⊢
          exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
        | succ rem1 =>
          cases rem1 with
          | zero =>
            dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
            rw [spec.scale.add_zero]
            have h1 : spec.iterAdd 1 spec.dHold = spec.dHold := by
              rw [spec.iterAdd_succ 0 spec.dHold, spec.iterAdd_zero, spec.scale.zero_add]
            rw [h1] at hInv
            exact spec.step_consume res spec.floor
              (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec)) hInv
          | succ k =>
            dsimp only [scaleHoldRequired, f3_1] at hInv ⊢
            have hRearr : spec.scale.add
                (spec.scale.add spec.floor
                  (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
                    (scaleTotalObsTerm spec)))
                spec.dHold =
                spec.scale.add spec.floor
                  (spec.scale.add
                    (spec.scale.add (spec.iterAdd (k + 2) spec.dHold) spec.dGate)
                    (scaleTotalObsTerm spec)) := by
              rw [spec.add_assoc spec.floor _ spec.dHold,
                  spec.add_assoc _ (scaleTotalObsTerm spec) spec.dHold,
                  spec.add_comm (scaleTotalObsTerm spec) spec.dHold,
                  ← spec.add_assoc _ spec.dHold (scaleTotalObsTerm spec),
                  spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dGate spec.dHold,
                  spec.add_comm spec.dGate spec.dHold,
                  ← spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dHold spec.dGate,
                  ← spec.iterAdd_succ (k + 1) spec.dHold]
            exact spec.step_consume res _ spec.dHold (hRearr.symm ▸ hInv)
      | succ m2 =>
        have hm2 : mode = f3_2 := Fin.ext (by
          have hLt := mode.isLt
          rw [hm] at hLt
          have hZ : m2 = 0 := by
            cases m2 with
            | zero => rfl
            | succ k => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))
          rw [hm, hZ]
          rfl)
        subst hm2
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero) res at hInv
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero)
          (spec.stepRes res spec.renewSafe spec.dSafe)
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv

theorem scaleSteerInv_certificate {V : Type} (spec : OrderedFlowSpec V)
    (hSafe : spec.scale.le spec.dSafe spec.renewSafe) :
    Viability.Certificate (scaleFlowProcess (scaleSteerStep spec))
      (fun st => spec.scale.le spec.floor st.res) (scaleSteerInv spec) := by
  refine ⟨fun st hInv => ?_, fun st _ st' hStep hInv => ?_⟩
  · have hGe : spec.scale.le spec.floor (spec.scale.add spec.floor (scaleSteerRequired spec st)) := by
      have h := spec.scale.add_le_add (spec.scale.le_refl spec.floor) (scaleSteerRequired_nonneg spec st)
      rwa [spec.scale.add_zero] at h
    exact spec.scale.le_trans hGe hInv
  · rcases hStep with ⟨_, rfl⟩
    rcases st with ⟨mode, remLag, res⟩
    unfold scaleSteerInv scaleSteerRequired at hInv
    unfold scaleSteerInv scaleSteerRequired scaleSteerStep
    dsimp only at hInv ⊢
    cases hm : mode.val with
    | zero =>
      rw [hm] at hInv
      cases remLag with
      | zero =>
        dsimp only [scaleSteerRequired, f3_2] at hInv ⊢
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
      | succ rem1 =>
        cases rem1 with
        | zero =>
          dsimp only [scaleSteerRequired, f3_2] at hInv ⊢
          rw [spec.scale.add_zero]
          have h1 : spec.iterAdd 1 spec.dFast = spec.dFast := by
            rw [spec.iterAdd_succ 0 spec.dFast, spec.iterAdd_zero, spec.scale.zero_add]
          rw [h1] at hInv
          exact spec.step_consume res spec.floor
            (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec)) hInv
        | succ k =>
          dsimp only [scaleSteerRequired, f3_0] at hInv ⊢
          have hRearr : spec.scale.add
              (spec.scale.add spec.floor
                (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dFast) spec.dGate)
                  (scaleTotalObsTerm spec)))
              spec.dFast =
              spec.scale.add spec.floor
                (spec.scale.add
                  (spec.scale.add (spec.iterAdd (k + 2) spec.dFast) spec.dGate)
                  (scaleTotalObsTerm spec)) := by
            rw [spec.add_assoc spec.floor _ spec.dFast,
                spec.add_assoc _ (scaleTotalObsTerm spec) spec.dFast,
                spec.add_comm (scaleTotalObsTerm spec) spec.dFast,
                ← spec.add_assoc _ spec.dFast (scaleTotalObsTerm spec),
                spec.add_assoc (spec.iterAdd (k + 1) spec.dFast) spec.dGate spec.dFast,
                spec.add_comm spec.dGate spec.dFast,
                ← spec.add_assoc (spec.iterAdd (k + 1) spec.dFast) spec.dFast spec.dGate,
                ← spec.iterAdd_succ (k + 1) spec.dFast]
          exact spec.step_consume res _ spec.dFast (hRearr.symm ▸ hInv)
    | succ m1 =>
      have hm12 : mode = f3_1 ∨ mode = f3_2 := by
        cases m1 with
        | zero => exact .inl (Fin.ext (by rw [hm]; rfl))
        | succ m2 =>
          have hLt := mode.isLt
          rw [hm] at hLt
          have hZ : m2 = 0 := by
            cases m2 with
            | zero => rfl
            | succ k => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))
          exact .inr (Fin.ext (by rw [hm, hZ]; rfl))
      rcases hm12 with rfl | rfl
      · change spec.scale.le (spec.scale.add spec.floor spec.scale.zero) res at hInv
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero)
          (spec.stepRes res spec.renewSafe spec.dSafe)
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
      · change spec.scale.le (spec.scale.add spec.floor spec.scale.zero) res at hInv
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero)
          (spec.stepRes res spec.renewSafe spec.dSafe)
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv

theorem scale_inhibitory_hold_widens_headroom {V : Type} (spec : OrderedFlowSpec V) (res₀ : V)
    (hLag : 2 ≤ spec.lag) (hSafe : spec.scale.le spec.dSafe spec.renewSafe)
    (hHoldHead : spec.scale.le (spec.scale.add spec.floor (scaleHoldTotalDraw spec)) res₀) :
    Viability.Kernel (scaleFlowProcess (scaleHoldStep spec))
      (fun st => spec.scale.le spec.floor st.res) ⟨f3_0, spec.lag, res₀⟩ ∧
    (∀ t : Nat, spec.scale.le spec.floor
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ t).res) ∧
    (∀ delta : V, spec.scale.le (spec.scale.add spec.dHold delta) spec.dFast →
      spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) (spec.iterAdd (spec.lag - 1) delta))
        (scaleSteerTotalDraw spec)) ∧
    (∀ spec_alt : OrderedFlowSpec V,
      spec_alt.scale = spec.scale →
      spec_alt.floor = spec.floor →
      spec_alt.lag = spec.lag →
      spec_alt.dFast = spec.dFast →
      spec_alt.dHold = spec.dHold →
      spec_alt.dGate = spec.dGate →
      spec_alt.iterAdd = spec.iterAdd →
      ∀ excess : V,
        spec.scale.le (spec.scale.add (scaleTotalObsTerm spec) excess) (scaleTotalObsTerm spec_alt) →
        spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) excess) (scaleHoldTotalDraw spec_alt)) := by
  obtain ⟨mLag, hmLag⟩ := le_dest hLag
  have hLagEq : spec.lag = mLag + 2 := hmLag.trans (Nat.add_comm 2 mLag)
  have hLagSub : spec.lag - 1 = mLag + 1 := by rw [hLagEq]; rfl
  have hInitInv : scaleHoldInv spec ⟨f3_0, spec.lag, res₀⟩ := by
    unfold scaleHoldInv scaleHoldRequired
    dsimp only [f3_0]
    rw [hLagEq]
    have hEq : scaleHoldRequired spec ⟨f3_0, mLag + 2, res₀⟩ = scaleHoldTotalDraw spec := by
      unfold scaleHoldRequired scaleHoldTotalDraw
      dsimp only [f3_0]
      rw [hLagSub]
    change spec.scale.le (spec.scale.add spec.floor
      (spec.scale.add (spec.scale.add spec.dFast
        (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec))) res₀
    rw [← hLagSub]
    exact hHoldHead
  have hCert := scaleHoldInv_certificate spec hSafe
  have hKern := hCert.kernel hInitInv
  have hOrb : ∀ t : Nat, spec.scale.le spec.floor
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ t).res :=
    fun t => kernel_scaleFlowOrbit (scaleHoldStep spec)
      (fun st => spec.scale.le spec.floor st.res) t ⟨f3_0, spec.lag, res₀⟩ hKern
  have hSave : ∀ delta : V, spec.scale.le (spec.scale.add spec.dHold delta) spec.dFast →
      spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) (spec.iterAdd (spec.lag - 1) delta))
        (scaleSteerTotalDraw spec) := by
    intro delta hDelta
    unfold scaleHoldTotalDraw scaleSteerTotalDraw
    rw [hLagSub, hLagEq]
    have hRearr : spec.scale.add
        (spec.scale.add
          (spec.scale.add spec.dFast
            (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate))
          (scaleTotalObsTerm spec))
        (spec.iterAdd (mLag + 1) delta) =
        spec.scale.add
          (spec.scale.add
            (spec.scale.add spec.dFast
              (spec.scale.add
                (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold)
                  (spec.iterAdd (mLag + 1) delta))
                spec.dGate))
            (scaleTotalObsTerm spec))
          spec.scale.zero := by
      rw [spec.scale.add_zero]
      rw [spec.add_assoc _ (scaleTotalObsTerm spec) (spec.iterAdd (mLag + 1) delta),
          spec.add_comm (scaleTotalObsTerm spec) (spec.iterAdd (mLag + 1) delta),
          ← spec.add_assoc _ (spec.iterAdd (mLag + 1) delta) (scaleTotalObsTerm spec),
          spec.add_assoc spec.dFast _ (spec.iterAdd (mLag + 1) delta),
          spec.add_assoc (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate (spec.iterAdd (mLag + 1) delta),
          spec.add_comm spec.dGate (spec.iterAdd (mLag + 1) delta),
          ← spec.add_assoc (spec.iterAdd (mLag + 1) spec.dHold) (spec.iterAdd (mLag + 1) delta) spec.dGate]
    rw [hRearr, spec.scale.add_zero]
    have hSumIter := spec.scale.le_trans
      (spec.iterAdd_add_le (mLag + 1) spec.dHold delta)
      (spec.iterAdd_mono (mLag + 1) hDelta)
    have hFastIter : spec.scale.le
        (spec.scale.add spec.dFast
          (spec.scale.add
            (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold)
              (spec.iterAdd (mLag + 1) delta))
            spec.dGate))
        (spec.scale.add (spec.iterAdd (mLag + 2) spec.dFast) spec.dGate) := by
      have h1 := spec.scale.add_le_add (spec.scale.le_refl spec.dFast)
        (spec.scale.add_le_add hSumIter (spec.scale.le_refl spec.dGate))
      have hEqFast : spec.scale.add spec.dFast
          (spec.scale.add (spec.iterAdd (mLag + 1) spec.dFast) spec.dGate) =
          spec.scale.add (spec.iterAdd (mLag + 2) spec.dFast) spec.dGate := by
        rw [← spec.add_assoc, spec.add_comm spec.dFast (spec.iterAdd (mLag + 1) spec.dFast),
            ← spec.iterAdd_succ (mLag + 1) spec.dFast]
      exact hEqFast ▸ h1
    exact spec.scale.add_le_add hFastIter (spec.scale.le_refl (scaleTotalObsTerm spec))
  refine ⟨hKern, hOrb, hSave, ?_⟩
  intro spec_alt hSc hFl hLg hDf hDh hDg hIa excess hObs
  rcases spec with ⟨scale, floor, lag, dFast, dHold, dSafe, dGate, renewSafe,
    obsBurden, ifaceDraw, disturbDraw, stepRes, iterAdd, add_comm, add_assoc,
    iterAdd_zero, iterAdd_succ, iterAdd_add_le, iterAdd_mono, step_preserves, step_consume,
    dFast_nn, dHold_nn, dGate_nn, obs_nn, iface_nn, disturb_nn⟩
  rcases spec_alt with ⟨scale', floor', lag', dFast', dHold', dGate', renewSafe',
    obsBurden', ifaceDraw', disturbDraw', stepRes', iterAdd', add_comm', add_assoc',
    iterAdd_zero', iterAdd_succ', iterAdd_add_le', iterAdd_mono', step_preserves', step_consume',
    dFast_nn', dHold_nn', dGate_nn', obs_nn', iface_nn', disturb_nn'⟩
  dsimp only at hSc hFl hLg hDf hDh hDg hIa
  subst hSc hFl hLg hDf hDh hDg hIa
  dsimp only [scaleHoldTotalDraw] at hObs ⊢
  rw [add_assoc]
  exact scale'.add_le_add (scale'.le_refl _) hObs

theorem scaleHoldTotalDraw_mono_of_obs {V : Type} (spec spec_alt : OrderedFlowSpec V)
    (excess : V)
    (hSc : spec_alt.scale = spec.scale)
    (hLg : spec_alt.lag = spec.lag) (hDf : spec_alt.dFast = spec.dFast)
    (hDh : spec_alt.dHold = spec.dHold) (hDg : spec_alt.dGate = spec.dGate)
    (hIa : spec_alt.iterAdd = spec.iterAdd)
    (hObs : spec.scale.le (spec.scale.add (scaleTotalObsTerm spec) excess) (scaleTotalObsTerm spec_alt)) :
    spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) excess) (scaleHoldTotalDraw spec_alt) := by
  have hPref :
      spec_alt.scale.add
        (spec_alt.scale.add spec_alt.dFast
          (spec_alt.scale.add (spec_alt.iterAdd (spec_alt.lag - 1) spec_alt.dHold) spec_alt.dGate))
        (scaleTotalObsTerm spec_alt) =
      spec.scale.add
        (spec.scale.add spec.dFast
          (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec_alt) := by
    rw [hSc, hLg, hDf, hDh, hDg, hIa]
  change spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) excess)
    (spec_alt.scale.add
      (spec_alt.scale.add spec_alt.dFast
        (spec_alt.scale.add (spec_alt.iterAdd (spec_alt.lag - 1) spec_alt.dHold) spec_alt.dGate))
      (scaleTotalObsTerm spec_alt))
  rw [hPref]
  change spec.scale.le
    (spec.scale.add
      (spec.scale.add
        (spec.scale.add spec.dFast
          (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec))
      excess)
    (spec.scale.add
      (spec.scale.add spec.dFast
        (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
      (scaleTotalObsTerm spec_alt))
  rw [spec.add_assoc]
  exact spec.scale.add_le_add (spec.scale.le_refl _) hObs

theorem scale_floor_le_add_nonneg {V : Type} (spec : OrderedFlowSpec V) {rem : V}
    (hRem : spec.scale.le spec.scale.zero rem) :
    spec.scale.le spec.floor (spec.scale.add spec.floor rem) := by
  have h := spec.scale.add_le_add (spec.scale.le_refl spec.floor) hRem
  rwa [spec.scale.add_zero] at h

theorem scaleHoldPhase_at_lag_drain {V : Type} (spec : OrderedFlowSpec V)
    (hConsumeRev : ∀ r b d : V,
      spec.scale.le spec.floor b →
      spec.scale.le b (spec.stepRes r spec.scale.zero d) →
      spec.scale.le (spec.scale.add b d) r) :
    ∀ (k : Nat) (res : V),
      spec.scale.le spec.floor
        (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_1, k + 1, res⟩ (k + 1)).res →
      spec.scale.le
        (spec.scale.add spec.floor
          (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)))
        res
  | 0, res, hFl => by
    have hStep : (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_1, 1, res⟩ 1).res =
        spec.stepRes res spec.scale.zero
          (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec)) := rfl
    rw [hStep] at hFl
    have h1 : spec.iterAdd 1 spec.dHold = spec.dHold := by
      rw [spec.iterAdd_succ 0 spec.dHold, spec.iterAdd_zero, spec.scale.zero_add]
    rw [h1]
    exact hConsumeRev res spec.floor
      (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec))
      (spec.scale.le_refl spec.floor) hFl
  | k + 1, res, hFl => by
    rw [scaleFlowOrbit_shift] at hFl
    have hStepEq : scaleHoldStep spec ⟨f3_1, k + 2, res⟩ =
        ⟨f3_1, k + 1, spec.stepRes res spec.scale.zero spec.dHold⟩ := rfl
    rw [hStepEq] at hFl
    have hRec := scaleHoldPhase_at_lag_drain spec hConsumeRev k
      (spec.stepRes res spec.scale.zero spec.dHold) hFl
    have hRemNN : spec.scale.le spec.scale.zero
        (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)) :=
      scale_add_nonneg spec.scale
        (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (k + 1)) spec.dGate_nonneg)
        (scaleTotalObsTerm_nonneg spec)
    have hBound := hConsumeRev res
      (spec.scale.add spec.floor
        (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)))
      spec.dHold (scale_floor_le_add_nonneg spec hRemNN) hRec
    have hRearr : spec.scale.add
        (spec.scale.add spec.floor
          (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)))
        spec.dHold =
        spec.scale.add spec.floor
          (spec.scale.add
            (spec.scale.add (spec.iterAdd (k + 2) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)) := by
      rw [spec.add_assoc spec.floor _ spec.dHold,
          spec.add_assoc _ (scaleTotalObsTerm spec) spec.dHold,
          spec.add_comm (scaleTotalObsTerm spec) spec.dHold,
          ← spec.add_assoc _ spec.dHold (scaleTotalObsTerm spec),
          spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dGate spec.dHold,
          spec.add_comm spec.dGate spec.dHold,
          ← spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dHold spec.dGate,
          ← spec.iterAdd_succ (k + 1) spec.dHold]
    exact hRearr ▸ hBound

theorem scaleHold_at_lag_breach {V : Type} (spec : OrderedFlowSpec V) (res₀ : V)
    (hLag : 2 ≤ spec.lag)
    (hConsumeRev : ∀ r b d : V,
      spec.scale.le spec.floor b →
      spec.scale.le b (spec.stepRes r spec.scale.zero d) →
      spec.scale.le (spec.scale.add b d) r)
    (hNotHead : ¬ spec.scale.le (spec.scale.add spec.floor (scaleHoldTotalDraw spec)) res₀) :
    ¬ spec.scale.le spec.floor
        (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ spec.lag).res ∧
    ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec))
        (fun st => spec.scale.le spec.floor st.res) ⟨f3_0, spec.lag, res₀⟩ := by
  obtain ⟨mLag, hmLag⟩ := le_dest hLag
  have hLagEq : spec.lag = mLag + 2 := hmLag.trans (Nat.add_comm 2 mLag)
  have hLagSub : spec.lag - 1 = mLag + 1 := by rw [hLagEq]; rfl
  have hNotOrb : ¬ spec.scale.le spec.floor
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ spec.lag).res := by
    intro hFl
    rw [hLagEq, scaleFlowOrbit_shift] at hFl
    have hStep0 : scaleHoldStep spec ⟨f3_0, mLag + 2, res₀⟩ =
        ⟨f3_1, mLag + 1, spec.stepRes res₀ spec.scale.zero spec.dFast⟩ := rfl
    rw [hStep0] at hFl
    have hRec := scaleHoldPhase_at_lag_drain spec hConsumeRev mLag
      (spec.stepRes res₀ spec.scale.zero spec.dFast) hFl
    have hRemNN : spec.scale.le spec.scale.zero
        (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)) :=
      scale_add_nonneg spec.scale
        (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (mLag + 1)) spec.dGate_nonneg)
        (scaleTotalObsTerm_nonneg spec)
    have hBound := hConsumeRev res₀
      (spec.scale.add spec.floor
        (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)))
      spec.dFast (scale_floor_le_add_nonneg spec hRemNN) hRec
    have hRearr : spec.scale.add
        (spec.scale.add spec.floor
          (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)))
        spec.dFast =
        spec.scale.add spec.floor (scaleHoldTotalDraw spec) := by
      change spec.scale.add
          (spec.scale.add spec.floor
            (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
              (scaleTotalObsTerm spec)))
          spec.dFast =
        spec.scale.add spec.floor
          (spec.scale.add
            (spec.scale.add spec.dFast
              (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
            (scaleTotalObsTerm spec))
      rw [hLagSub,
          spec.add_assoc spec.floor _ spec.dFast,
          spec.add_comm _ spec.dFast,
          ← spec.add_assoc spec.dFast _ (scaleTotalObsTerm spec),
          ← spec.add_assoc]
    exact hNotHead (hRearr ▸ hBound)
  exact ⟨hNotOrb, fun hK => hNotOrb (kernel_scaleFlowOrbit (scaleHoldStep spec)
    (fun st => spec.scale.le spec.floor st.res) spec.lag ⟨f3_0, spec.lag, res₀⟩ hK)⟩

theorem scale_disturbance_breaks_headroom {V : Type} (spec spec_alt : OrderedFlowSpec V) (res₀ : V)
    (excess : V)
    (hLag : 2 ≤ spec.lag)
    (hSc : spec_alt.scale = spec.scale) (hFl : spec_alt.floor = spec.floor)
    (hLg : spec_alt.lag = spec.lag) (hDf : spec_alt.dFast = spec.dFast)
    (hDh : spec_alt.dHold = spec.dHold) (hDg : spec_alt.dGate = spec.dGate)
    (hIa : spec_alt.iterAdd = spec.iterAdd)
    (hObs : spec.scale.le (spec.scale.add (scaleTotalObsTerm spec) excess) (scaleTotalObsTerm spec_alt))
    (hConsumeRev : ∀ r b d : V,
      spec_alt.scale.le spec_alt.floor b →
      spec_alt.scale.le b (spec_alt.stepRes r spec_alt.scale.zero d) →
      spec_alt.scale.le (spec_alt.scale.add b d) r)
    (hBreak : ¬ spec.scale.le (spec.scale.add spec.floor (spec.scale.add (scaleHoldTotalDraw spec) excess)) res₀) :
    ¬ spec_alt.scale.le (spec_alt.scale.add spec_alt.floor (scaleHoldTotalDraw spec_alt)) res₀ ∧
    ¬ spec_alt.scale.le spec_alt.floor
        (scaleFlowOrbit (scaleHoldStep spec_alt) ⟨f3_0, spec_alt.lag, res₀⟩ spec_alt.lag).res ∧
    ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_alt))
        (fun st => spec_alt.scale.le spec_alt.floor st.res) ⟨f3_0, spec_alt.lag, res₀⟩ := by
  have hDrawMono := scaleHoldTotalDraw_mono_of_obs spec spec_alt excess hSc hLg hDf hDh hDg hIa hObs
  have hNotAltHead :
      ¬ spec_alt.scale.le (spec_alt.scale.add spec_alt.floor (scaleHoldTotalDraw spec_alt)) res₀ := by
    intro hOk
    rw [hSc, hFl] at hOk
    have hLe : spec.scale.le (spec.scale.add spec.floor (spec.scale.add (scaleHoldTotalDraw spec) excess)) res₀ :=
      spec.scale.le_trans (spec.scale.add_le_add (spec.scale.le_refl spec.floor) hDrawMono) hOk
    exact hBreak hLe
  have hLagAlt : 2 ≤ spec_alt.lag := hLg.symm ▸ hLag
  obtain ⟨hOrbBreach, hNotKern⟩ := scaleHold_at_lag_breach spec_alt res₀ hLagAlt hConsumeRev hNotAltHead
  exact ⟨hNotAltHead, hOrbBreach, hNotKern⟩

def natFlowSpec (fp : FlowParams) (obsBurden ifaceDraw disturbDraw : Nat) : OrderedFlowSpec Nat where
  scale := Viability.natOrderedScale
  floor := fp.floor
  lag := fp.lag
  dFast := fp.dFast
  dHold := fp.dHold
  dSafe := fp.dSafe
  dGate := fp.dGate
  renewSafe := fp.renewSafe
  obsBurden := obsBurden
  ifaceDraw := ifaceDraw
  disturbDraw := disturbDraw
  stepRes r renew draw := (r + renew) - draw
  iterAdd n d := n * d
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  iterAdd_zero d := Nat.zero_mul d
  iterAdd_succ n d := Nat.succ_mul n d
  iterAdd_add_le n a b := Nat.le_of_eq (CoreHelpers.mul_add_nat n a b).symm
  iterAdd_mono n {_ _} hab := Nat.mul_le_mul_left n hab
  step_preserves _r b _renew draw hBal hb :=
    Naturals.le_sub_of_add_le (Nat.add_comm b draw ▸ Nat.add_le_add hb hBal)
  step_consume _r rem d hSum :=
    Naturals.le_sub_of_add_le (Nat.add_comm rem d ▸ hSum)
  dFast_nonneg := Nat.zero_le _
  dHold_nonneg := Nat.zero_le _
  dGate_nonneg := Nat.zero_le _
  obs_nonneg := Nat.zero_le _
  iface_nonneg := Nat.zero_le _
  disturb_nonneg := Nat.zero_le _

theorem natFlowSpec_consumeRev (fp : FlowParams) (obsBurden ifaceDraw disturbDraw : Nat)
    (hFloor : 0 < fp.floor) :
    let spec := natFlowSpec fp obsBurden ifaceDraw disturbDraw
    ∀ r b d : Nat, spec.scale.le spec.floor b →
      spec.scale.le b (spec.stepRes r spec.scale.zero d) →
      spec.scale.le (spec.scale.add b d) r := by
  intro spec r b d hb hStep
  exact add_le_of_pos_le_sub (Nat.lt_of_lt_of_le hFloor hb) hStep

theorem nat_flow_via_ordered_spec (fp : FlowParams) (res₀ obsBurden ifaceDraw disturbDraw : Nat)
    (hLag : 2 ≤ fp.lag) (hSafe : fp.dSafe ≤ fp.renewSafe)
    (hHoldLt : fp.dHold < fp.dFast)
    (hHead : fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate) +
      (obsBurden + (ifaceDraw + disturbDraw))) ≤ res₀) :
    let spec := natFlowSpec fp obsBurden ifaceDraw disturbDraw
    Viability.Kernel (scaleFlowProcess (scaleHoldStep spec))
      (fun st => fp.floor ≤ st.res) ⟨f3_0, fp.lag, res₀⟩ ∧
    (∀ t : Nat, fp.floor ≤
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, fp.lag, res₀⟩ t).res) ∧
    scaleHoldTotalDraw spec + (fp.lag - 1) * (fp.dFast - fp.dHold) ≤
      scaleSteerTotalDraw spec := by
  intro spec
  have hMain := scale_inhibitory_hold_widens_headroom spec res₀ hLag hSafe hHead
  have hDelta : fp.dHold + (fp.dFast - fp.dHold) ≤ fp.dFast :=
    Nat.le_of_eq (Naturals.add_sub_of_le (Nat.le_of_lt hHoldLt))
  exact ⟨hMain.1, hMain.2.1, hMain.2.2.1 (fp.dFast - fp.dHold) hDelta⟩


end GenerativeViability.HoldBeforeSteering
