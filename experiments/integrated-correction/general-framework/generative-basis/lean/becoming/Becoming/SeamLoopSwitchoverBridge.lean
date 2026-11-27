import Becoming.SeamLoop

/-!
# Costed Switchover SeamLoop Bridge (`Becoming.SeamLoopSwitchoverBridge`)

AI-written (`0`-axiom `Init`-only prototype, 25 November 2026). Generalizes
`Becoming.SeamLoop.detected_upgrade_preserves_epoch_kernel_on_run` from zero-draw
`epochClosedProcess` onto `Becoming.OpenEndedComposition.switchoverClosedProcess`:
1. Charges `switchDraw` on the actual executed `Run Ctrl` via `RelSpan.mapTrace`.
2. Recovers the zero-draw `SeamLoop` theorem as an exact `switchDraw := 0` corollary
   via `OpenEndedComposition.zeroSwitchDraw_step_iff_epochStep`.
3. Exhibits both sides on `SwitchoverDrawWitness` (draw `5`, floor `3`):
   - At reserve `7`, `SwitchoverHandoffGate` refuses the upgrade even when a detector fires.
   - At reserve `12`, a concrete detector-branched `Run` executes `.upgrade true ⟨(), 1⟩`,
     pays `5` leaving `7 ≥ 3`, and stays in `Viability.Kernel` forever.

Promoted into core `Becoming` (`L2`, `0`-axiom `Init`-only, Lean `v4.30.0-rc2`).
-/

namespace Becoming

namespace SeamLoopSwitchoverBridge

open Generative OpenEndedComposition PremiseRecognition

/-- Inversion of an upgrade step in `OpenEndedComposition.switchoverEpochProcess`. -/
theorem switchoverStep_upgrade_inv {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop}
    {switchDraw : Epoch → Epoch → Site → Nat} {anchored : Bool}
    {st st' : F.State} {e' : Epoch} {p' : Σ m, F.S e' m}
    (h : (switchoverEpochProcess F AllowUpgrade switchDraw anchored).step st (.upgrade e' p') st') :
    st' = (switchoverReserve switchDraw st.2.1 e' st.1, ⟨e', p'⟩) ∧
      SwitchoverHandoffGate F AllowUpgrade switchDraw anchored st.1 st.2.1 e' p' := by
  cases h with
  | upgrade _ _ _ _ _ gate => exact ⟨rfl, gate⟩

/-- Transport a `Trace` across zero-draw `switchoverEpochProcess` ↔ `epochProcess`. -/
theorem trace_zeroSwitchDraw_iff_epoch {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop} {anchored : Bool}
    {s₀ s₁ : F.State} {acts : List (EpochAct F)} :
    Trace (switchoverEpochProcess F AllowUpgrade (fun _ _ _ => 0) anchored) s₀ acts s₁ ↔
      Trace (epochProcess F AllowUpgrade anchored) s₀ acts s₁ := by
  refine ⟨fun htr => ?_, fun htr => ?_⟩
  · induction htr with
    | nil s => exact Trace.nil s
    | cons h _ ih =>
      exact Trace.cons ((zeroSwitchDraw_step_iff_epochStep F AllowUpgrade anchored _ _ _).mp h) ih
  · induction htr with
    | nil s => exact Trace.nil s
    | cons h _ ih =>
      exact Trace.cons ((zeroSwitchDraw_step_iff_epochStep F AllowUpgrade anchored _ _ _).mpr h) ih

/-- Transport `Reach` across zero-draw `switchoverEpochProcess` ↔ `epochProcess`. -/
theorem reach_zeroSwitchDraw_iff_epoch {Epoch Site Env : Type}
    {F : EpochFamily Epoch Site Env} {AllowUpgrade : Epoch → Epoch → Prop} {anchored : Bool}
    {s₀ s₁ : F.State} :
    Reach (switchoverEpochProcess F AllowUpgrade (fun _ _ _ => 0) anchored) s₀ s₁ ↔
      Reach (epochProcess F AllowUpgrade anchored) s₀ s₁ := by
  refine ⟨fun ⟨as, htr⟩ => ⟨as, (trace_zeroSwitchDraw_iff_epoch).mp htr⟩,
          fun ⟨as, htr⟩ => ⟨as, (trace_zeroSwitchDraw_iff_epoch).mpr htr⟩⟩

/-- **Costed Same-Run Upgrade Bridge (`detected_upgrade_preserves_switchover_kernel_on_run`):**
Transports an actual controller run `r : Run Ctrl` into `switchoverClosedProcess` via
`RelSpan.mapTrace`: a timely detected upgrade executing through `SwitchoverHandoffGate` at
`t_det` pays `switchDraw` on the actual run, enters `Viability.Kernel` for `epochClosedGuard F e_next`
at `t_det + 1`, and preserves target floors and `AnchorStep` for all `t ≥ t_det + 1`. -/
theorem detected_upgrade_preserves_switchover_kernel_on_run
    {S A Obs Epoch Site Env : Type} {Ctrl : Process S A} (r : Run Ctrl)
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (switchDraw : Epoch → Epoch → Site → Nat)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (π : S → F.State) (φ : A → EpochAct F)
    (hStep : ∀ x a y, Ctrl.step x a y →
      (switchoverClosedProcess F AllowUpgrade switchDraw).step (π x) (φ a) (π y))
    (obs : S → Obs) (detect : List Obs → Bool)
    (t_det : Nat) (e_next : Epoch) (p_next : Σ m, F.S e_next m)
    (hFired : detect (tracePrefix (upStreamOf obs r.state) t_det) = true)
    (hTrigger : detect (tracePrefix (upStreamOf obs r.state) t_det) = true →
      φ (r.act t_det) = .upgrade e_next p_next) :
    Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state 0)) ((r.window 0 t_det).map φ) (π (r.state t_det)) ∧
    F.AnchorStep (π (r.state t_det)).2.1 e_next ∧
    Viability.Kernel (switchoverClosedProcess F AllowUpgrade switchDraw)
      (epochClosedGuard F e_next) (π (r.state (t_det + 1))) ∧
    (∀ k : Nat, Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state (t_det + 1))) ((r.window (t_det + 1) k).map φ) (π (r.state (t_det + 1 + k)))) ∧
    (∀ t : Nat, t_det + 1 ≤ t →
      epochClosedGuard F e_next (π (r.state t)) ∧ F.AnchorStep e_next (π (r.state t)).2.1) := by
  have hPreTrace : Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state 0)) ((r.window 0 t_det).map φ) (π (r.state t_det)) := by
    have h0 := RelSpan.mapTrace (r.window_trace t_det 0) hStep
    rw [Nat.zero_add] at h0; exact h0
  obtain ⟨hNextEq, gate⟩ := switchoverStep_upgrade_inv ((hTrigger hFired) ▸ hStep _ _ _ (r.step t_det))
  have hPostTrace : ∀ k : Nat, Trace (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state (t_det + 1))) ((r.window (t_det + 1) k).map φ) (π (r.state (t_det + 1 + k))) :=
    fun k => RelSpan.mapTrace (r.window_trace k (t_det + 1)) hStep
  have hKern0 := switchoverChain_viability_kernel_on_K F AllowUpgrade switchDraw e_next p_next
    (switchoverReserve switchDraw (π (r.state t_det)).2.1 e_next (π (r.state t_det)).1)
    G_rises gate.cert gate.in_K gate.headroom_after
  have hKern : Viability.Kernel (switchoverClosedProcess F AllowUpgrade switchDraw)
      (epochClosedGuard F e_next) (π (r.state (t_det + 1))) := hNextEq.symm ▸ hKern0
  refine ⟨hPreTrace, gate.anchor rfl, hKern, hPostTrace, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := le_dest ht
  have hReach : Reach (switchoverClosedProcess F AllowUpgrade switchDraw)
      (π (r.state (t_det + 1))) (π (r.state t)) :=
    ⟨(r.window (t_det + 1) k).map φ, hk ▸ hPostTrace k⟩
  exact ⟨hKern _ hReach,
    switchoverChain_anchor_never_weakened F AllowUpgrade switchDraw e_next p_next
      (switchoverReserve switchDraw (π (r.state t_det)).2.1 e_next (π (r.state t_det)).1)
      G_rises gate.cert gate.in_K gate.headroom_after _ (hNextEq ▸ hReach)⟩

/-- **Exact zero-draw recovery (`detected_upgrade_zero_draw_recovers_epoch`):**
Recovers the zero-draw same-run theorem over `epochClosedProcess` directly as a corollary of
`detected_upgrade_preserves_switchover_kernel_on_run` via `zeroSwitchDraw_step_iff_epochStep`. -/
theorem detected_upgrade_zero_draw_recovers_epoch
    {S A Obs Epoch Site Env : Type} {Ctrl : Process S A} (r : Run Ctrl)
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (π : S → F.State) (φ : A → EpochAct F)
    (hStep : ∀ x a y, Ctrl.step x a y →
      (epochClosedProcess F AllowUpgrade).step (π x) (φ a) (π y))
    (obs : S → Obs) (detect : List Obs → Bool)
    (t_det : Nat) (e_next : Epoch) (p_next : Σ m, F.S e_next m)
    (hFired : detect (tracePrefix (upStreamOf obs r.state) t_det) = true)
    (hTrigger : detect (tracePrefix (upStreamOf obs r.state) t_det) = true →
      φ (r.act t_det) = .upgrade e_next p_next) :
    Trace (epochClosedProcess F AllowUpgrade) (π (r.state 0)) ((r.window 0 t_det).map φ) (π (r.state t_det)) ∧
    F.AnchorStep (π (r.state t_det)).2.1 e_next ∧
    Viability.Kernel (epochClosedProcess F AllowUpgrade) (epochClosedGuard F e_next) (π (r.state (t_det + 1))) ∧
    (∀ k : Nat, Trace (epochClosedProcess F AllowUpgrade)
      (π (r.state (t_det + 1))) ((r.window (t_det + 1) k).map φ) (π (r.state (t_det + 1 + k)))) ∧
    (∀ t : Nat, t_det + 1 ≤ t →
      epochClosedGuard F e_next (π (r.state t)) ∧ F.AnchorStep e_next (π (r.state t)).2.1) := by
  have hStepSw : ∀ x a y, Ctrl.step x a y →
      (switchoverClosedProcess F AllowUpgrade (fun _ _ _ => 0)).step (π x) (φ a) (π y) :=
    fun x a y h => (zeroSwitchDraw_step_iff_epochStep F AllowUpgrade true (π x) (φ a) (π y)).mpr (hStep x a y h)
  have hSw := detected_upgrade_preserves_switchover_kernel_on_run r F AllowUpgrade (fun _ _ _ => 0)
    G_rises π φ hStepSw obs detect t_det e_next p_next hFired hTrigger
  refine ⟨(trace_zeroSwitchDraw_iff_epoch).mp hSw.1, hSw.2.1, ?_,
    fun k => (trace_zeroSwitchDraw_iff_epoch).mp (hSw.2.2.2.1 k), hSw.2.2.2.2⟩
  intro st hreach
  exact hSw.2.2.1 st ((reach_zeroSwitchDraw_iff_epoch).mpr hreach)

section CostedSwitchoverWitnesses

abbrev BFamily := BlindSensorUpgradeWitness.family

/-- **Refusal witness at reserve `7`, switch draw `5`, floor `3`:**
Even when a detector fires on a prefix, no `SwitchoverHandoffGate` or upgrade step exists at
reserve `7` under `SwitchoverDrawWitness.switchDraw = 5`, because `7 - 5 = 2 < 3`. -/
theorem switchover_reserve7_refused_despite_detect (detectFired : True) :
    (SwitchoverHandoffGate BFamily SwitchoverDrawWitness.allow SwitchoverDrawWitness.switchDraw true
      (fun _ => 7) false true ⟨(), (1 : Nat)⟩ → False) ∧
    (∀ (p p' : Σ _ : Unit, Nat) (st' : BFamily.State),
      ¬ (switchoverClosedProcess BFamily SwitchoverDrawWitness.allow SwitchoverDrawWitness.switchDraw).step
        (fun _ => 7, ⟨false, p⟩) (.upgrade true p') st') := by
  have _ := detectFired
  refine ⟨fun gate => ?_, SwitchoverDrawWitness.zeroDraw_accepts_7_but_switchover_breaches_floor.2.2.2⟩
  exact absurd (gate.headroom_after () rfl) (by show ¬ 3 + 1 * (4 + 0) ≤ 7 - 5; decide)

/-- Controller state for the reserve-`12` costed switchover run witness: observed reserve scalar
history paired with `BlindSensorUpgradeWitness.family` state. -/
abbrev R12State := List Nat × BFamily.State

def r12Detect (hist : List Nat) : Bool :=
  match hist with
  | [] => false
  | x :: rest =>
    match rest with
    | [] => Nat.beq x 12
    | _ :: _ => false

def r12Act (cs : R12State) : EpochAct BFamily :=
  match cs.2.2.1 with
  | false => if r12Detect cs.1 then .upgrade true ⟨(), (1 : Nat)⟩ else .intra () false () ()
  | true => .intra () true () ()

def r12Step (cs : R12State) : R12State :=
  match cs.2 with
  | (x, ⟨false, p⟩) =>
    if r12Detect cs.1 then
      (cs.1 ++ [x ()], (switchoverReserve SwitchoverDrawWitness.switchDraw false true x, ⟨true, ⟨(), (1 : Nat)⟩⟩))
    else
      let nxt := PolyComposition.polyClosedStep (BFamily.C false) (BFamily.route false) (BFamily.obs false)
        (BFamily.channel false) BFamily.G BFamily.envDraw (x, p) ((), ())
      (cs.1 ++ [nxt.1 ()], (nxt.1, ⟨false, nxt.2⟩))
  | (x, ⟨true, p⟩) =>
    let nxt := PolyComposition.polyClosedStep (BFamily.C true) (BFamily.route true) (BFamily.obs true)
      (BFamily.channel true) BFamily.G BFamily.envDraw (x, p) ((), ())
    (cs.1 ++ [nxt.1 ()], (nxt.1, ⟨true, nxt.2⟩))

def r12Orbit : Nat → R12State
  | 0 => ([12], (fun _ => 12, ⟨false, ⟨(), (1 : Nat)⟩⟩))
  | t + 1 => r12Step (r12Orbit t)

theorem r12Orbit_post_epoch : ∀ k : Nat, (r12Orbit (k + 1)).2.2.1 = true
  | 0 => rfl
  | k + 1 => by
    have ih := r12Orbit_post_epoch k
    show (r12Step (r12Orbit (k + 1))).2.2.1 = true
    cases hSt : r12Orbit (k + 1) with
    | mk hist st =>
      obtain ⟨x, ⟨e, p⟩⟩ := st
      rw [hSt] at ih
      dsimp only at ih
      subst ih
      rfl

def r12CtrlProc : Process R12State (EpochAct BFamily) where
  step cs a cs' :=
    a = r12Act cs ∧
    cs' = r12Step cs ∧
    (switchoverClosedProcess BFamily SwitchoverDrawWitness.allow SwitchoverDrawWitness.switchDraw).step
      cs.2 a cs'.2

def r12Run : Run r12CtrlProc where
  state := r12Orbit
  act t := r12Act (r12Orbit t)
  step t := by
    refine ⟨rfl, rfl, ?_⟩
    cases t with
    | zero =>
      exact SwitchoverDrawWitness.switchover_certifies_12.1
    | succ k =>
      have hEp := r12Orbit_post_epoch k
      show (switchoverClosedProcess BFamily SwitchoverDrawWitness.allow SwitchoverDrawWitness.switchDraw).step
        (r12Orbit (k + 1)).2 (r12Act (r12Orbit (k + 1))) (r12Step (r12Orbit (k + 1))).2
      cases hSt : r12Orbit (k + 1) with
      | mk hist st =>
        obtain ⟨x, ⟨e, p⟩⟩ := st
        rw [hSt] at hEp
        dsimp only at hEp
        subst hEp
        exact SwitchoverEpochStep.intra x true p.1 p.2 () () trivial (fun _ => trivial)

/-- **Acceptance witness at reserve `12`, switch draw `5`, floor `3`:**
On `r12Run`, the detector fires at `t_det = 0`, executes `.upgrade true ⟨(), 1⟩`, pays switchover draw
`5` leaving `7 ≥ 3` (`x_crit`), and enters `Viability.Kernel (switchoverClosedProcess ...)` via
`detected_upgrade_preserves_switchover_kernel_on_run`, preserving `3 ≤ st.1 ()` for all `t ≥ 1`. -/
theorem switchover_reserve12_admitted_on_run :
    r12Detect (tracePrefix (upStreamOf (fun cs : R12State => cs.2.1 ()) r12Run.state) 0) = true ∧
    r12Run.act 0 = .upgrade true ⟨(), (1 : Nat)⟩ ∧
    (r12Run.state 1).2.1 () = 7 ∧
    Viability.Kernel (switchoverClosedProcess BFamily SwitchoverDrawWitness.allow SwitchoverDrawWitness.switchDraw)
      (epochClosedGuard BFamily true) (r12Run.state 1).2 ∧
    (∀ t : Nat, 1 ≤ t → 3 ≤ (r12Run.state t).2.1 ()) := by
  have hTrig : r12Detect (tracePrefix (upStreamOf (fun cs : R12State => cs.2.1 ()) r12Run.state) 0) = true →
      r12Run.act 0 = .upgrade true ⟨(), (1 : Nat)⟩ := fun _ => rfl
  have hMain := detected_upgrade_preserves_switchover_kernel_on_run r12Run BFamily
    SwitchoverDrawWitness.allow SwitchoverDrawWitness.switchDraw selfGain_rises
    Prod.snd id (fun _ _ _ h => h.2.2) (fun cs => cs.2.1 ()) r12Detect
    0 true ⟨(), (1 : Nat)⟩ rfl hTrig
  refine ⟨rfl, rfl, rfl, hMain.2.2.1, fun t ht => (hMain.2.2.2.2 t ht).1.1 ()⟩

end CostedSwitchoverWitnesses

end SeamLoopSwitchoverBridge

end Becoming
