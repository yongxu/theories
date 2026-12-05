import ConstructiveSynthesis.PartialObsSynthesisTheory
import ConstructiveSynthesis.PartialObsSynthesisCoupling

/-!
# Partial-Observation Probe-Resolution & Shared-Bus Coupling Witnesses (`ConstructiveSynthesis.PartialObsSynthesisWitnesses`)

Split witness leaf for `ConstructiveSynthesis.PartialObsSynthesis`: Part 4 (probe resolution
vs. reserve separation) and Part 5 coupled shared-bus probe-sag separation witness.
-/

namespace ConstructiveSynthesis.PartialObs

open Becoming

universe u v w u₁ v₁ w₁ u₂ v₂ w₂

/-! ## 4. Sharp Physical Probe Resolution–Reserve Separation Witness -/

/-- Two persistent safe modes requiring opposite actions plus an absorbing unsafe sink. -/
inductive TwoModeState where
  | m0
  | m1
  | sink

/-- Opposite stabilizing actions for `m0` and `m1`. -/
inductive TwoModeAct where
  | act0
  | act1

/-- Deterministic mode-matched transitions; action mismatch enters the unsafe sink. -/
def twoModeStep : TwoModeState → TwoModeAct → TwoModeState → Prop
  | .m0, .act0, s' => s' = .m0
  | .m1, .act1, s' => s' = .m1
  | .m0, .act1, s' => s' = .sink
  | .m1, .act0, s' => s' = .sink
  | .sink, _, s' => s' = .sink

/-- Guard holds on the two persistent modes and fails at the sink. -/
def twoModeGuard : TwoModeState → Prop
  | .sink => False
  | _ => True

/-- Full-state observation game on the 2-mode plant. -/
def fullTwoModeGame : POGame TwoModeState TwoModeAct TwoModeState where
  Step := twoModeStep
  obs := id
  Guard := twoModeGuard

/-- Coarse-observation game merging `m0` and `m1` into the same alive observation `true`. -/
def coarseTwoModeGame : POGame TwoModeState TwoModeAct Bool where
  Step := twoModeStep
  obs := fun s => match s with | .sink => false | _ => true
  Guard := twoModeGuard

/-- Under full observability, both mode singletons (the initial observation fibres of
`{m0, m1}`) belong to `WinningBelief`. -/
theorem fullTwoMode_winning_modes :
    ({TwoModeState.m0} : Set TwoModeState) ∈ WinningBelief fullTwoModeGame ∧
      ({TwoModeState.m1} : Set TwoModeState) ∈ WinningBelief fullTwoModeGame := by
  constructor
  · let W0 : Set (Set TwoModeState) := { {TwoModeState.m0} }
    have hpost : W0 ⊆ safetyOp fullTwoModeGame W0 := by
      rintro B rfl
      refine ⟨?_, .act0, ?_, ?_⟩
      · intro x hx
        rcases hx with rfl
        trivial
      · intro x hx
        rcases hx with rfl
        exact ⟨.m0, rfl⟩
      · intro o hne
        obtain ⟨x', ho, x, hx, hstep⟩ := hne
        rcases hx with rfl
        rcases hstep with rfl
        ext y
        simp only [beliefNext, fullTwoModeGame, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, z, rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨ho, .m0, rfl, rfl⟩
    exact postfixed_subset_winningBelief hpost rfl
  · let W1 : Set (Set TwoModeState) := { {TwoModeState.m1} }
    have hpost : W1 ⊆ safetyOp fullTwoModeGame W1 := by
      rintro B rfl
      refine ⟨?_, .act1, ?_, ?_⟩
      · intro x hx
        rcases hx with rfl
        trivial
      · intro x hx
        rcases hx with rfl
        exact ⟨.m1, rfl⟩
      · intro o hne
        obtain ⟨x', ho, x, hx, hstep⟩ := hne
        rcases hx with rfl
        rcases hstep with rfl
        ext y
        simp only [beliefNext, fullTwoModeGame, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, z, rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨ho, .m1, rfl, rfl⟩
    exact postfixed_subset_winningBelief hpost rfl

/-- Under coarse observation merging `m0` and `m1`, the initial observation fibre
`{m0, m1}` does NOT belong to `WinningBelief` (even though `∅` trivially does). -/
theorem coarseTwoMode_ambiguous_not_winning :
    ({TwoModeState.m0, TwoModeState.m1} : Set TwoModeState) ∉ WinningBelief coarseTwoModeGame := by
  intro hwin
  rw [winningBelief_unfold] at hwin
  obtain ⟨_, a, _, hnext⟩ := hwin
  cases a with
  | act0 =>
    have hmem : TwoModeState.sink ∈
        beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act0 false :=
      ⟨rfl, .m1, Or.inr rfl, rfl⟩
    have hwinSink : beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act0 false ∈
        WinningBelief coarseTwoModeGame := hnext false ⟨.sink, hmem⟩
    exact winningBelief_guard hwinSink .sink hmem
  | act1 =>
    have hmem : TwoModeState.sink ∈
        beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act1 false :=
      ⟨rfl, .m0, Or.inl rfl, rfl⟩
    have hwinSink : beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act1 false ∈
        WinningBelief coarseTwoModeGame := hnext false ⟨.sink, hmem⟩
    exact winningBelief_guard hwinSink .sink hmem

/-- Consequently, no pure observation-history policy is safe from `{m0, m1}` under coarse
observation. -/
theorem coarseTwoMode_no_safe_policy :
    ¬ ∃ π : ObsPolicy Bool TwoModeAct,
      SafeFrom coarseTwoModeGame ({TwoModeState.m0, TwoModeState.m1} : Set TwoModeState) π := by
  rw [← winningBelief_iff_exists_safe_obs_policy]
  exact coarseTwoMode_ambiguous_not_winning

/-- Physical state of the two-mode plant augmented with a mode-revealing probe and reserve. -/
structure ProbeState where
  mode : Bool
  revealed : Bool
  alive : Bool
  res : Nat

/-- Actions for the probe-augmented plant: mode-stabilizing actions or a physical probe. -/
inductive ProbeAct where
  | act0
  | act1
  | actProbe

/-- Observations emitted by the probe-augmented plant. -/
inductive ProbeObs where
  | hidden
  | seenMode0
  | seenMode1
  | failed

/-- Coarse before probing (`hidden` for both modes), mode-revealing after probing. -/
def probeObs (s : ProbeState) : ProbeObs :=
  if !s.alive then .failed
  else if !s.revealed then .hidden
  else if !s.mode then .seenMode0
  else .seenMode1

/-- Safety guard: alive and reserve at or above `floor`. -/
def probeGuard (floor : Nat) (s : ProbeState) : Prop :=
  s.alive = true ∧ floor ≤ s.res

/-- Transition relation with explicit pre-subtraction reserve headroom check
`floor + probeDraw ≤ s.res` on `actProbe`, preventing `Nat` subtraction truncation. -/
def probeStep (floor probeDraw : Nat) (s : ProbeState) (a : ProbeAct) (s' : ProbeState) : Prop :=
  if s.alive = false then
    s' = s
  else
    match a with
    | .act0 =>
        if s.mode = false then s' = s
        else s' = { s with alive := false }
    | .act1 =>
        if s.mode = true then s' = s
        else s' = { s with alive := false }
    | .actProbe =>
        if floor + probeDraw ≤ s.res then
          s' = { s with revealed := true, res := s.res - probeDraw }
        else
          s' = { s with alive := false, res := s.res - probeDraw }

/-- The probe-augmented partial-observation game. -/
def probeGame (floor probeDraw : Nat) : POGame ProbeState ProbeAct ProbeObs where
  Step := probeStep floor probeDraw
  obs := probeObs
  Guard := probeGuard floor

/-- Initial ambiguous belief at reserve `res`: both modes alive and unrevealed. -/
def probeInitBelief (res : Nat) : Set ProbeState :=
  { ⟨false, false, true, res⟩, ⟨true, false, true, res⟩ }

/-- **Flagship Theorem 3 (Sharp Physical Probe Resolution–Reserve Separation):**
The initial ambiguous two-mode belief at reserve `res` is winning in `probeGame floor probeDraw`
if and only if `floor + probeDraw ≤ res` (strictly ruling out `Nat` subtraction truncation
even when `floor = 0`). -/
theorem probe_resolution_reserve_iff (floor probeDraw res : Nat) :
    probeInitBelief res ∈ WinningBelief (probeGame floor probeDraw) ↔
      floor + probeDraw ≤ res := by
  constructor
  · intro hwin
    rw [winningBelief_unfold] at hwin
    obtain ⟨_, a, _, hnext⟩ := hwin
    cases a with
    | act0 =>
      let sFail : ProbeState := ⟨true, false, false, res⟩
      have hmem : sFail ∈ beliefNext (probeGame floor probeDraw) (probeInitBelief res) .act0 .failed := by
        refine ⟨rfl, ⟨true, false, true, res⟩, Or.inr rfl, ?_⟩
        simp [probeGame, probeStep, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | act1 =>
      let sFail : ProbeState := ⟨false, false, false, res⟩
      have hmem : sFail ∈ beliefNext (probeGame floor probeDraw) (probeInitBelief res) .act1 .failed := by
        refine ⟨rfl, ⟨false, false, true, res⟩, Or.inl rfl, ?_⟩
        simp [probeGame, probeStep, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | actProbe =>
      by_contra hlt
      let sFail : ProbeState := ⟨false, false, false, res - probeDraw⟩
      have hmem : sFail ∈
          beliefNext (probeGame floor probeDraw) (probeInitBelief res) .actProbe .failed := by
        refine ⟨rfl, ⟨false, false, true, res⟩, Or.inl rfl, ?_⟩
        simp [probeGame, probeStep, hlt, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
  · intro hres
    let s0 : ProbeState := ⟨false, false, true, res⟩
    let s1 : ProbeState := ⟨true, false, true, res⟩
    let r0 : ProbeState := ⟨false, true, true, res - probeDraw⟩
    let r1 : ProbeState := ⟨true, true, true, res - probeDraw⟩
    let Binit : Set ProbeState := probeInitBelief res
    let B0 : Set ProbeState := { r0 }
    let B1 : Set ProbeState := { r1 }
    let W : Set (Set ProbeState) := { Binit, B0, B1 }
    have hfloorRes : floor ≤ res := by omega
    have hfloorSub : floor ≤ res - probeDraw := by omega
    have hpost : W ⊆ safetyOp (probeGame floor probeDraw) W := by
      intro B hB
      rcases hB with rfl | rfl | rfl
      · refine ⟨?_, .actProbe, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨rfl, hfloorRes⟩
          · exact ⟨rfl, hfloorRes⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r0, by simp [probeGame, probeStep, hres, r0]⟩
          · exact ⟨r1, by simp [probeGame, probeStep, hres, r1]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, hstep⟩ := hne
          rcases hx with rfl | rfl
          · have hx' : x' = r0 := by
              simpa [probeGame, probeStep, hres, r0] using hstep
            subst hx'
            have ho' : o = .seenMode0 := by
              simpa [probeGame, probeObs, r0] using ho.symm
            subst ho'
            refine Or.inr (Or.inl ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, hzstep⟩
              rcases hz with rfl | rfl
              · simpa [probeGame, probeStep, hres, r0] using hzstep
              · have hyr1 : y = r1 := by
                  simpa [probeGame, probeStep, hres, r1] using hzstep
                subst hyr1
                simp [probeGame, probeObs, r1] at hyo
            · rintro rfl
              exact ⟨rfl, s0, Or.inl rfl, by simp [probeGame, probeStep, hres, s0, r0]⟩
          · have hx' : x' = r1 := by
              simpa [probeGame, probeStep, hres, r1] using hstep
            subst hx'
            have ho' : o = .seenMode1 := by
              simpa [probeGame, probeObs, r1] using ho.symm
            subst ho'
            refine Or.inr (Or.inr ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, hzstep⟩
              rcases hz with rfl | rfl
              · have hyr0 : y = r0 := by
                  simpa [probeGame, probeStep, hres, r0] using hzstep
                subst hyr0
                simp [probeGame, probeObs, r0] at hyo
              · simpa [probeGame, probeStep, hres, r1] using hzstep
            · rintro rfl
              exact ⟨rfl, s1, Or.inr rfl, by simp [probeGame, probeStep, hres, s1, r1]⟩
      · refine ⟨?_, .act0, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨rfl, hfloorSub⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨r0, by simp [probeGame, probeStep, r0]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, hstep⟩ := hne
          rcases hx with rfl
          have hx' : x' = r0 := by
            simpa [probeGame, probeStep, r0] using hstep
          subst hx'
          refine Or.inr (Or.inl ?_)
          ext y
          constructor
          · rintro ⟨_, z, rfl, hzstep⟩
            simpa [probeGame, probeStep, r0] using hzstep
          · rintro rfl
            exact ⟨ho, r0, rfl, by simp [probeGame, probeStep, r0]⟩
      · refine ⟨?_, .act1, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨rfl, hfloorSub⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨r1, by simp [probeGame, probeStep, r1]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, hstep⟩ := hne
          rcases hx with rfl
          have hx' : x' = r1 := by
            simpa [probeGame, probeStep, r1] using hstep
          subst hx'
          refine Or.inr (Or.inr ?_)
          ext y
          constructor
          · rintro ⟨_, z, rfl, hzstep⟩
            simpa [probeGame, probeStep, r1] using hzstep
          · rintro rfl
            exact ⟨ho, r1, rfl, by simp [probeGame, probeStep, r1]⟩
    exact postfixed_subset_winningBelief hpost (Or.inl rfl)

/-- Policy-level corollary of `probe_resolution_reserve_iff`. -/
theorem probe_exists_safe_policy_iff (floor probeDraw res : Nat) :
    (∃ π : ObsPolicy ProbeObs ProbeAct,
      SafeFrom (probeGame floor probeDraw) (probeInitBelief res) π) ↔
        floor + probeDraw ≤ res :=
  (winningBelief_iff_exists_safe_obs_policy (probeGame floor probeDraw) (probeInitBelief res)).symm.trans
    (probe_resolution_reserve_iff floor probeDraw res)

/-- Concrete strict separation witness:
1. At `floor = 3, probeDraw = 2, res = 4`, every state in `probeInitBelief 4` satisfies `Guard`,
   yet `probeInitBelief 4 ∉ WinningBelief (probeGame 3 2)`.
2. At `res = 5`, `probeInitBelief 5 ∈ WinningBelief (probeGame 3 2)`.
3. At `floor = 0, probeDraw = 2, res = 1`, `probeInitBelief 1 ∉ WinningBelief (probeGame 0 2)`,
   confirming zero `Nat`-subtraction truncation loophole. -/
theorem probe_headroom_strict_separation :
    (∀ x ∈ probeInitBelief 4, probeGuard 3 x) ∧
    probeInitBelief 4 ∉ WinningBelief (probeGame 3 2) ∧
    probeInitBelief 5 ∈ WinningBelief (probeGame 3 2) ∧
    probeInitBelief 1 ∉ WinningBelief (probeGame 0 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> exact ⟨rfl, by decide⟩
  · exact fun h => by
      have hle := (probe_resolution_reserve_iff 3 2 4).mp h
      omega
  · exact (probe_resolution_reserve_iff 3 2 5).mpr (by omega)
  · exact fun h => by
      have hle := (probe_resolution_reserve_iff 0 2 1).mp h
      omega


/-! ### Safety-Active Non-Product Coupled Feedback Witness (Shared-Bus Probe Sag) -/

/-- State of a probe subsystem on a shared power bus: in addition to mode, revelation,
liveness, and reserve, `partnerSagged` tracks whether the partner's one-time probe sag has
already hit this subsystem (not directly observed in `coupledLocalObs`). -/
structure CoupledProbeState where
  mode : Bool
  revealed : Bool
  partnerSagged : Bool
  alive : Bool
  res : Nat

/-- Observation map of the coupled probe subsystem (same coarse/revealed channel as
`probeObs`; `partnerSagged` remains hidden). -/
def coupledLocalObs (s : CoupledProbeState) : ProbeObs :=
  probeObs ⟨s.mode, s.revealed, s.alive, s.res⟩

/-- Safety guard: alive and reserve at or above `floor`. -/
def coupledLocalGuard (floor : Nat) (s : CoupledProbeState) : Prop :=
  s.alive = true ∧ floor ≤ s.res

/-- Deterministic one-step dynamics given a boolean `sag` indicating whether the partner
subsystem induces a cross-bus draw `crossDraw` on this step. Every debit checks
`floor + totalDraw ≤ s.res` BEFORE `Nat` subtraction to rule out truncation loopholes. -/
def coupledLocalNext (floor probeDraw crossDraw : Nat)
    (s : CoupledProbeState) (a : ProbeAct) (sag : Bool) : CoupledProbeState :=
  if s.alive = false then
    s
  else
    let extra : Nat := if sag then crossDraw else 0
    let sagged' : Bool := s.partnerSagged || sag
    match a with
    | .act0 =>
        if s.mode = false ∧ floor + extra ≤ s.res then
          { s with partnerSagged := sagged', res := s.res - extra }
        else
          { s with alive := false, partnerSagged := sagged', res := s.res - extra }
    | .act1 =>
        if s.mode = true ∧ floor + extra ≤ s.res then
          { s with partnerSagged := sagged', res := s.res - extra }
        else
          { s with alive := false, partnerSagged := sagged', res := s.res - extra }
    | .actProbe =>
        if floor + (probeDraw + extra) ≤ s.res then
          { s with revealed := true, partnerSagged := sagged', res := s.res - (probeDraw + extra) }
        else
          { s with alive := false, partnerSagged := sagged', res := s.res - (probeDraw + extra) }

/-- Local assume-guarantee transition relation: partner bus sag may arrive at most once
(only when `s.partnerSagged = false`), modeled locally as a nondeterministic disturbance. -/
def coupledLocalStep (floor probeDraw crossDraw : Nat)
    (s : CoupledProbeState) (a : ProbeAct) (s' : CoupledProbeState) : Prop :=
  ∃ sag : Bool,
    (sag = true → s.partnerSagged = false) ∧
    s' = coupledLocalNext floor probeDraw crossDraw s a sag

/-- Local partial-observation assume-guarantee game for one bus-coupled probe subsystem. -/
def coupledLocalGame (floor probeDraw crossDraw : Nat) :
    POGame CoupledProbeState ProbeAct ProbeObs where
  Step := coupledLocalStep floor probeDraw crossDraw
  obs := coupledLocalObs
  Guard := coupledLocalGuard floor

/-- Initial ambiguous belief at reserve `res`: both modes alive, unrevealed, unsagged. -/
def coupledLocalInitBelief (res : Nat) : Set CoupledProbeState :=
  { ⟨false, false, false, true, res⟩, ⟨true, false, false, true, res⟩ }

/-- Exact headroom threshold for one local bus-coupled probe game: winning requires reserve
headroom covering `floor + probeDraw + crossDraw`. -/
theorem coupledLocal_winning_iff (floor probeDraw crossDraw res : Nat) :
    coupledLocalInitBelief res ∈ WinningBelief (coupledLocalGame floor probeDraw crossDraw) ↔
      floor + probeDraw + crossDraw ≤ res := by
  constructor
  · intro hwin
    rw [winningBelief_unfold] at hwin
    obtain ⟨_, a, _, hnext⟩ := hwin
    cases a with
    | act0 =>
      let sFail : CoupledProbeState := ⟨true, false, false, false, res⟩
      have hmem : sFail ∈
          beliefNext (coupledLocalGame floor probeDraw crossDraw)
            (coupledLocalInitBelief res) .act0 .failed := by
        refine ⟨rfl, ⟨true, false, false, true, res⟩, Or.inr rfl, false, ?_, ?_⟩
        · intro h
          exact Bool.noConfusion h
        · simp [coupledLocalNext, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | act1 =>
      let sFail : CoupledProbeState := ⟨false, false, false, false, res⟩
      have hmem : sFail ∈
          beliefNext (coupledLocalGame floor probeDraw crossDraw)
            (coupledLocalInitBelief res) .act1 .failed := by
        refine ⟨rfl, ⟨false, false, false, true, res⟩, Or.inl rfl, false, ?_, ?_⟩
        · intro h
          exact Bool.noConfusion h
        · simp [coupledLocalNext, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | actProbe =>
      by_contra hlt
      have hlt' : ¬ floor + (probeDraw + crossDraw) ≤ res := by omega
      let sFail : CoupledProbeState :=
        ⟨false, false, true, false, res - (probeDraw + crossDraw)⟩
      have hmem : sFail ∈
          beliefNext (coupledLocalGame floor probeDraw crossDraw)
            (coupledLocalInitBelief res) .actProbe .failed := by
        refine ⟨rfl, ⟨false, false, false, true, res⟩, Or.inl rfl, true, fun _ => rfl, ?_⟩
        simp [coupledLocalNext, hlt', sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
  · intro hres
    let s0 : CoupledProbeState := ⟨false, false, false, true, res⟩
    let s1 : CoupledProbeState := ⟨true, false, false, true, res⟩
    let r0u : CoupledProbeState := ⟨false, true, false, true, res - probeDraw⟩
    let r0s : CoupledProbeState := ⟨false, true, true, true, res - (probeDraw + crossDraw)⟩
    let r1u : CoupledProbeState := ⟨true, true, false, true, res - probeDraw⟩
    let r1s : CoupledProbeState := ⟨true, true, true, true, res - (probeDraw + crossDraw)⟩
    let Binit : Set CoupledProbeState := coupledLocalInitBelief res
    let B0 : Set CoupledProbeState := { r0u, r0s }
    let B1 : Set CoupledProbeState := { r1u, r1s }
    let W : Set (Set CoupledProbeState) := { Binit, B0, B1 }
    have hfloorRes : floor ≤ res := by omega
    have hfloorProbe : floor + probeDraw ≤ res := by omega
    have hfloorBoth : floor + (probeDraw + crossDraw) ≤ res := by omega
    have hfloorSubProbe : floor ≤ res - probeDraw := by omega
    have hfloorSubCross : floor + crossDraw ≤ res - probeDraw := by omega
    have hfloorSubBoth : floor ≤ res - (probeDraw + crossDraw) := by omega
    have hsubEq : res - probeDraw - crossDraw = res - (probeDraw + crossDraw) :=
      Nat.sub_sub res probeDraw crossDraw
    have hpost : W ⊆ safetyOp (coupledLocalGame floor probeDraw crossDraw) W := by
      intro B hB
      rcases hB with rfl | rfl | rfl
      · refine ⟨?_, .actProbe, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl <;> exact ⟨rfl, hfloorRes⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r0u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorProbe, r0u]⟩
          · exact ⟨r1u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorProbe, r1u]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, sag, _, hstep⟩ := hne
          rcases hx with rfl | rfl
          · have ho' : o = .seenMode0 := by
              cases sag
              · have hx' : x' = r0u := by simpa [coupledLocalNext, hfloorProbe, r0u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0u] using ho.symm
              · have hx' : x' = r0s := by simpa [coupledLocalNext, hfloorBoth, r0s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0s] using ho.symm
            subst ho'
            refine Or.inr (Or.inl ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, zsag, _, hzstep⟩
              rcases hz with rfl | rfl
              · cases zsag
                · exact Or.inl (by simpa [coupledLocalNext, hfloorProbe, r0u] using hzstep)
                · exact Or.inr (by simpa [coupledLocalNext, hfloorBoth, r0s] using hzstep)
              · cases zsag
                · have hy : y = r1u := by simpa [coupledLocalNext, hfloorProbe, r1u] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r1u] at hyo
                · have hy : y = r1s := by simpa [coupledLocalNext, hfloorBoth, r1s] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r1s] at hyo
            · rintro (rfl | rfl)
              · exact ⟨rfl, s0, Or.inl rfl, false, fun h => Bool.noConfusion h,
                  by simp [coupledLocalNext, hfloorProbe, s0, r0u]⟩
              · exact ⟨rfl, s0, Or.inl rfl, true, fun _ => rfl,
                  by simp [coupledLocalNext, hfloorBoth, s0, r0s]⟩
          · have ho' : o = .seenMode1 := by
              cases sag
              · have hx' : x' = r1u := by simpa [coupledLocalNext, hfloorProbe, r1u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1u] using ho.symm
              · have hx' : x' = r1s := by simpa [coupledLocalNext, hfloorBoth, r1s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1s] using ho.symm
            subst ho'
            refine Or.inr (Or.inr ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, zsag, _, hzstep⟩
              rcases hz with rfl | rfl
              · cases zsag
                · have hy : y = r0u := by simpa [coupledLocalNext, hfloorProbe, r0u] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r0u] at hyo
                · have hy : y = r0s := by simpa [coupledLocalNext, hfloorBoth, r0s] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r0s] at hyo
              · cases zsag
                · exact Or.inl (by simpa [coupledLocalNext, hfloorProbe, r1u] using hzstep)
                · exact Or.inr (by simpa [coupledLocalNext, hfloorBoth, r1s] using hzstep)
            · rintro (rfl | rfl)
              · exact ⟨rfl, s1, Or.inr rfl, false, fun h => Bool.noConfusion h,
                  by simp [coupledLocalNext, hfloorProbe, s1, r1u]⟩
              · exact ⟨rfl, s1, Or.inr rfl, true, fun _ => rfl,
                  by simp [coupledLocalNext, hfloorBoth, s1, r1s]⟩
      · refine ⟨?_, .act0, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨rfl, hfloorSubProbe⟩
          · exact ⟨rfl, hfloorSubBoth⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r0u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubProbe, r0u]⟩
          · exact ⟨r0s, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubBoth, r0s]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, sag, hsag, hstep⟩ := hne
          have ho' : o = .seenMode0 := by
            rcases hx with rfl | rfl
            · cases sag
              · have hx' : x' = r0u := by simpa [coupledLocalNext, hfloorSubProbe, r0u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0u] using ho.symm
              · have hx' : x' = r0s := by
                  simpa [coupledLocalNext, hfloorSubCross, hsubEq, r0u, r0s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0s] using ho.symm
            · cases sag
              · have hx' : x' = r0s := by simpa [coupledLocalNext, hfloorSubBoth, r0s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0s] using ho.symm
              · exact Bool.noConfusion (hsag rfl)
          subst ho'
          refine Or.inr (Or.inl ?_)
          ext y
          constructor
          · rintro ⟨_, z, hz, zsag, hzsag, hzstep⟩
            rcases hz with rfl | rfl
            · cases zsag
              · exact Or.inl (by simpa [coupledLocalNext, hfloorSubProbe, r0u] using hzstep)
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubCross, hsubEq, r0u, r0s] using hzstep)
            · cases zsag
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubBoth, r0s] using hzstep)
              · exact Bool.noConfusion (hzsag rfl)
          · rintro (rfl | rfl)
            · exact ⟨rfl, r0u, Or.inl rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubProbe, r0u]⟩
            · exact ⟨rfl, r0s, Or.inr rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubBoth, r0s]⟩
      · refine ⟨?_, .act1, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨rfl, hfloorSubProbe⟩
          · exact ⟨rfl, hfloorSubBoth⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r1u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubProbe, r1u]⟩
          · exact ⟨r1s, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubBoth, r1s]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, sag, hsag, hstep⟩ := hne
          have ho' : o = .seenMode1 := by
            rcases hx with rfl | rfl
            · cases sag
              · have hx' : x' = r1u := by simpa [coupledLocalNext, hfloorSubProbe, r1u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1u] using ho.symm
              · have hx' : x' = r1s := by
                  simpa [coupledLocalNext, hfloorSubCross, hsubEq, r1u, r1s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1s] using ho.symm
            · cases sag
              · have hx' : x' = r1s := by simpa [coupledLocalNext, hfloorSubBoth, r1s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1s] using ho.symm
              · exact Bool.noConfusion (hsag rfl)
          subst ho'
          refine Or.inr (Or.inr ?_)
          ext y
          constructor
          · rintro ⟨_, z, hz, zsag, hzsag, hzstep⟩
            rcases hz with rfl | rfl
            · cases zsag
              · exact Or.inl (by simpa [coupledLocalNext, hfloorSubProbe, r1u] using hzstep)
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubCross, hsubEq, r1u, r1s] using hzstep)
            · cases zsag
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubBoth, r1s] using hzstep)
              · exact Bool.noConfusion (hzsag rfl)
          · rintro (rfl | rfl)
            · exact ⟨rfl, r1u, Or.inl rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubProbe, r1u]⟩
            · exact ⟨rfl, r1s, Or.inr rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubBoth, r1s]⟩
    exact postfixed_subset_winningBelief hpost (Or.inl rfl)

/-- Indicator for whether a partner action is a physical probe. -/
def isProbeAct : ProbeAct → Bool
  | .actProbe => true
  | _ => false

/-- Shared-bus sag trigger: fires when the local subsystem is unsagged and its partner probes. -/
def busSagFlag (s : CoupledProbeState) (partnerAct : ProbeAct) : Bool :=
  !s.partnerSagged && isProbeAct partnerAct

theorem busSagFlag_eq_true_imp_unsagged {s : CoupledProbeState} {a : ProbeAct}
    (h : busSagFlag s a = true) : s.partnerSagged = false := by
  unfold busSagFlag at h
  cases hps : s.partnerSagged with
  | false => rfl
  | true => simp [hps] at h

/-- Safety-active non-product feedback wiring between two probe subsystems on a shared power
bus: whenever partner `2` executes `actProbe` while subsystem `1` is unsagged, subsystem `1`
suffers a real reserve debit `cross₁` (and symmetrically for subsystem `2`). -/
def coupledBusWiring (floor₁ draw₁ cross₁ floor₂ draw₂ cross₂ : Nat) :
    CoupledWiring
      (coupledLocalGame floor₁ draw₁ cross₁)
      (coupledLocalGame floor₂ draw₂ cross₂) where
  CoupledStep p a p' :=
    p'.1 = coupledLocalNext floor₁ draw₁ cross₁ p.1 a.1 (busSagFlag p.1 a.2) ∧
    p'.2 = coupledLocalNext floor₂ draw₂ cross₂ p.2 a.2 (busSagFlag p.2 a.1)
  proj₁ x₁ _ _ a₂ _ _ h :=
    ⟨busSagFlag x₁ a₂, busSagFlag_eq_true_imp_unsagged, h.1⟩
  proj₂ _ x₂ a₁ _ _ _ h :=
    ⟨busSagFlag x₂ a₁, busSagFlag_eq_true_imp_unsagged, h.2⟩
  jointNonblocking x₁ x₂ a₁ a₂ _ _ :=
    ⟨coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂),
      coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁), rfl, rfl⟩

/-- Exact winning characterization of the coupled bus-sag plant: because both ambiguous
subsystems must probe at step 0, mutual bus sag occurs immediately, so the joint initial belief
is winning iff BOTH subsystems carry full coupled headroom `floorᵢ + drawᵢ + crossᵢ ≤ resᵢ`. -/
theorem coupledBus_winning_iff
    (floor₁ draw₁ cross₁ res₁ floor₂ draw₂ cross₂ res₂ : Nat) :
    (coupledLocalInitBelief res₁ ×ˢ coupledLocalInitBelief res₂) ∈
      WinningBelief (coupledPOGame (coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂)) ↔
        floor₁ + draw₁ + cross₁ ≤ res₁ ∧ floor₂ + draw₂ + cross₂ ≤ res₂ := by
  let W := coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂
  constructor
  · intro hwin
    rw [winningBelief_unfold] at hwin
    obtain ⟨_, ⟨a₁, a₂⟩, _, hnext⟩ := hwin
    have hfail1 : ∀ (x₁ : CoupledProbeState) (x₂ : CoupledProbeState),
        x₁ ∈ coupledLocalInitBelief res₁ → x₂ ∈ coupledLocalInitBelief res₂ →
        (coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂)).alive = false → False := by
      intro x₁ x₂ hx₁ hx₂ halive
      let p' : CoupledProbeState × CoupledProbeState :=
        (coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂),
         coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁))
      have hmem : p' ∈ beliefNext (coupledPOGame W)
          (coupledLocalInitBelief res₁ ×ˢ coupledLocalInitBelief res₂) (a₁, a₂)
          ((coupledPOGame W).obs p') :=
        ⟨rfl, (x₁, x₂), ⟨hx₁, hx₂⟩, rfl, rfl⟩
      have hguard := winningBelief_guard (hnext ((coupledPOGame W).obs p') ⟨p', hmem⟩) p' hmem
      have : p'.1.alive = true := hguard.1.1
      rw [halive] at this
      exact Bool.noConfusion this
    have hfail2 : ∀ (x₁ : CoupledProbeState) (x₂ : CoupledProbeState),
        x₁ ∈ coupledLocalInitBelief res₁ → x₂ ∈ coupledLocalInitBelief res₂ →
        (coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁)).alive = false → False := by
      intro x₁ x₂ hx₁ hx₂ halive
      let p' : CoupledProbeState × CoupledProbeState :=
        (coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂),
         coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁))
      have hmem : p' ∈ beliefNext (coupledPOGame W)
          (coupledLocalInitBelief res₁ ×ˢ coupledLocalInitBelief res₂) (a₁, a₂)
          ((coupledPOGame W).obs p') :=
        ⟨rfl, (x₁, x₂), ⟨hx₁, hx₂⟩, rfl, rfl⟩
      have hguard := winningBelief_guard (hnext ((coupledPOGame W).obs p') ⟨p', hmem⟩) p' hmem
      have : p'.2.alive = true := hguard.2.1
      rw [halive] at this
      exact Bool.noConfusion this
    cases a₁ with
    | act0 =>
      exfalso
      exact hfail1 ⟨true, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
        (Or.inr rfl) (Or.inl rfl) (by simp [coupledLocalNext])
    | act1 =>
      exfalso
      exact hfail1 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
        (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext])
    | actProbe =>
      cases a₂ with
      | act0 =>
        exfalso
        exact hfail2 ⟨false, false, false, true, res₁⟩ ⟨true, false, false, true, res₂⟩
          (Or.inl rfl) (Or.inr rfl) (by simp [coupledLocalNext])
      | act1 =>
        exfalso
        exact hfail2 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
          (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext])
      | actProbe =>
        constructor
        · by_contra hlt
          have hlt' : ¬ floor₁ + (draw₁ + cross₁) ≤ res₁ := by omega
          exact hfail1 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
            (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext, busSagFlag, isProbeAct, hlt'])
        · by_contra hlt
          have hlt' : ¬ floor₂ + (draw₂ + cross₂) ≤ res₂ := by omega
          exact hfail2 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
            (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext, busSagFlag, isProbeAct, hlt'])
  · rintro ⟨h₁, h₂⟩
    exact coupled_winningBelief_prod W
      ((coupledLocal_winning_iff floor₁ draw₁ cross₁ res₁).mpr h₁)
      ((coupledLocal_winning_iff floor₂ draw₂ cross₂ res₂).mpr h₂)

/-- Safety-active coupling separation: at `floor = 3, probeDraw = 2, crossDraw = 2, res = 5`,
each subsystem passes the isolated probe check (`probeInitBelief 5 ∈ WinningBelief (probeGame 3 2)`),
yet ignoring the partner's bus-sag coupling loses safety in the coupled plant (`∉ WinningBelief`),
whereas provisioning full coupled headroom (`res = 7`) restores safety. -/
theorem coupledBus_ignoring_coupling_fails :
    probeInitBelief 5 ∈ WinningBelief (probeGame 3 2) ∧
    (coupledLocalInitBelief 5 ×ˢ coupledLocalInitBelief 5) ∉
      WinningBelief (coupledPOGame (coupledBusWiring 3 2 2 3 2 2)) ∧
    (coupledLocalInitBelief 7 ×ˢ coupledLocalInitBelief 7) ∈
      WinningBelief (coupledPOGame (coupledBusWiring 3 2 2 3 2 2)) := by
  refine ⟨(probe_resolution_reserve_iff 3 2 5).mpr (by omega), ?_, ?_⟩
  · intro h
    have ⟨h1, _⟩ := (coupledBus_winning_iff 3 2 2 5 3 2 2 5).mp h
    omega
  · exact (coupledBus_winning_iff 3 2 2 7 3 2 2 7).mpr ⟨by omega, by omega⟩

/-- Non-vacuous instantiation of `coupled_partial_obs_nonblocking_viability` on the
safety-active shared-bus coupled probe plant: whenever both subsystems satisfy coupled
headroom `floorᵢ + drawᵢ + crossᵢ ≤ resᵢ`, purely local observation-history policies maintain
the joint `Becoming.Viability.Kernel` and the combined local reserve floor
`floor₁ + floor₂ ≤ res₁ + res₂`. -/
theorem coupledBusFeedback_viability
    (floor₁ draw₁ cross₁ res₁ floor₂ draw₂ cross₂ res₂ : Nat)
    (h₁ : floor₁ + draw₁ + cross₁ ≤ res₁) (h₂ : floor₂ + draw₂ + cross₂ ≤ res₂) :
    let G₁ := coupledLocalGame floor₁ draw₁ cross₁
    let G₂ := coupledLocalGame floor₂ draw₂ cross₂
    let W := coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂
    let B₁ := coupledLocalInitBelief res₁
    let B₂ := coupledLocalInitBelief res₂
    ∃ (π₁ : ObsPolicy ProbeObs ProbeAct) (π₂ : ObsPolicy ProbeObs ProbeAct),
      let P := coupledClosedLoopProcess W π₁ π₂
      let JointGuard : ((List ProbeObs × List ProbeObs) ×
          (CoupledProbeState × CoupledProbeState)) → Prop :=
        fun s => G₁.Guard s.2.1 ∧ G₂.Guard s.2.2 ∧
          floor₁ + floor₂ ≤ s.2.1.res + s.2.2.res
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        Becoming.Viability.Kernel P JointGuard (([], []), (x₁, x₂))) ∧
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        ∃ r : Becoming.Run P,
          r.state 0 = (([], []), (x₁, x₂)) ∧ ∀ n, JointGuard (r.state n)) := by
  have hB₁ := (coupledLocal_winning_iff floor₁ draw₁ cross₁ res₁).mpr h₁
  have hB₂ := (coupledLocal_winning_iff floor₂ draw₂ cross₂ res₂).mpr h₂
  obtain ⟨π₁, π₂, hkern, _, hrun⟩ :=
    coupled_partial_obs_nonblocking_viability
      (coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂)
      hB₁ hB₂
      (fun s => s.res) (fun s => s.res) floor₁ floor₂
      (fun _ hg => hg.2) (fun _ hg => hg.2)
  exact ⟨π₁, π₂, hkern, hrun⟩

end ConstructiveSynthesis.PartialObs
