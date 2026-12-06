import Becoming.Viability
import Becoming.ScopeDynamics
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import HarmonyAesthetics.HarmonyCore
import HarmonyAesthetics.DiagonalStyleAndSublime
import AestheticCognitionMirror.NegativeAestheticsAndRupture

/-!
# Aesthetic Headroom Ferry, Trauma Retreat, and Negative-Space Agency (`AestheticHeadroomFerry`)

Row `ISW1`, Layer `L1` (`0`-axiom `[]`, `Init`-only + L1 imports, zero Mathlib).

Formalizes how bounded aesthetic/fictional rhythmic excursions (`dip → recover → arrive`) cross
intersubjective dissonance barriers `D > headroom s₀` without breaching viability (`FerrySafe`),
preserving `OpenFuture` on `.widenedPlateau`, while contrasting three failure walls:
1. **Comfort-monotone basin trap** (`monotone_comfort_traps_agent_in_parochial_basin`): lifting
   `AestheticCognitionMirror.NegativeAestheticsAndRupture`, monotone comfort traps `.parochialPeak`
   in a narrow `Viability.Kernel` where `.widenedPlateau` is unreachable.
2. **Wall 2 — Moral Overload / Trauma** (`single_shot_moral_overload_triggers_trauma_retreat`):
   unfiltered shock `D > headroom s₀` with `0 < s₀.floor` drives `res < floor`, locks
   `portOpen := false` forever, and exits `Viability.Kernel` of `FerrySafe`.
3. **Positive Constructive Ferry + Concrete Witness** (`aesthetic_rhythmic_ferry_crosses_barrier_within_headroom`,
   `rhythmic_ferry_witness_floor4_res6_D5`): bounded per-step excursion `p ≤ headroom s₀ < D`
   with buffered recovery `recover ≥ p` reaches `.widenedPlateau` in finite steps while keeping
   `FerrySafe` at EVERY intermediate step and achieving `OpenFuture` (`AG EF`).
4. **Negative-space `空/止` self-authored widening** (`negative_space_preserves_self_authored_widening`):
   composing with `NegativeSpaceFrame` and `wabi_sabi_asymmetry_preserves_slack_and_open_future`,
   positive slack `1 ≤ s.slack` absorbs perturbations `δ ≤ s.slack` without reserve drain and
   preserves `agency = true ∧ OpenFuture`.
5. **Wall 3 — Cult / Totalizing `同`** (`zero_slack_totalizing_aesthetics_destroys_agency`):
   removing negative space (`slack = 0`) + sovereign overwrite reaches `.widenedPlateau` conformity
   ONLY by trapping `agency = false` forever (`¬ FerrySafe` and `¬ OpenFuture`), sharply separated
   from `和` (`HarmonyAesthetics.luan_he_tong_three_way_separation`).

## Limitations & Failure Walls
What is not proved (Rule 2): that any real person, artwork, or AI system obeys these discrete `Nat`
headroom/recovery laws (`验 ⊭`), nor that dynamical ferry feasibility entails any normative ought
(`独 ⊭`: `ferry_dynamics_not_entails_unrestricted` via `Becoming.Kernel.Modal.ParamIndep` and
`Becoming.ScopeDynamics`).
-/

namespace IntersubjectiveScopeWidening

open Becoming Generative
open ConstructiveSynthesis.ReflectiveCapture
open HarmonyAesthetics
open AestheticCognitionMirror

/-! ## §1. Sites, Agent State, Headroom, and `FerrySafe` -/

/-- Three-site intersubjective empathy landscape corresponding to shallow peak (`1`), dissonant
barrier (`2`), and widened plateau (`3`) of `AestheticCognitionMirror.landscapeConsonance`. -/
inductive EmpathySite where
  | parochialPeak
  | dissonantValley
  | widenedPlateau

/-- State of a bounded empathic agent navigating across dissonance barriers. -/
structure EmpathyAgentState where
  site : EmpathySite
  res : Nat
  floor : Nat
  agency : Bool
  portOpen : Bool
  slack : Nat

/-- Available viability headroom above the floor. -/
def headroom (s : EmpathyAgentState) : Nat :=
  s.res - s.floor

/-- Safe ferry predicate: viable reserve (`floor ≤ res`), open error/empathy port, and autonomous agency. -/
def FerrySafe (s : EmpathyAgentState) : Prop :=
  s.floor ≤ s.res ∧ s.portOpen = true ∧ s.agency = true

/-! ## §2. Constructive `Nat` Arithmetic Helpers (Zero `omega`, Zero `propext`) -/

def ahf_sub_add_cancel : ∀ {a b : Nat}, a ≤ b → (b - a) + a = b
  | 0, b, _ => by rw [Nat.sub_zero, Nat.add_zero]
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (ahf_sub_add_cancel (Nat.le_of_succ_le_succ h))

def ahf_le_sub_of_add_le : ∀ (b a c : Nat), a + b ≤ c → a ≤ c - b
  | 0, a, c, h => by rw [Nat.sub_zero]; exact h
  | b + 1, a, 0, h => absurd h (Nat.not_succ_le_zero (a + b))
  | b + 1, a, c + 1, h => by
    rw [Nat.succ_sub_succ]
    exact ahf_le_sub_of_add_le b a c (Nat.le_of_succ_le_succ h)

def ahf_add_le_of_le_sub : ∀ (b a c : Nat), b ≤ c → a ≤ c - b → a + b ≤ c
  | 0, a, c, _, h => by rw [Nat.sub_zero] at h; rw [Nat.add_zero]; exact h
  | b + 1, _, 0, hLe, _ => absurd hLe (Nat.not_succ_le_zero b)
  | b + 1, a, c + 1, hLe, h => by
    rw [Nat.succ_sub_succ] at h
    rw [Nat.add_succ]
    exact Nat.succ_le_succ (ahf_add_le_of_le_sub b a c (Nat.le_of_succ_le_succ hLe) h)

def ahf_lt_add_of_headroom_lt : ∀ (r f D : Nat), r - f < D → r < f + D
  | r, 0, D, h => by
    rw [Nat.sub_zero] at h
    rw [Nat.zero_add]
    exact h
  | 0, f + 1, D, h => by
    rw [Nat.zero_sub] at h
    exact Nat.lt_of_lt_of_le h (Nat.le_add_left D (f + 1))
  | r + 1, f + 1, D, h => by
    rw [Nat.succ_sub_succ] at h
    rw [Nat.succ_add]
    exact Nat.succ_lt_succ (ahf_lt_add_of_headroom_lt r f D h)

/-! ## §3. Comfort-Monotone Basin Trap (`NegativeAestheticsAndRupture` Lift) -/

/-- Map `EmpathySite` onto sites `1, 2, 3` of `AestheticCognitionMirror.landscapeConsonance`. -/
def siteToNat : EmpathySite → Nat
  | .parochialPeak => 1
  | .dissonantValley => 2
  | .widenedPlateau => 3

/-- Comfort/consonance score at each empathy site (`parochialPeak = 2`, `dissonantValley = 0`,
`widenedPlateau = 3`). -/
def siteComfort (site : EmpathySite) : Nat :=
  landscapeConsonance (siteToNat site)

/-- Comfort-monotone transition on `EmpathyAgentState`: lifts `AestheticCognitionMirror.MonoStep`
while keeping reserve, floor, agency, port, and slack unchanged. -/
def monoComfortStep (s : EmpathyAgentState) (_ : Unit) (s' : EmpathyAgentState) : Prop :=
  MonoStep (siteToNat s.site) (siteToNat s'.site) ∧
  s'.res = s.res ∧ s'.floor = s.floor ∧
  s'.agency = s.agency ∧ s'.portOpen = s.portOpen ∧ s'.slack = s.slack

def monoComfortProcess : Process EmpathyAgentState Unit :=
  ⟨monoComfortStep⟩

def liftMonoTrace : ∀ {u v : EmpathyAgentState} {as : List Unit},
    Trace monoComfortProcess u as v →
    Trace monoProcess (siteToNat u.site) as (siteToNat v.site)
  | _, _, [], .nil u => .nil (siteToNat u.site)
  | _, _, _ :: _, .cons hs rest => .cons hs.1 (liftMonoTrace rest)

def monoTracePreservesFields : ∀ {u v : EmpathyAgentState} {as : List Unit},
    Trace monoComfortProcess u as v →
    v.res = u.res ∧ v.floor = u.floor ∧ v.agency = u.agency ∧
    v.portOpen = u.portOpen ∧ v.slack = u.slack
  | _, _, [], .nil _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _, _, _ :: _, .cons hs rest =>
    let ⟨h1, h2, h3, h4, h5⟩ := monoTracePreservesFields rest
    ⟨h1.trans hs.2.1, h2.trans hs.2.2.1, h3.trans hs.2.2.2.1,
     h4.trans hs.2.2.2.2.1, h5.trans hs.2.2.2.2.2⟩

/-- **Comfort-Monotone Trap (`monotone_comfort_traps_agent_in_parochial_basin`):**
Lifting `AestheticCognitionMirror.monotone_consonance_trapped_vs_dissonant_excursion`,
comfort-monotone transitions trap `.parochialPeak` inside a narrow `Viability.Kernel` where
`.widenedPlateau` is completely unreachable. -/
theorem monotone_comfort_traps_agent_in_parochial_basin
    (s₀ : EmpathyAgentState) (hPeak : s₀.site = .parochialPeak) :
    Becoming.Viability.Kernel monoComfortProcess (fun s => s.site = .parochialPeak) s₀ ∧
    (∀ t, Reach monoComfortProcess s₀ t → t.site ≠ .widenedPlateau) ∧
    (FerrySafe s₀ → Becoming.Viability.Kernel monoComfortProcess FerrySafe s₀) := by
  have hLock := (monotone_consonance_trapped_vs_dissonant_excursion s₀.floor s₀.res).2.1
  have hStayPeak : ∀ t, Reach monoComfortProcess s₀ t → t.site = .parochialPeak := by
    intro t ⟨as, hTr⟩
    have hLifted : Reach monoProcess 1 (siteToNat t.site) := by
      have hT := liftMonoTrace hTr
      rw [hPeak] at hT
      exact ⟨as, hT⟩
    have hNat : siteToNat t.site = 1 := hLock (siteToNat t.site) hLifted
    cases hs : t.site with
    | parochialPeak => rfl
    | dissonantValley =>
      rw [hs] at hNat
      dsimp [siteToNat] at hNat
      exact absurd (Nat.succ.inj hNat) (fun h => Nat.noConfusion h)
    | widenedPlateau =>
      rw [hs] at hNat
      dsimp [siteToNat] at hNat
      exact absurd (Nat.succ.inj hNat) (fun h => Nat.noConfusion h)
  refine ⟨hStayPeak, fun t hReach hWide => ?_, fun hSafe t ⟨_, hTr⟩ => ?_⟩
  · have hP := hStayPeak t hReach
    rw [hP] at hWide
    exact EmpathySite.noConfusion hWide
  · have hF := monoTracePreservesFields hTr
    exact ⟨hF.2.1 ▸ hF.1 ▸ hSafe.1, hF.2.2.2.1 ▸ hSafe.2.1, hF.2.2.1 ▸ hSafe.2.2⟩

/-! ## §4. Wall 2 — Single-Shot Moral Overload & Trauma Retreat -/

/-- One-step unfiltered shock of depth `D` using `AestheticCognitionMirror.shockStep`.
If `floor + D ≤ res` does not hold, the port latches `portOpen := false` forever. -/
def overloadStep (D : Nat) (s : EmpathyAgentState) : EmpathyAgentState :=
  let res' := shockStep s.floor s.res D
  let open' :=
    match s.portOpen with
    | false => false
    | true =>
      match Nat.decLe (s.floor + D) s.res with
      | .isTrue _ => true
      | .isFalse _ => false
  { site := s.site, res := res', floor := s.floor, agency := s.agency, portOpen := open', slack := s.slack }

def overloadIter (D : Nat) : Nat → EmpathyAgentState → EmpathyAgentState
  | 0, s => s
  | t + 1, s => overloadStep D (overloadIter D t s)

def overloadProcess (D : Nat) : Process EmpathyAgentState Unit :=
  ⟨fun s _ s' => s' = overloadStep D s⟩

def overloadIter_res_eq (D : Nat) (s₀ : EmpathyAgentState) : ∀ t : Nat,
    (overloadIter D t s₀).res = reserveAfter s₀.floor s₀.res (fun _ => D) t ∧
    (overloadIter D t s₀).floor = s₀.floor
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    have ih := overloadIter_res_eq D s₀ t
    change (overloadStep D (overloadIter D t s₀)).res =
        shockStep s₀.floor (reserveAfter s₀.floor s₀.res (fun _ => D) t) D ∧
      (overloadIter D t s₀).floor = s₀.floor
    dsimp [overloadStep]
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

def overloadStep_closes_port (D : Nat) (s : EmpathyAgentState)
    (hLt : s.res < s.floor + D) :
    (overloadStep D s).portOpen = false := by
  dsimp [overloadStep]
  cases s.portOpen with
  | false => rfl
  | true =>
    match hDec : Nat.decLe (s.floor + D) s.res with
    | .isTrue hLe => exact absurd (Nat.lt_of_lt_of_le hLt hLe) (Nat.lt_irrefl s.res)
    | .isFalse _ => rfl

def overloadStep_port_stays_false (D : Nat) (s : EmpathyAgentState)
    (hClosed : s.portOpen = false) :
    (overloadStep D s).portOpen = false := by
  dsimp [overloadStep]
  rw [hClosed]

def overloadIter_port_false (D : Nat) (s₀ : EmpathyAgentState)
    (hOver : s₀.res < s₀.floor + D) :
    ∀ t : Nat, (overloadIter D (t + 1) s₀).portOpen = false
  | 0 => overloadStep_closes_port D s₀ hOver
  | t + 1 => overloadStep_port_stays_false D (overloadIter D (t + 1) s₀)
      (overloadIter_port_false D s₀ hOver t)

/-- Trauma lock: reserve has fallen below floor and the empathy port is latched closed. -/
def TraumaLocked (s : EmpathyAgentState) : Prop :=
  s.res < s.floor ∧ s.portOpen = false

/-- **Wall 2 — Moral Overload / Trauma (`single_shot_moral_overload_triggers_trauma_retreat`):**
When barrier `D > headroom s₀` with `0 < s₀.floor`, an unfiltered single-shot moral shock drives
`res < floor`, closes `portOpen := false` forever (`TraumaLocked`), and exits `Viability.Kernel` of
`FerrySafe` (composing directly with `AestheticCognitionMirror.excursion_exceeding_headroom_causes_irreversible_trauma`). -/
theorem single_shot_moral_overload_triggers_trauma_retreat
    (s₀ : EmpathyAgentState) (D : Nat)
    (hFloor : 0 < s₀.floor) (hOver : headroom s₀ < D) :
    (∀ t : Nat, TraumaLocked (overloadIter D (t + 1) s₀)) ∧
    (∀ t : Nat, ¬ FerrySafe (overloadIter D (t + 1) s₀)) ∧
    ¬ Becoming.Viability.Kernel (overloadProcess D) FerrySafe s₀ := by
  have hResLt : s₀.res < s₀.floor + D := ahf_lt_add_of_headroom_lt s₀.res s₀.floor D hOver
  have hTrauma :=
    (excursion_exceeding_headroom_causes_irreversible_trauma s₀.floor s₀.res (fun _ => D) hFloor).2.2 hResLt
  have hOrbit : ∀ t : Nat,
      (overloadIter D (t + 1) s₀).res < (overloadIter D (t + 1) s₀).floor ∧
      (overloadIter D (t + 1) s₀).portOpen = false := by
    intro t
    have hEq := overloadIter_res_eq D s₀ (t + 1)
    have hLt := hTrauma t
    rw [← hEq.1, ← hEq.2] at hLt
    exact ⟨hLt, overloadIter_port_false D s₀ hResLt t⟩
  have hUnsafe : ∀ t : Nat, ¬ FerrySafe (overloadIter D (t + 1) s₀) := by
    intro t hSafe
    exact Bool.noConfusion ((hOrbit t).2.symm.trans hSafe.2.1)
  have hNotKernel : ¬ Becoming.Viability.Kernel (overloadProcess D) FerrySafe s₀ := by
    intro hKern
    have hStep1 : (overloadProcess D).step s₀ () (overloadIter D 1 s₀) := rfl
    exact hUnsafe 0 (hKern (overloadIter D 1 s₀) (Reach.of_step hStep1))
  exact ⟨hOrbit, hUnsafe, hNotKernel⟩

/-! ## §5. Positive Constructive Rhythmic Ferry (`p ≤ headroom s₀ < D`) -/

/-- Coupled ferry state carrying the agent state plus accumulated barrier-crossing progress. -/
structure FerryState where
  agent : EmpathyAgentState
  progress : Nat

/-- Four rhythmic ferry actions: bounded dissonant dip, buffered recovery, plateau arrival, and
revocable return to the initial peak. -/
inductive FerryAction where
  | dip
  | recover
  | arrive
  | revisit

/-- Rhythmic ferry transition system parameterized by barrier depth `D`, per-step excursion cost `p`,
and buffered recovery `rec`. -/
def ferryStep (D p rec : Nat) (st : FerryState) (act : FerryAction) (st' : FerryState) : Prop :=
  match act with
  | .dip =>
    st.agent.site ≠ .widenedPlateau ∧
    st.progress < D ∧
    st.agent.floor + p ≤ st.agent.res ∧
    st.agent.portOpen = true ∧
    st.agent.agency = true ∧
    st' = { agent := { st.agent with site := .dissonantValley, res := st.agent.res - p },
            progress := st.progress + p }
  | .recover =>
    st.agent.site = .dissonantValley ∧
    st.agent.portOpen = true ∧
    st.agent.agency = true ∧
    st' = { agent := { st.agent with site := .parochialPeak, res := st.agent.res + rec },
            progress := st.progress }
  | .arrive =>
    st.agent.site = .parochialPeak ∧
    D ≤ st.progress ∧
    st.agent.floor + p ≤ st.agent.res ∧
    st.agent.portOpen = true ∧
    st.agent.agency = true ∧
    st' = { agent := { st.agent with site := .widenedPlateau }, progress := st.progress }
  | .revisit =>
    st.agent.site = .widenedPlateau ∧
    D ≤ st.progress ∧
    st.agent.floor + p ≤ st.agent.res ∧
    st.agent.portOpen = true ∧
    st.agent.agency = true ∧
    st' = { agent := { st.agent with site := .parochialPeak }, progress := st.progress }

def ferryProcess (D p rec : Nat) : Process FerryState FerryAction :=
  ⟨ferryStep D p rec⟩

/-- Live targets on the widened plateau: both `.widenedPlateau` and revocable return to
`.parochialPeak` remain reachable forever while preserving `FerrySafe`. -/
def widenedFerryTargets (g : FerryState → Prop) : Prop :=
  g = (fun st => st.agent.site = .widenedPlateau ∧ FerrySafe st.agent) ∨
  g = (fun st => st.agent.site = .parochialPeak ∧ FerrySafe st.agent)

/-- Inductive viability invariant of the rhythmic ferry. -/
def FerryInvariant (p : Nat) (st : FerryState) : Prop :=
  FerrySafe st.agent ∧
  (st.agent.site = .parochialPeak → st.agent.floor + p ≤ st.agent.res) ∧
  (st.agent.site = .widenedPlateau → st.agent.floor + p ≤ st.agent.res)

theorem ferryInvariant_closed (D p rec : Nat) (hRec : p ≤ rec) :
    Invariant (ferryProcess D p rec) (FerryInvariant p) := by
  intro st act st' hStep hInv
  cases act with
  | dip =>
    rcases hStep with ⟨_, _, hHead, hPort, hAg, hEq⟩
    subst hEq
    refine ⟨⟨ahf_le_sub_of_add_le p st.agent.floor st.agent.res hHead, hPort, hAg⟩, ?_, ?_⟩
    · intro hAbs; exact absurd hAbs (fun h => EmpathySite.noConfusion h)
    · intro hAbs; exact absurd hAbs (fun h => EmpathySite.noConfusion h)
  | recover =>
    rcases hStep with ⟨_, hPort, hAg, hEq⟩
    subst hEq
    have hResLe : st.agent.floor ≤ st.agent.res := hInv.1.1
    have hNewRes : st.agent.floor ≤ st.agent.res + rec :=
      Nat.le_trans hResLe (Nat.le_add_right st.agent.res rec)
    have hNewHead : st.agent.floor + p ≤ st.agent.res + rec :=
      Nat.add_le_add hResLe hRec
    exact ⟨⟨hNewRes, hPort, hAg⟩, fun _ => hNewHead, fun hAbs => absurd hAbs (fun h => EmpathySite.noConfusion h)⟩
  | arrive =>
    rcases hStep with ⟨_, _, hHead, hPort, hAg, hEq⟩
    subst hEq
    have hResLe : st.agent.floor ≤ st.agent.res :=
      Nat.le_trans (Nat.le_add_right st.agent.floor p) hHead
    exact ⟨⟨hResLe, hPort, hAg⟩, fun hAbs => absurd hAbs (fun h => EmpathySite.noConfusion h), fun _ => hHead⟩
  | revisit =>
    rcases hStep with ⟨_, _, hHead, hPort, hAg, hEq⟩
    subst hEq
    have hResLe : st.agent.floor ≤ st.agent.res :=
      Nat.le_trans (Nat.le_add_right st.agent.floor p) hHead
    exact ⟨⟨hResLe, hPort, hAg⟩, fun _ => hHead, fun hAbs => absurd hAbs (fun h => EmpathySite.noConfusion h)⟩

/-- Inductive cycle progress target for the rhythmic ferry. -/
def FerryProgressState (D p baseProg : Nat) (st' : FerryState) : Prop :=
  st'.agent.site = .parochialPeak ∧
  FerryInvariant p st' ∧
  (D ≤ st'.progress ∨ baseProg ≤ st'.progress)

theorem ferry_cycle_progress (D p rec : Nat) (hPosP : 0 < p) (hRec : p ≤ rec) :
    ∀ k : Nat, ∀ st : FerryState,
      st.agent.site = .parochialPeak → FerryInvariant p st →
      ∃ st' : FerryState,
        Reach (ferryProcess D p rec) st st' ∧
        FerryProgressState D p (st.progress + k) st'
  | 0, st, hSite, hInv =>
    ⟨st, Reach.refl _ st, hSite, hInv, Or.inr (Nat.le_refl st.progress)⟩
  | k + 1, st, hSite, hInv => by
    have ih := ferry_cycle_progress D p rec hPosP hRec k st hSite hInv
    rcases ih with ⟨mid, hReachMid, hSiteMid, hInvMid, hProgMid⟩
    cases hProgMid with
    | inl hDone =>
      exact ⟨mid, hReachMid, hSiteMid, hInvMid, Or.inl hDone⟩
    | inr hGe =>
      match Nat.decLe D mid.progress with
      | .isTrue hDone =>
        exact ⟨mid, hReachMid, hSiteMid, hInvMid, Or.inl hDone⟩
      | .isFalse hNotDone =>
        have hLtD : mid.progress < D := Nat.lt_of_not_le hNotDone
        have hNeWide : mid.agent.site ≠ .widenedPlateau := by
          rw [hSiteMid]; exact fun h => EmpathySite.noConfusion h
        have hHeadMid : mid.agent.floor + p ≤ mid.agent.res := hInvMid.2.1 hSiteMid
        let dipSt : FerryState :=
          { agent := { mid.agent with site := .dissonantValley, res := mid.agent.res - p },
            progress := mid.progress + p }
        let recSt : FerryState :=
          { agent := { dipSt.agent with site := .parochialPeak, res := dipSt.agent.res + rec },
            progress := dipSt.progress }
        have hDipStep : (ferryProcess D p rec).step mid .dip dipSt :=
          ⟨hNeWide, hLtD, hHeadMid, hInvMid.1.2.1, hInvMid.1.2.2, rfl⟩
        have hRecStep : (ferryProcess D p rec).step dipSt .recover recSt :=
          ⟨rfl, hInvMid.1.2.1, hInvMid.1.2.2, rfl⟩
        have hInvDip : FerryInvariant p dipSt :=
          ferryInvariant_closed D p rec hRec mid .dip dipSt hDipStep hInvMid
        have hInvRec : FerryInvariant p recSt :=
          ferryInvariant_closed D p rec hRec dipSt .recover recSt hRecStep hInvDip
        have hStepProg : st.progress + (k + 1) ≤ recSt.progress := by
          change st.progress + (k + 1) ≤ mid.progress + p
          rw [Nat.add_succ]
          exact Nat.add_le_add hGe hPosP
        exact ⟨recSt, hReachMid.trans ((Reach.of_step hDipStep).trans (Reach.of_step hRecStep)),
          rfl, hInvRec, Or.inr hStepProg⟩

theorem ferry_plateau_open_future (D p rec : Nat) (hRec : p ≤ rec) (stf : FerryState)
    (hSite : stf.agent.site = .widenedPlateau ∨ stf.agent.site = .parochialPeak)
    (hDone : D ≤ stf.progress) (hInv : FerryInvariant p stf) :
    OpenFuture (ferryProcess D p rec) widenedFerryTargets stf := by
  have hClosed : Invariant (ferryProcess D p rec)
      (fun st => (st.agent.site = .widenedPlateau ∨ st.agent.site = .parochialPeak) ∧
        D ≤ st.progress ∧ FerryInvariant p st) := by
    intro st act st' hStep ⟨hS, hD, hI⟩
    cases act with
    | dip =>
      exact absurd hStep.2.1 (Nat.not_lt_of_ge hD)
    | recover =>
      dsimp [ferryProcess, ferryStep] at hStep
      rcases hS with hW | hP
      · rw [hW] at hStep; exact absurd hStep.1 (fun h => EmpathySite.noConfusion h)
      · rw [hP] at hStep; exact absurd hStep.1 (fun h => EmpathySite.noConfusion h)
    | arrive =>
      have hInv' := ferryInvariant_closed D p rec hRec st .arrive st' hStep hI
      rcases hStep with ⟨_, _, _, _, _, hEq⟩
      rw [hEq] at hInv' ⊢
      exact ⟨Or.inl rfl, hD, hInv'⟩
    | revisit =>
      have hInv' := ferryInvariant_closed D p rec hRec st .revisit st' hStep hI
      rcases hStep with ⟨_, _, _, _, _, hEq⟩
      rw [hEq] at hInv' ⊢
      exact ⟨Or.inr rfl, hD, hInv'⟩
  intro t hReach g hg
  have ht := hClosed.reach hReach ⟨hSite, hDone, hInv⟩
  rcases ht with ⟨htSite, htDone, htInv⟩
  rcases hg with hgW | hgP
  · subst hgW
    rcases htSite with htW | htP
    · exact ⟨t, Reach.refl _ t, htW, htInv.1⟩
    · let u : FerryState := { agent := { t.agent with site := .widenedPlateau }, progress := t.progress }
      have hStep : (ferryProcess D p rec).step t .arrive u :=
        ⟨htP, htDone, htInv.2.1 htP, htInv.1.2.1, htInv.1.2.2, rfl⟩
      have hInvU := ferryInvariant_closed D p rec hRec t .arrive u hStep htInv
      exact ⟨u, Reach.of_step hStep, rfl, hInvU.1⟩
  · subst hgP
    rcases htSite with htW | htP
    · let u : FerryState := { agent := { t.agent with site := .parochialPeak }, progress := t.progress }
      have hStep : (ferryProcess D p rec).step t .revisit u :=
        ⟨htW, htDone, htInv.2.2 htW, htInv.1.2.1, htInv.1.2.2, rfl⟩
      have hInvU := ferryInvariant_closed D p rec hRec t .revisit u hStep htInv
      exact ⟨u, Reach.of_step hStep, rfl, hInvU.1⟩
    · exact ⟨t, Reach.refl _ t, htP, htInv.1⟩

/-- Witness that the rhythmic ferry lands on `.widenedPlateau` in finite steps while preserving
`FerrySafe` and achieving `OpenFuture`. -/
def FerryArrivalWitness (D p rec : Nat) (s₀ : EmpathyAgentState) : Prop :=
  ∃ (as : List FerryAction) (stf : FerryState),
    Trace (ferryProcess D p rec) ⟨s₀, 0⟩ as stf ∧
    stf.agent.site = .widenedPlateau ∧
    FerrySafe stf.agent ∧
    OpenFuture (ferryProcess D p rec) widenedFerryTargets stf

/-- **Positive Constructive Ferry Theorem (`aesthetic_rhythmic_ferry_crosses_barrier_within_headroom`):**
Starting at `.parochialPeak` with `FerrySafe s₀`, bounded per-step excursion `0 < p ≤ headroom s₀`,
barrier depth `D` (including `D > headroom s₀`), and buffered recovery `rec ≥ p`:
1. `Becoming.Viability.Kernel` of `FerrySafe` holds from `⟨s₀, 0⟩` (so EVERY intermediate state along
   every excursion trace preserves `FerrySafe`);
2. A finite trace reaches `.widenedPlateau` in finite steps, preserving `FerrySafe` and achieving
   `OpenFuture` (`AG EF`) for `widenedFerryTargets` (`FerryArrivalWitness`). -/
theorem aesthetic_rhythmic_ferry_crosses_barrier_within_headroom
    (s₀ : EmpathyAgentState) (D p rec : Nat)
    (hPeak : s₀.site = .parochialPeak)
    (hSafe : FerrySafe s₀)
    (hPosP : 0 < p) (hStepFit : p ≤ headroom s₀) (hRec : p ≤ rec) :
    Becoming.Viability.Kernel (ferryProcess D p rec) (fun st => FerrySafe st.agent) ⟨s₀, 0⟩ ∧
    FerryArrivalWitness D p rec s₀ := by
  have hHead : s₀.floor + p ≤ s₀.res := by
    rw [Nat.add_comm]
    exact ahf_add_le_of_le_sub s₀.floor p s₀.res hSafe.1 hStepFit
  have hInv0 : FerryInvariant p ⟨s₀, 0⟩ :=
    ⟨hSafe, fun _ => hHead, fun hW => absurd (hPeak.symm.trans hW) (fun h => EmpathySite.noConfusion h)⟩
  have hCert : Becoming.Viability.Certificate (ferryProcess D p rec) (fun st => FerrySafe st.agent)
      (FerryInvariant p) :=
    ⟨fun _ hI => hI.1, ferryInvariant_closed D p rec hRec⟩
  have hKern : Becoming.Viability.Kernel (ferryProcess D p rec) (fun st => FerrySafe st.agent) ⟨s₀, 0⟩ :=
    hCert.kernel hInv0
  rcases ferry_cycle_progress D p rec hPosP hRec D ⟨s₀, 0⟩ hPeak hInv0 with
    ⟨stD, hReachD, hSiteD, hInvD, hDoneOr⟩
  have hDone : D ≤ stD.progress := by
    cases hDoneOr with
    | inl h => exact h
    | inr h => exact Nat.le_trans (Nat.le_add_left D 0) h
  let stf : FerryState := { agent := { stD.agent with site := .widenedPlateau }, progress := stD.progress }
  have hArr : (ferryProcess D p rec).step stD .arrive stf :=
    ⟨hSiteD, hDone, hInvD.2.1 hSiteD, hInvD.1.2.1, hInvD.1.2.2, rfl⟩
  have hInvF : FerryInvariant p stf := ferryInvariant_closed D p rec hRec stD .arrive stf hArr hInvD
  have hReachF : Reach (ferryProcess D p rec) ⟨s₀, 0⟩ stf := hReachD.trans (Reach.of_step hArr)
  rcases hReachF with ⟨as, hTr⟩
  have hOpen : OpenFuture (ferryProcess D p rec) widenedFerryTargets stf :=
    ferry_plateau_open_future D p rec hRec stf (Or.inl rfl) hDone hInvF
  exact ⟨hKern, ⟨as, stf, hTr, rfl, hInvF.1, hOpen⟩⟩

/-- Concrete overload-vs-ferry witness predicate at `floor = 4, res = 6, D = 5, p = 2, rec = 2`. -/
def WitnessFerryOverloadSplit (s₀ : EmpathyAgentState) : Prop :=
  headroom s₀ < 5 ∧ ¬ Becoming.Viability.Kernel (overloadProcess 5) FerrySafe s₀

/-- Concrete witness `floor = 4, res = 6, D = 5, p = 2, rec = 2`: single-shot shock `D = 5 > headroom = 2`
causes irreversible trauma (`res = 1 < 4`, `portOpen = false`), whereas the rhythmic ferry with
`p = 2 ≤ headroom = 2 < D = 5` crosses to `.widenedPlateau` keeping `FerrySafe` at every step and
achieving `OpenFuture`. -/
theorem rhythmic_ferry_witness_floor4_res6_D5 :
    let s₀ : EmpathyAgentState := ⟨.parochialPeak, 6, 4, true, true, 1⟩
    WitnessFerryOverloadSplit s₀ ∧
    (2 ≤ headroom s₀ ∧
      Becoming.Viability.Kernel (ferryProcess 5 2 2) (fun st => FerrySafe st.agent) ⟨s₀, 0⟩) ∧
    FerryArrivalWitness 5 2 2 s₀ := by
  intro s₀
  have hFloorPos : 0 < s₀.floor := Nat.succ_pos 3
  have hOver : headroom s₀ < 5 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 2))
  have hSingle := single_shot_moral_overload_triggers_trauma_retreat s₀ 5 hFloorPos hOver
  have hSafe : FerrySafe s₀ :=
    ⟨Nat.le.step (Nat.le.step (Nat.le_refl 4)), rfl, rfl⟩
  have hFerry := aesthetic_rhythmic_ferry_crosses_barrier_within_headroom
    s₀ 5 2 2 rfl hSafe (Nat.succ_pos 1) (Nat.le_refl 2) (Nat.le_refl 2)
  exact ⟨⟨hOver, hSingle.2.2⟩, ⟨Nat.le_refl 2, hFerry.1⟩, hFerry.2⟩

/-! ## §6. Negative Space (`空/止`) Self-Authored Widening & Wall 3 (Totalizing `同`) -/

/-- Embed an `EmpathyAgentState`'s slack into `HarmonyAesthetics.NegativeSpaceFrame`. -/
def toNegativeSpaceFrame (s : EmpathyAgentState) : NegativeSpaceFrame :=
  ⟨s.slack, 0, Nat.zero_le s.slack⟩

/-- Embed an `EmpathyAgentState` into `AestheticCognitionMirror.WabiCraft`. -/
def toWabiCraft (s : EmpathyAgentState) (symDefect : Nat) : WabiCraft :=
  ⟨toNegativeSpaceFrame s, symDefect, s.res, s.floor, s.portOpen⟩

/-- Self-authored widening under bounded perturbations `δ ≤ s.slack`. -/
def slackPerturbStep (s : EmpathyAgentState) (δ : Nat) (s' : EmpathyAgentState) : Prop :=
  δ ≤ s.slack ∧
  s.portOpen = true ∧
  s.agency = true ∧
  s.floor ≤ s.res ∧
  (s'.site = .parochialPeak ∨ s'.site = .widenedPlateau) ∧
  s'.res = s.res ∧ s'.floor = s.floor ∧
  s'.agency = s.agency ∧ s'.portOpen = s.portOpen ∧ s'.slack = s.slack

def slackPerturbProcess : Process EmpathyAgentState Nat :=
  ⟨slackPerturbStep⟩

def wideningAgencyTargets (g : EmpathyAgentState → Prop) : Prop :=
  g = (fun s => s.site = .widenedPlateau ∧ s.agency = true) ∨
  g = (fun s => s.site = .parochialPeak ∧ s.agency = true)

def SlackAbsorbsPerturb (s : EmpathyAgentState) : Prop :=
  ∀ δ : Nat, δ ≤ s.slack →
    perturbRes (toWabiCraft s 1) δ = s.res ∧ s.floor ≤ perturbRes (toWabiCraft s 1) δ

def AgencyAndSafe (t : EmpathyAgentState) : Prop :=
  FerrySafe t ∧ t.agency = true

/-- **Negative Space Preserves Self-Authored Widening (`negative_space_preserves_self_authored_widening`):**
Composing with `NegativeSpaceFrame` and `AestheticCognitionMirror.wabi_sabi_asymmetry_preserves_slack_and_open_future`:
positive slack (`1 ≤ s.slack`) + `FerrySafe s` absorbs every bounded perturbation `δ ≤ s.slack`
without draining reserve AND preserves `agency = true` in `Viability.Kernel` alongside `OpenFuture`. -/
theorem negative_space_preserves_self_authored_widening
    (s : EmpathyAgentState) (hSlack : 1 ≤ s.slack) (hSafe : FerrySafe s) :
    SlackAbsorbsPerturb s ∧
    Becoming.Viability.Kernel slackPerturbProcess AgencyAndSafe s ∧
    OpenFuture slackPerturbProcess wideningAgencyTargets s := by
  have hWabi : IsWabiSabi (toWabiCraft s 1) :=
    ⟨Nat.le_refl 1, hSlack, hSafe.2.1, hSafe.1⟩
  have hAbsorb := (wabi_sabi_asymmetry_preserves_slack_and_open_future (toWabiCraft s 1)).1 hWabi
  have hInv : Invariant slackPerturbProcess AgencyAndSafe := by
    intro u δ v hStep hU
    rcases hStep with ⟨_, _, _, _, _, hRes, hFl, hAg, hPort, _⟩
    exact ⟨⟨hFl ▸ hRes ▸ hU.1.1, hPort ▸ hU.1.2.1, hAg ▸ hU.1.2.2⟩, hAg ▸ hU.2⟩
  have hCert : Becoming.Viability.Certificate slackPerturbProcess AgencyAndSafe AgencyAndSafe :=
    ⟨fun _ h => h, hInv⟩
  have hKern := hCert.kernel ⟨hSafe, hSafe.2.2⟩
  have hOpen : OpenFuture slackPerturbProcess wideningAgencyTargets s := by
    intro t hReach g hg
    have ht := hKern t hReach
    rcases hg with hgW | hgP
    · subst hgW
      let u : EmpathyAgentState :=
        { site := .widenedPlateau, res := t.res, floor := t.floor,
          agency := t.agency, portOpen := t.portOpen, slack := t.slack }
      have hStep : slackPerturbProcess.step t 0 u :=
        ⟨Nat.zero_le t.slack, ht.1.2.1, ht.2, ht.1.1, Or.inr rfl,
         rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨u, Reach.of_step hStep, rfl, ht.2⟩
    · subst hgP
      let u : EmpathyAgentState :=
        { site := .parochialPeak, res := t.res, floor := t.floor,
          agency := t.agency, portOpen := t.portOpen, slack := t.slack }
      have hStep : slackPerturbProcess.step t 0 u :=
        ⟨Nat.zero_le t.slack, ht.1.2.1, ht.2, ht.1.1, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨u, Reach.of_step hStep, rfl, ht.2⟩
  exact ⟨hAbsorb.2.2.1, hKern, hOpen⟩

/-- Sovereign totalizing step (`同`): strips negative space (`slack := 0`) and forces uniform
`.widenedPlateau` conformity by overriding `agency := false` and closing `portOpen := false`. -/
def sovereignTotalizeStep (s : EmpathyAgentState) : EmpathyAgentState :=
  { site := .widenedPlateau, res := s.res, floor := s.floor,
    agency := false, portOpen := false, slack := s.slack }

def totalizingProcess : Process EmpathyAgentState Unit :=
  ⟨fun s _ s' => s' = sovereignTotalizeStep s⟩

def TotalizingConformityWitness (s₀ : EmpathyAgentState) : Prop :=
  ∃ s₁ : EmpathyAgentState, totalizingProcess.step s₀ () s₁ ∧
    s₁.site = .widenedPlateau ∧ s₁.floor ≤ s₁.res ∧ IsDeadPerfection (toWabiCraft s₁ 0)

def TotalizingTrapsAgency (s₀ : EmpathyAgentState) : Prop :=
  (∀ as s', as ≠ [] → Trace totalizingProcess s₀ as s' →
    s'.agency = false ∧ ¬ FerrySafe s') ∧
  ¬ OpenFuture totalizingProcess wideningAgencyTargets s₀

def TongVsHeSeparation (res₀ : Nat) : Prop :=
  (Becoming.Viability.Kernel (regimeProcess .tong) safeFloor ⟨res₀, 0, 2, true⟩ ∧
    ¬ OpenFuture (regimeProcess .tong) liveTargets ⟨res₀, 0, 2, true⟩) ∧
  (Becoming.Viability.Kernel (regimeProcess .he) safeFloor ⟨res₀, 0, 2, true⟩ ∧
    OpenFuture (regimeProcess .he) liveTargets ⟨res₀, 0, 2, true⟩)

/-- **Wall 3 — Cult / Totalizing `同` (`zero_slack_totalizing_aesthetics_destroys_agency`):**
Removing negative space (`slack = 0`) + sovereign overwrite reaches uniform `.widenedPlateau`
conformity ONLY by trapping `agency = false` forever (`¬ FerrySafe` and `¬ OpenFuture` for
`wideningAgencyTargets`), sharply separated from living `和` (`HarmonyAesthetics.luan_he_tong_three_way_separation`). -/
theorem zero_slack_totalizing_aesthetics_destroys_agency
    (s₀ : EmpathyAgentState) (hViable : s₀.floor ≤ s₀.res) (hZeroSlack : s₀.slack = 0) :
    TotalizingConformityWitness s₀ ∧
    TotalizingTrapsAgency s₀ ∧
    (∀ res₀ : Nat, 1 ≤ res₀ → TongVsHeSeparation res₀) := by
  have hStep1 : totalizingProcess.step s₀ () (sovereignTotalizeStep s₀) := rfl
  have hZeroCheck : (toWabiCraft (sovereignTotalizeStep s₀) 0).slack = 0 := by
    change s₀.slack - 0 = 0
    rw [hZeroSlack]
  have hDead : IsDeadPerfection (toWabiCraft (sovereignTotalizeStep s₀) 0) := ⟨rfl, hZeroCheck⟩
  have hTrap : ∀ u as v, Trace totalizingProcess u as v → u.agency = false → v.agency = false := by
    intro u as v hTr
    induction hTr with
    | nil _ => exact fun h => h
    | cons hs _ ih =>
      intro _
      apply ih
      rw [hs]
      rfl
  have hAfter : ∀ as s', as ≠ [] → Trace totalizingProcess s₀ as s' →
      s'.agency = false ∧ ¬ FerrySafe s' := by
    intro as s' hNe hTr
    cases hTr with
    | nil _ => exact absurd rfl hNe
    | cons hs rest =>
      have hAg1 : (sovereignTotalizeStep s₀).agency = false := rfl
      have hAg : s'.agency = false := hTrap _ _ s' rest (hs ▸ hAg1)
      exact ⟨hAg, fun hSafe => Bool.noConfusion (hAg.symm.trans hSafe.2.2)⟩
  have hNotOpen : ¬ OpenFuture totalizingProcess wideningAgencyTargets s₀ := by
    intro hOpen
    rcases hOpen (sovereignTotalizeStep s₀) (Reach.of_step hStep1)
        (fun s => s.site = .widenedPlateau ∧ s.agency = true) (Or.inl rfl) with
      ⟨u, ⟨as, hTr⟩, _, hAgTrue⟩
    have hAgFalse : u.agency = false := hTrap (sovereignTotalizeStep s₀) as u hTr rfl
    exact Bool.noConfusion (hAgFalse.symm.trans hAgTrue)
  have hSep : ∀ res₀ : Nat, 1 ≤ res₀ → TongVsHeSeparation res₀ := by
    intro res₀ hRes
    exact (luan_he_tong_three_way_separation res₀ hRes).2
  exact ⟨⟨sovereignTotalizeStep s₀, hStep1, rfl, hViable, hDead⟩, ⟨hAfter, hNotOpen⟩, hSep⟩

/-- **Boundary `独 ⊭` (`ferry_dynamics_not_entails_unrestricted`):**
`FerrySafe` is a dynamical viability predicate (`Becoming.Kernel.Modal.ParamIndep` of evaluative
orientation `sig`) and (`Becoming.ScopeDynamics`) never entails `Becoming.Unrestricted sig`. -/
theorem ferry_dynamics_not_entails_unrestricted
    (s : EmpathyAgentState) (hSafe : FerrySafe s) :
    _root_.Becoming.Kernel.Modal.ParamIndep
      (fun (st : EmpathyAgentState) (_ : EmpathySite → Nat → Nat → Prop) => FerrySafe st) ∧
    ¬ (∀ (st : EmpathyAgentState) (sig : EmpathySite → Nat → Nat → Prop),
        FerrySafe st → Becoming.Unrestricted sig) := by
  have hInd : _root_.Becoming.Kernel.Modal.ParamIndep
      (fun (st : EmpathyAgentState) (_ : EmpathySite → Nat → Nat → Prop) => FerrySafe st) :=
    _root_.Becoming.Kernel.Modal.paramIndep_of_dynamics FerrySafe
  have hNoEntail : ¬ (∀ (st : EmpathyAgentState) (sig : EmpathySite → Nat → Nat → Prop),
      FerrySafe st → Becoming.Unrestricted sig) :=
    @Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted
      EmpathySite Nat EmpathyAgentState FerrySafe EmpathySite.parochialPeak 0 s hSafe
  exact ⟨hInd, hNoEntail⟩

end IntersubjectiveScopeWidening
