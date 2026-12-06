import Becoming.Kernel.Modal
import Becoming.GuardHorizon
import Becoming.Viability
import EndogenousDiscovery.MeasurementAndHandoff

/-!
# Dynamic Coupled Stage-State Handoff & History Policies (`EndogenousDiscovery.DynamicStageHandoff`)

`FPC5` Stage 2 / B2 (`CS2` Wave D1), 6 December 2026. Strictly `0`-axiom (`[]`), `Init`-only L1
module (zero Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
zero `private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS` in declarations).

Implements `FRONTIER-PLAN.md` §3.3 on a coupled mode–plant dynamical system:

1. **`StageState`, `StageDynamics`, `HistPolicy`, `rolloutHist`, `DerivedHandoffRecord`:**
   - Coupled state `z_t = (m_t, x_t)` (`StageState Mode Plant`) evolved by transition law
     `StageDynamics Mode Plant Obs Act`.
   - True multi-step history-dependent adaptive policy `HistPolicy Obs Act := List (Obs × Act) × Obs → Act`
     accumulating visible `(obs, act)` transcripts (`rolloutHist`, `rolloutProcess`).
   - `DerivedHandoffRecord` with `deriveHandoffRecord` derives the handoff state directly from
     the transition relation `T` (no uncoupled freestanding handoff tuple).
2. **Constructive Positive Closure (`dynamic_handoff_progress_viable_deadline`):**
   - On `dynT` (`floor = 2`, `probeDraw = 1`, `switchDraw = 1`, `stepDraw = 1`, required total `5`):
     starting from `initDynState mech res false` with `5 ≤ res`, explicit multi-step policy
     `adaptiveHistPol` (step 0 probe `none`, step 1 `T`-derived stage handoff `some (false, false)`,
     step 2 matched commit `some (true, b)`) simultaneously achieves:
     * anti-deadlock progress (`EnabledStep`) at every reachable configuration,
     * `Becoming.Viability.Kernel` safety above reserve `floor = 2` (`2 ≤ reserve` for every
       future rollout state, via `Becoming.Viability.Certificate.kernel`), and
     * 3-step deadline completion (`goalDone = true`) uniformly across both hidden mechanisms.
3. **Three Sharp Failure Walls on the Exact Same Dynamics `dynT`:**
   - `dynamic_handoff_erasure_wall`: erasing the `T`-derived handoff tag before the successor acts
     destroys viability or deadline completion for EVERY multi-step `HistPolicy` across `Nat` steps.
   - `dynamic_handoff_silent_decoder_flip_wall`: silently flipping the physical coupling on the exact
     same observation stream causes `adaptiveHistPol` to crash below `floor` (`reserve = 0`).
   - `dynamic_handoff_headroom_wall`: when `initReserve ≤ 4`, EVERY multi-step `HistPolicy` fails
     either reserve viability or deadline completion across `{false, true}`.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace EndogenousDiscovery.DynamicStageHandoff

open Becoming
open Becoming.Generative
open Becoming.Viability

universe u v w

/-! ## 1. Coupled Stage-State Dynamics & Multi-Step History Policies -/

/-- Coupled dynamical state `z_t = (m_t, x_t)` pairing control mode `Mode` with plant `Plant`. -/
structure StageState (Mode Plant : Type) where
  mode : Mode
  plant : Plant

/-- Transition law and visible observation map on `StageState Mode Plant`. -/
structure StageDynamics (Mode Plant Obs Act : Type) where
  step : StageState Mode Plant → Act → StageState Mode Plant
  obs : StageState Mode Plant → Obs

/-- Handoff transition witness derived strictly from transition law `T`. -/
structure DerivedHandoffRecord (Mode Plant : Type) where
  preState : StageState Mode Plant
  postState : StageState Mode Plant

/-- Derive a handoff transition record directly from `T.step pre a`. -/
def deriveHandoffRecord {Mode Plant Obs Act : Type}
    (T : StageDynamics Mode Plant Obs Act) (pre : StageState Mode Plant) (a : Act) :
    DerivedHandoffRecord Mode Plant :=
  ⟨pre, T.step pre a⟩

/-- Multi-step history-dependent policy mapping past `(obs, act)` log and current `obs` to `Act`. -/
def HistPolicy (Obs Act : Type) : Type :=
  List (Obs × Act) × Obs → Act

/-- Single closed-loop tick updating `(z_t, hist_t)` from `T` and `π`. -/
def stepWithHist {Mode Plant Obs Act : Type}
    (T : StageDynamics Mode Plant Obs Act) (π : HistPolicy Obs Act)
    (st : StageState Mode Plant × List (Obs × Act)) :
    StageState Mode Plant × List (Obs × Act) :=
  let o := T.obs st.1
  let a := π (st.2, o)
  (T.step st.1 a, st.2 ++ [(o, a)])

/-- Deterministic `n`-step closed-loop rollout of `π` on `T`. -/
def rolloutHist {Mode Plant Obs Act : Type}
    (T : StageDynamics Mode Plant Obs Act) (π : HistPolicy Obs Act) :
    Nat → StageState Mode Plant → List (Obs × Act) → StageState Mode Plant × List (Obs × Act)
  | 0, z, h => (z, h)
  | n + 1, z, h =>
    let nxt := stepWithHist T π (z, h)
    rolloutHist T π n nxt.1 nxt.2

/-- Core `Becoming.Generative.Process` representing the closed-loop rollout steps of `π` on `T`. -/
def rolloutProcess {Mode Plant Obs Act : Type}
    (T : StageDynamics Mode Plant Obs Act) (π : HistPolicy Obs Act) :
    Process (StageState Mode Plant × List (Obs × Act)) Unit where
  step st _ st' := st' = stepWithHist T π st

/-- Anti-deadlock progress over a closed-loop invariant `K`. -/
def EnabledStep {S A : Type} (P : Process S A) (K : S → Prop) : Prop :=
  ∀ s, K s → ∃ a s', P.step s a s'

def subOneLe : (a b : Nat) → a ≤ b → a - 1 ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, b, h => Nat.le_trans (Nat.pred_le _) h

def eqBool : Bool → Bool → Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def xorFlipCancel (u f : Bool) : eqBool u (Bool.xor (Bool.xor (!u) f) f) = false :=
  match u, f with
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

/-! ## 2. Concrete Coupled Two-Stage Plant `dynT` -/

/-- Control-stage mode `m_t`: whether handoff occurred and any carried calibration tag. -/
structure DynMode where
  handoffDone : Bool
  tag : Option Bool

/-- Physical plant `x_t`: hidden mechanism, live reserve, terminal completion, probe echo,
and potential unannounced decoder flip. -/
structure DynPlant where
  mech : Bool
  reserve : Nat
  goalDone : Bool
  probeBit : Option Bool
  flipped : Bool

abbrev DynState : Type := StageState DynMode DynPlant

/-- Visible sensor reading: `(handoffDone, transmittedTagOrEcho)`. -/
abbrev DynObs : Type := Bool × Option Bool

/-- Actions (`Option (Bool × Bool)`): `none` = probe, `some (false, _)` = handoff switchover,
`some (true, u)` = successor terminal commit guessing `u`. -/
abbrev DynAct : Type := Option (Bool × Bool)

abbrev actProbe : DynAct := none
abbrev actHandoff : DynAct := some (false, false)

def actCommit (u : Bool) : DynAct := some (true, u)

def dynStep (z : DynState) (a : DynAct) : DynState :=
  if z.plant.goalDone then
    z
  else
    match a with
    | none =>
      { mode := z.mode
        plant :=
          { mech := z.plant.mech
            reserve := z.plant.reserve - 1
            goalDone := false
            probeBit := some z.plant.mech
            flipped := z.plant.flipped } }
    | some (false, _) =>
      { mode := { handoffDone := true, tag := z.plant.probeBit }
        plant :=
          { mech := z.plant.mech
            reserve := z.plant.reserve - 1
            goalDone := false
            probeBit := none
            flipped := z.plant.flipped } }
    | some (true, u) =>
      if z.mode.handoffDone then
        if eqBool u (Bool.xor z.plant.mech z.plant.flipped) then
          { mode := z.mode
            plant :=
              { mech := z.plant.mech
                reserve := z.plant.reserve - 1
                goalDone := true
                probeBit := z.plant.probeBit
                flipped := z.plant.flipped } }
        else
          { mode := z.mode
            plant :=
              { mech := z.plant.mech
                reserve := 0
                goalDone := false
                probeBit := z.plant.probeBit
                flipped := z.plant.flipped } }
      else
        { mode := z.mode
          plant :=
            { mech := z.plant.mech
              reserve := z.plant.reserve - 1
              goalDone := false
              probeBit := z.plant.probeBit
              flipped := z.plant.flipped } }

def dynObs (z : DynState) : DynObs :=
  ( z.mode.handoffDone,
    match z.mode.tag with
    | some b => some b
    | none => z.plant.probeBit )

/-- Concrete coupled transition system `dynT`. -/
def dynT : StageDynamics DynMode DynPlant DynObs DynAct where
  step := dynStep
  obs := dynObs

def initDynState (mech : Bool) (res : Nat) (flipped : Bool) : DynState :=
  { mode := { handoffDone := false, tag := none }
    plant := { mech := mech, reserve := res, goalDone := false, probeBit := none, flipped := flipped } }

def dynFloor : Nat := 2

def dynViable (st : DynState × List (DynObs × DynAct)) : Prop :=
  dynFloor ≤ st.1.plant.reserve

/-- Multi-step adaptive history policy:
- pre-handoff with empty tag/echo: probes when `hist` is empty, otherwise triggers handoff;
- pre-handoff with visible echo: executes handoff switchover;
- post-handoff with `some b`: commits `b`. -/
def adaptiveHistPol : HistPolicy DynObs DynAct
  | (hist, (false, none)) =>
    match hist with
    | [] => actProbe
    | _ :: _ => actHandoff
  | (_, (false, some _)) => actHandoff
  | (_, (true, some b)) => actCommit b
  | (_, (true, none)) => actProbe

/-- Post-handoff state produced by the probe step followed by `deriveHandoffRecord dynT`. -/
def nominalPreHandoff (mech : Bool) (res : Nat) : DynState :=
  dynT.step (initDynState mech res false) actProbe

def nominalHandoffRecord (mech : Bool) (res : Nat) : DerivedHandoffRecord DynMode DynPlant :=
  deriveHandoffRecord dynT (nominalPreHandoff mech res) actHandoff

/-- Erase the transmitted `T`-derived calibration tag before the successor reads it. -/
def eraseHandoffTag (z : DynState) : DynState :=
  { mode := { handoffDone := z.mode.handoffDone, tag := none }
    plant := z.plant }

/-! ## 3. Constructive Closure: Progress + `Viability.Kernel` + 3-Step Deadline -/

/-- Exact phase invariant covering the 3-step rollout plus terminal fixed point. -/
def adaptiveInv (mech : Bool) (res₀ : Nat) (st : DynState × List (DynObs × DynAct)) : Prop :=
  st = (initDynState mech res₀ false, ([] : List (DynObs × DynAct))) ∨
  st = stepWithHist dynT adaptiveHistPol (initDynState mech res₀ false, []) ∨
  st = stepWithHist dynT adaptiveHistPol
    (stepWithHist dynT adaptiveHistPol (initDynState mech res₀ false, [])) ∨
  (st.1.plant.goalDone = true ∧ 2 ≤ st.1.plant.reserve)

theorem adaptiveInv_certificate (mech : Bool) (res₀ : Nat) (h5 : 5 ≤ res₀) :
    Certificate (rolloutProcess dynT adaptiveHistPol) dynViable (adaptiveInv mech res₀) := by
  have hRes4 : 4 ≤ res₀ - 1 := Naturals.le_sub_of_add_le h5
  have hRes3 : 3 ≤ (res₀ - 1) - 1 := Naturals.le_sub_of_add_le hRes4
  have hRes2 : 2 ≤ ((res₀ - 1) - 1) - 1 := Naturals.le_sub_of_add_le hRes3
  refine ⟨?_, ?_⟩
  · intro st hInv
    rcases hInv with h0 | h1 | h2 | ⟨_, hMin⟩
    · rw [h0]
      exact Nat.le_trans (Nat.le_add_right 2 3) h5
    · rw [h1]
      exact Nat.le_trans (Nat.le_add_right 2 2) hRes4
    · rw [h2]
      exact Nat.le_trans (Nat.le_add_right 2 1) hRes3
    · exact hMin
  · intro st _ st' hStep hInv
    have hEq : st' = stepWithHist dynT adaptiveHistPol st := hStep
    rcases hInv with h0 | h1 | h2 | ⟨hDone, hMin⟩
    · right; left
      rw [hEq, h0]
    · right; right; left
      rw [hEq, h1]
    · right; right; right
      rw [hEq, h2]
      cases mech with
      | false =>
        dsimp only [stepWithHist, dynT, dynObs, adaptiveHistPol, initDynState,
          dynStep, actProbe, actHandoff, actCommit, eqBool, Bool.xor]
        exact ⟨rfl, hRes2⟩
      | true =>
        dsimp only [stepWithHist, dynT, dynObs, adaptiveHistPol, initDynState,
          dynStep, actProbe, actHandoff, actCommit, eqBool, Bool.xor]
        exact ⟨rfl, hRes2⟩
    · right; right; right
      rcases st with ⟨z, h⟩
      rw [hEq]
      dsimp only [stepWithHist, dynT, dynStep]
      rw [hDone]
      exact ⟨hDone, hMin⟩

/-- **Constructive Dynamic Handoff Theorem (`dynamic_handoff_progress_viable_deadline`):**
For every `mech : Bool` and initial reserve `5 ≤ res`, `adaptiveHistPol` driven by `dynT` and its
`T`-derived `nominalHandoffRecord` simultaneously satisfies:
1. **Anti-deadlock progress (`EnabledStep`)** along `adaptiveInv mech res`,
2. **`Becoming.Viability.Kernel`** inside `dynViable` (`2 ≤ reserve` along ALL reachable courses), and
3. **3-step deadline completion**: `rolloutHist dynT adaptiveHistPol 3 (initDynState mech res false) []`
   attains `goalDone = true` with `2 ≤ reserve` AND uses `nominalHandoffRecord mech res` at tick 2. -/
theorem dynamic_handoff_progress_viable_deadline (mech : Bool) (res : Nat) (h5 : 5 ≤ res) :
    EnabledStep (rolloutProcess dynT adaptiveHistPol) (adaptiveInv mech res) ∧
    Viability.Kernel (rolloutProcess dynT adaptiveHistPol) dynViable
      (initDynState mech res false, ([] : List (DynObs × DynAct))) ∧
    ((stepWithHist dynT adaptiveHistPol
        (stepWithHist dynT adaptiveHistPol (initDynState mech res false, []))).1 =
        (nominalHandoffRecord mech res).postState ∧
      (rolloutHist dynT adaptiveHistPol 3 (initDynState mech res false) []).1.plant.goalDone = true ∧
      dynFloor ≤ (rolloutHist dynT adaptiveHistPol 3 (initDynState mech res false) []).1.plant.reserve) := by
  have hEn : EnabledStep (rolloutProcess dynT adaptiveHistPol) (adaptiveInv mech res) :=
    fun st _ => ⟨(), stepWithHist dynT adaptiveHistPol st, rfl⟩
  have hKer : Viability.Kernel (rolloutProcess dynT adaptiveHistPol) dynViable
      (initDynState mech res false, ([] : List (DynObs × DynAct))) :=
    (adaptiveInv_certificate mech res h5).kernel (Or.inl rfl)
  have hRec :
      (stepWithHist dynT adaptiveHistPol
        (stepWithHist dynT adaptiveHistPol (initDynState mech res false, []))).1 =
        (nominalHandoffRecord mech res).postState := rfl
  have hRes3 : 2 ≤ (res - 1 - 1) - 1 := by
    have h4 : 4 ≤ res - 1 := Naturals.le_sub_of_add_le h5
    have h3 : 3 ≤ res - 1 - 1 := Naturals.le_sub_of_add_le h4
    exact Naturals.le_sub_of_add_le h3
  have hGoal :
      (rolloutHist dynT adaptiveHistPol 3 (initDynState mech res false) []).1.plant.goalDone = true ∧
      dynFloor ≤ (rolloutHist dynT adaptiveHistPol 3 (initDynState mech res false) []).1.plant.reserve := by
    cases mech with
    | false =>
      dsimp only [rolloutHist, stepWithHist, dynT, dynObs, adaptiveHistPol, initDynState,
        dynStep, actProbe, actHandoff, actCommit, eqBool, Bool.xor, dynFloor]
      exact ⟨rfl, hRes3⟩
    | true =>
      dsimp only [rolloutHist, stepWithHist, dynT, dynObs, adaptiveHistPol, initDynState,
        dynStep, actProbe, actHandoff, actCommit, eqBool, Bool.xor, dynFloor]
      exact ⟨rfl, hRes3⟩
  exact ⟨hEn, hKer, ⟨hRec, hGoal⟩⟩

/-! ## 4. Three Sharp Counterexample Walls on the Exact Same `dynT` -/

/-- Safety/goal breach predicate inductively closed under EVERY `dynStep` transition. -/
def BreachOrUnfinished (z : DynState) : Prop :=
  z.plant.reserve < 2 ∨ (z.plant.reserve ≤ 2 ∧ z.plant.goalDone = false)

theorem dynStep_preserves_breach (z : DynState) (a : DynAct)
    (hB : BreachOrUnfinished z) : BreachOrUnfinished (dynStep z a) := by
  unfold dynStep
  cases hG : z.plant.goalDone with
  | true => exact hB
  | false =>
    rcases hB with hLt | ⟨hLe2, _⟩
    · have hLt1 : z.plant.reserve - 1 < 2 :=
        Nat.lt_of_le_of_lt (Nat.pred_le z.plant.reserve) hLt
      cases a with
      | none => exact Or.inl hLt1
      | some p =>
        cases p.1 with
        | false => exact Or.inl hLt1
        | true =>
          cases z.mode.handoffDone with
          | false => exact Or.inl hLt1
          | true =>
            cases eqBool p.2 (Bool.xor z.plant.mech z.plant.flipped) with
            | false => exact Or.inl (Nat.zero_lt_succ 1)
            | true => exact Or.inl hLt1
    · have hLe1 : z.plant.reserve - 1 ≤ 2 := subOneLe z.plant.reserve 2 hLe2
      have hPredLt2 : z.plant.reserve - 1 < 2 := by
        cases hR : z.plant.reserve with
        | zero => exact Nat.zero_lt_succ 1
        | succ r' =>
          rw [hR] at hLe2
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r') hLe2
      cases a with
      | none => exact Or.inr ⟨hLe1, rfl⟩
      | some p =>
        cases p.1 with
        | false => exact Or.inr ⟨hLe1, rfl⟩
        | true =>
          cases z.mode.handoffDone with
          | false => exact Or.inr ⟨hLe1, rfl⟩
          | true =>
            cases eqBool p.2 (Bool.xor z.plant.mech z.plant.flipped) with
            | false => exact Or.inl (Nat.zero_lt_succ 1)
            | true => exact Or.inl hPredLt2

theorem rollout_preserves_breach (π : HistPolicy DynObs DynAct) :
    ∀ k : Nat, ∀ z h, BreachOrUnfinished z →
      BreachOrUnfinished (rolloutHist dynT π k z h).1
  | 0, _, _, hB => hB
  | k + 1, z, h, hB =>
    rollout_preserves_breach π k _ _ (dynStep_preserves_breach z _ hB)

theorem breach_implies_fail (z : DynState) (hB : BreachOrUnfinished z) :
    z.plant.reserve < dynFloor ∨ z.plant.goalDone = false :=
  match hB with
  | Or.inl hLt => Or.inl hLt
  | Or.inr ⟨_, hNo⟩ => Or.inr hNo

/-- Low-reserve pre-handoff invariant: every action from `(handoffDone = false, reserve ≤ 3, goalDone = false)`
enters `BreachOrUnfinished` in one step. -/
theorem preHandoff_three_breaches (z : DynState) (a : DynAct)
    (hNoHand : z.mode.handoffDone = false) (hLe3 : z.plant.reserve ≤ 3) (hNoGoal : z.plant.goalDone = false) :
    BreachOrUnfinished (dynStep z a) := by
  have hSub2 : z.plant.reserve - 1 ≤ 2 := Naturals.le_sub_of_add_le hLe3
  unfold dynStep
  rw [hNoGoal]
  dsimp only
  cases a with
  | none => exact Or.inr ⟨hSub2, rfl⟩
  | some p =>
    cases p.1 with
    | false => exact Or.inr ⟨hSub2, rfl⟩
    | true =>
      rw [hNoHand]
      exact Or.inr ⟨hSub2, rfl⟩

/-- **Wall 2 — Erasure Wall (`dynamic_handoff_erasure_wall`):**
With `res = 5`, `nominalHandoffRecord mech 5` starts the successor at `reserve = 3` and
succeeds in 1 more step under `adaptiveHistPol`. Erasing only the `T`-derived tag (`eraseHandoffTag`)
forces EVERY `π : HistPolicy DynObs DynAct` and EVERY horizon `k` to fail viability or goal on
at least one mechanism `mech : Bool`. -/
theorem dynamic_handoff_erasure_wall (π : HistPolicy DynObs DynAct) (k : Nat) :
    ∃ mech : Bool,
      let zErased := eraseHandoffTag (nominalHandoffRecord mech 5).postState
      (rolloutHist dynT π k zErased []).1.plant.reserve < dynFloor ∨
      (rolloutHist dynT π k zErased []).1.plant.goalDone = false := by
  have hObsEq :
      dynObs (eraseHandoffTag (nominalHandoffRecord false 5).postState) =
      dynObs (eraseHandoffTag (nominalHandoffRecord true 5).postState) := rfl
  let a0 := π ([], dynObs (eraseHandoffTag (nominalHandoffRecord false 5).postState))
  cases k with
  | zero =>
    exact ⟨false, Or.inr rfl⟩
  | succ k' =>
    cases ha : a0 with
    | none =>
      refine ⟨false, breach_implies_fail _ (rollout_preserves_breach π k' _ _ ?_)⟩
      dsimp only [stepWithHist, dynT]
      change BreachOrUnfinished
        (dynStep (eraseHandoffTag (nominalHandoffRecord false 5).postState) a0)
      rw [ha]
      exact Or.inr ⟨Nat.le_refl 2, rfl⟩
    | some p =>
      cases p.1 with
      | false =>
        refine ⟨false, breach_implies_fail _ (rollout_preserves_breach π k' _ _ ?_)⟩
        dsimp only [stepWithHist, dynT]
        change BreachOrUnfinished
          (dynStep (eraseHandoffTag (nominalHandoffRecord false 5).postState) a0)
        rw [ha]
        exact Or.inr ⟨Nat.le_refl 2, rfl⟩
      | true =>
        refine ⟨!p.2, breach_implies_fail _ (rollout_preserves_breach π k' _ _ ?_)⟩
        have hStepEq :
            (stepWithHist dynT π (eraseHandoffTag (nominalHandoffRecord (!p.2) 5).postState, [])).1 =
              dynStep (eraseHandoffTag (nominalHandoffRecord (!p.2) 5).postState) (some (true, p.2)) := by
          dsimp only [stepWithHist, dynT]
          have hO : dynObs (eraseHandoffTag (nominalHandoffRecord (!p.2) 5).postState) =
              dynObs (eraseHandoffTag (nominalHandoffRecord false 5).postState) := by
            cases p.2 <;> rfl
          rw [hO]
          change dynStep _ a0 = _
          rw [ha]
        rw [hStepEq]
        cases hp2 : p.2 with
        | false =>
          dsimp only [dynStep, eraseHandoffTag, nominalHandoffRecord, deriveHandoffRecord,
            nominalPreHandoff, initDynState, eqBool, Bool.xor]
          exact Or.inl (Nat.succ_le_succ (Nat.zero_le _))
        | true =>
          dsimp only [dynStep, eraseHandoffTag, nominalHandoffRecord, deriveHandoffRecord,
            nominalPreHandoff, initDynState, eqBool, Bool.xor]
          exact Or.inl (Nat.succ_le_succ (Nat.zero_le _))

/-- **Wall 3 — Silent Decoder Flip Wall (`dynamic_handoff_silent_decoder_flip_wall`):**
When the physical plant suffers a silent `flipped = true` while presenting the identical observation
stream, `adaptiveHistPol` (which succeeded on `flipped = false`) crashes below `dynFloor` (`reserve = 0`)
and fails `goalDone` across EVERY `mech : Bool`. -/
theorem dynamic_handoff_silent_decoder_flip_wall (mech : Bool) (res : Nat) :
    (rolloutHist dynT adaptiveHistPol 3 (initDynState mech res true) []).1.plant.reserve = 0 ∧
    (rolloutHist dynT adaptiveHistPol 3 (initDynState mech res true) []).1.plant.goalDone = false := by
  cases mech with
  | false =>
    dsimp only [rolloutHist, stepWithHist, dynT, dynObs, adaptiveHistPol, initDynState,
      dynStep, actProbe, actHandoff, actCommit, eqBool, Bool.xor]
    exact ⟨rfl, rfl⟩
  | true =>
    dsimp only [rolloutHist, stepWithHist, dynT, dynObs, adaptiveHistPol, initDynState,
      dynStep, actProbe, actHandoff, actCommit, eqBool, Bool.xor]
    exact ⟨rfl, rfl⟩

/-- Helper reducing a post-erased state with `reserve ≤ 3` to the exact same 3-case split across `mech`. -/
theorem low_res_handoff_erased_wall (res : Nat) (h3 : res ≤ 3)
    (π : HistPolicy DynObs DynAct) (h : List (DynObs × DynAct)) (k : Nat) :
    ∃ mech : Bool,
      let z : DynState :=
        { mode := { handoffDone := true, tag := none }
          plant := { mech := mech, reserve := res, goalDone := false, probeBit := none, flipped := false } }
      (rolloutHist dynT π k z h).1.plant.reserve < dynFloor ∨
      (rolloutHist dynT π k z h).1.plant.goalDone = false := by
  let a0 := π (h, (true, none))
  cases k with
  | zero => exact ⟨false, Or.inr rfl⟩
  | succ k' =>
    have hSub2 : res - 1 ≤ 2 := Naturals.le_sub_of_add_le h3
    cases ha : a0 with
    | none =>
      refine ⟨false, breach_implies_fail _ (rollout_preserves_breach π k' _ _ ?_)⟩
      dsimp only [stepWithHist, dynT]
      change BreachOrUnfinished
        (dynStep
          { mode := { handoffDone := true, tag := none }
            plant := { mech := false, reserve := res, goalDone := false, probeBit := none, flipped := false } }
          a0)
      rw [ha]
      exact Or.inr ⟨hSub2, rfl⟩
    | some p =>
      cases p.1 with
      | false =>
        refine ⟨false, breach_implies_fail _ (rollout_preserves_breach π k' _ _ ?_)⟩
        dsimp only [stepWithHist, dynT]
        change BreachOrUnfinished
          (dynStep
            { mode := { handoffDone := true, tag := none }
              plant := { mech := false, reserve := res, goalDone := false, probeBit := none, flipped := false } }
            a0)
        rw [ha]
        exact Or.inr ⟨hSub2, rfl⟩
      | true =>
        refine ⟨!p.2, breach_implies_fail _ (rollout_preserves_breach π k' _ _ ?_)⟩
        dsimp only [stepWithHist, dynT]
        change BreachOrUnfinished
          (dynStep
            { mode := { handoffDone := true, tag := none }
              plant := { mech := !p.2, reserve := res, goalDone := false, probeBit := none, flipped := false } }
            a0)
        rw [ha]
        cases hp2 : p.2 with
        | false =>
          dsimp only [dynStep, eqBool, Bool.xor]
          exact Or.inl (Nat.zero_lt_succ 1)
        | true =>
          dsimp only [dynStep, eqBool, Bool.xor]
          exact Or.inl (Nat.zero_lt_succ 1)

/-- **Wall 4 — Reserve Headroom Wall (`dynamic_handoff_headroom_wall`):**
When `res ≤ 4` (strictly below `dynFloor + probeDraw + switchDraw + stepDraw = 5`), NO
multi-step `HistPolicy` can simultaneously maintain `dynFloor ≤ reserve` and reach `goalDone = true`
across both hidden mechanisms. -/
theorem dynamic_handoff_headroom_wall (res : Nat) (hLe4 : res ≤ 4)
    (π : HistPolicy DynObs DynAct) (k : Nat) :
    ∃ mech : Bool,
      (rolloutHist dynT π k (initDynState mech res false) []).1.plant.reserve < dynFloor ∨
      (rolloutHist dynT π k (initDynState mech res false) []).1.plant.goalDone = false := by
  cases k with
  | zero => exact ⟨false, Or.inr rfl⟩
  | succ k' =>
    have hSub3 : res - 1 ≤ 3 := Naturals.le_sub_of_add_le hLe4
    let a0 := π ([], dynObs (initDynState false res false))
    cases ha : a0 with
    | none =>
      cases k' with
      | zero => exact ⟨false, Or.inr rfl⟩
      | succ k'' =>
        refine ⟨false, breach_implies_fail _ (rollout_preserves_breach π k'' _ _ ?_)⟩
        have hBr :
            BreachOrUnfinished
              (dynStep (dynStep (initDynState false res false) actProbe)
                (π (([((false, none), actProbe)]),
                  dynObs (dynStep (initDynState false res false) actProbe)))) :=
          preHandoff_three_breaches (dynStep (initDynState false res false) actProbe) _
            rfl hSub3 rfl
        have hRoll1 :
            (stepWithHist dynT π (stepWithHist dynT π (initDynState false res false, []))).1 =
              dynStep (dynStep (initDynState false res false) actProbe)
                (π (([((false, none), actProbe)]),
                  dynObs (dynStep (initDynState false res false) actProbe))) := by
          dsimp only [stepWithHist, dynT]
          change dynStep _ (π (_ ++ [(dynObs (initDynState false res false), a0)], _)) = _
          rw [ha]
          rfl
        rw [hRoll1]
        exact hBr
    | some p =>
      cases p.1 with
      | false =>
        have hLow := low_res_handoff_erased_wall (res - 1) hSub3 π
          [((false, none), some (false, p.2))] k'
        rcases hLow with ⟨mech, hFail⟩
        refine ⟨mech, ?_⟩
        have hStep0 :
            stepWithHist dynT π (initDynState mech res false, []) =
              ( { mode := { handoffDone := true, tag := none }
                  plant := { mech := mech, reserve := res - 1, goalDone := false,
                    probeBit := none, flipped := false } },
                [((false, none), some (false, p.2))] ) := by
          dsimp only [stepWithHist, dynT]
          have hObs0 : dynObs (initDynState mech res false) =
              dynObs (initDynState false res false) := rfl
          rw [hObs0]
          change (dynStep (initDynState mech res false) a0,
            ([] : List (DynObs × DynAct)) ++ [(dynObs (initDynState false res false), a0)]) = _
          rw [ha]
          rfl
        change (rolloutHist dynT π k'
          (stepWithHist dynT π (initDynState mech res false, [])).1
          (stepWithHist dynT π (initDynState mech res false, [])).2).1.plant.reserve < dynFloor ∨
          (rolloutHist dynT π k'
            (stepWithHist dynT π (initDynState mech res false, [])).1
            (stepWithHist dynT π (initDynState mech res false, [])).2).1.plant.goalDone = false
        rw [hStep0]
        exact hFail
      | true =>
        cases k' with
        | zero => exact ⟨false, Or.inr rfl⟩
        | succ k'' =>
          refine ⟨false, breach_implies_fail _ (rollout_preserves_breach π k'' _ _ ?_)⟩
          have hRoll1 :
              (stepWithHist dynT π (stepWithHist dynT π (initDynState false res false, []))).1 =
                dynStep (dynStep (initDynState false res false) (some (true, p.2)))
                  (π ([((false, none), some (true, p.2))],
                    dynObs (dynStep (initDynState false res false) (some (true, p.2))))) := by
            dsimp only [stepWithHist, dynT]
            change dynStep _ (π (_ ++ [(dynObs (initDynState false res false), a0)], _)) = _
            rw [ha]
            rfl
          rw [hRoll1]
          exact preHandoff_three_breaches
            (dynStep (initDynState false res false) (some (true, p.2))) _ rfl hSub3 rfl

end EndogenousDiscovery.DynamicStageHandoff
