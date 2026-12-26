import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Structure.Vocabulary
import Dao.Core.Structure.CausalCompression
import Dao.Core.Communication.ProjectionAudit
import Dao.Core.Extensions.AttentionAndCompression

set_option autoImplicit false
set_option genInjectivity false

/-!
# Two-Speed Compression Dynamics: Cache, Unpack & Local Provenance Repair

**Main theorem.** `auditPeriodSandwichIff`: a proactive audit period `p ≥ 1` is both viable over deadline margin `M` and cheaper than pure slow evaluation over each `p`-step window iff `p ≤ M` and `cUnpack < p * (cSlow - cFast)`.

Formalizes the tradeoffs between four operating regimes for compressed symbols (`用字 ↔ 解字 ↔ 开维`):
- irreversibly bleached fast cache (`cFast`, `provenance = none`, no unpack path);
- pure slow compositional backbone (`cSlow > cFast`, evaluates grounded roots every step);
- reactive two-speed caching (unpacks at `cUnpack` only on fast-output mismatch);
- proactive audit two-speed caching (unpacks at `cUnpack` every `p` steps using retained provenance).

**Proved inside this module:**
1. `irreversibleBleachingFailsAfterShift` (+ `compiledTokenBleachedFailsAfterShift` & `bleachedShiftCountermodel`):
   once a shift splits a fiber of the bleached handle, no handle-only certificate or decoder succeeds and
   no internal provenance unpack exists.
2. `twoSpeedSweetSpotBeatsPureFastAndPureSlow` (+ `lowPenaltyPrefersPureFast`):
   exact subtraction-free `Nat` sweet-spot inequalities (bridged to `CausalCompression.EarnsCoalescence`)
   under which two-speed strictly beats both pure fast and pure slow.
3. `maskedDriftDefeatsReactiveUnpack` (+ `maskedDriftCountermodel`):
   under a masked-drain shift matching `FiniteLog.PrefixSplit` and `Deadlines.CutAt`, every sound
   purely reactive unpack monitor never triggers before the deadline, agrees with a bleached cache
   through `tDead`, and violates `Fixpoint.ViabilityKernel`.
4. `auditPeriodSandwichIff`, `auditWindowExistsIff` & `shortDeadlineForcesPureSlow`:
   exact safety (`ViabilityKernel` / `Gfp` iff `p ≤ M`) and per-window cost sandwich
   (`cUnpack < p * (cSlow - cFast)`); when `M * (cSlow - cFast) ≤ cUnpack`, no period `p ≤ M` is
   both safe and cheaper than pure slow.
5. `rootChangeKeepsIndependentHandles` (+ `opaqueFullTableRepairTouchesAll`, `groundedHandleHasRootSpelling`):
   given a root `r` such that every other root is unchanged, every handle whose dependency cone
   `RestsOn` excludes `r` keeps its meaning (from `Vocabulary.repairStaysLocal`). How `r` is found,
   and any unpacking, are not modelled. Separately, a filter that
   skips at least one listed handle touches fewer handles than a full repair.

**External assumptions & scope:**
Discrete step costs, worst-case masked-drain rates, and exact slow-backbone audits are modeled
abstractly; whether an empirical system realizes a given cost tuple, drain margin, or provenance
DAG remains an empirical question outside the Lean kernel (`验 ⊭`).
-/

namespace Dao.Core.Communication.TwoSpeedCompression

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.Vocabulary
open Dao.Core.Structure.SelfReferenceBoundary
open Dao.Core.Structure.CausalCompression
open Dao.Core.Communication.ProjectionAudit
open Dao.Core.Extensions.AttentionAndCompression

universe u v w z

/-! ## 1. `TwoSpeedSystem` & Policy Taxonomy -/

/-- Operating policies contrasting bleached fast caching, pure slow composition,
reactive mismatch-triggered unpacking, and proactive periodic auditing. -/
inductive TwoSpeedPolicy where
  | pureFastBleached
  | pureSlow
  | reactiveTwoSpeed
  | proactiveAuditTwoSpeed

/-- Cost and provenance bundle for a two-speed compression system (`用字 ↔ 解字 ↔ 开维`). -/
structure TwoSpeedSystem (S : Type u) (Handle : Type v) (Out : Type w) (W : Type z) where
  /-- Fast compressed readout mapping full states to cached handles. -/
  fastHandle : S → Handle
  /-- Handle-only decoder used by the fast cache. -/
  fastDecode : Handle → Out
  /-- Slow compositional evaluation reading grounded roots directly. -/
  slowEval : S → Out
  /-- Per-step cost of running the fast cache (`c_fast`). -/
  cFast : Nat
  /-- Per-step cost of running the pure slow compositional backbone (`c_slow`). -/
  cSlow : Nat
  /-- Cost of one unpack/audit invocation (`c_unpack`). -/
  cUnpack : Nat
  /-- Strict speed advantage of the fast cache (`c_fast < c_slow`). -/
  fastCheaper : cFast < cSlow
  /-- Retained provenance definitions (`none` = irreversibly bleached; `some defn` = unpackable). -/
  provenance : Option (W → Option (List W))

/-- Combined fast-path output: decode strictly from the cached handle. -/
def TwoSpeedSystem.fastEval {S : Type u} {Handle : Type v} {Out : Type w} {W : Type z}
    (sys : TwoSpeedSystem S Handle Out W) (s : S) : Out :=
  sys.fastDecode (sys.fastHandle s)

/-- A system is irreversibly bleached when no provenance definitions are retained. -/
def TwoSpeedSystem.IsBleached {S : Type u} {Handle : Type v} {Out : Type w} {W : Type z}
    (sys : TwoSpeedSystem S Handle Out W) : Prop :=
  sys.provenance = none

/-! ## 2. Theorem 1: Irreversible Bleaching Fails After Regime Shift -/

/-- **Irreversible Bleaching Fails After Shift (`0` axioms):**
once a regime shift produces a `ProjectionAudit.VerbalFiberSplit` on `sys.fastHandle` for `Viable`,
and the system is bleached (`sys.provenance = none`):
1. `Observation.FiberSplit sys.fastHandle Viable` holds;
2. no handle-only certificate `Handle → Prop` is both sound and complete for `Viable`;
3. no `fastHandle`-closed certificate `S → Prop` is both sound and complete for `Viable`;
4. no handle-only Boolean decoder separates the split pair;
5. no internal provenance definition exists to unpack back to roots. -/
theorem irreversibleBleachingFailsAfterShift
    {S : Type u} {Handle : Type v} {Out : Type w} {W : Type z}
    (sys : TwoSpeedSystem S Handle Out W)
    (hBleached : sys.IsBleached)
    (Viable : S → Prop)
    (hSplit : VerbalFiberSplit sys.fastHandle Viable) :
    FiberSplit sys.fastHandle Viable ∧
    (∀ cert : Handle → Prop,
      ¬ ((∀ s : S, cert (sys.fastHandle s) → Viable s) ∧
         (∀ s : S, Viable s → cert (sys.fastHandle s)))) ∧
    (∀ cert : S → Prop, Closed (fun x y => sys.fastHandle x = sys.fastHandle y) cert →
      ¬ ((∀ s : S, Viable s → cert s) ∧ (∀ s : S, cert s → Viable s))) ∧
    (∃ s₁ s₂ : S, sys.fastHandle s₁ = sys.fastHandle s₂ ∧ Viable s₁ ∧ ¬ Viable s₂ ∧
      ∀ dec : Handle → Bool, ¬ (dec (sys.fastHandle s₁) = true ∧ dec (sys.fastHandle s₂) = false)) ∧
    (¬ ∃ defn : W → Option (List W), sys.provenance = some defn) := by
  refine ⟨hSplit,
    fun cert => verbalFiberSplitRefutesCert sys.fastHandle Viable hSplit cert,
    fun cert hClosed => fiberSplitRefutesClosedCert hSplit cert hClosed,
    ?_,
    ?_⟩
  · match hSplit with
    | ⟨s₁, s₂, hEq, hYes, hNo⟩ =>
      refine ⟨s₁, s₂, hEq, hYes, hNo, fun dec hBoth => ?_⟩
      have hContra : (true : Bool) = false :=
        hBoth.1.symm.trans ((congrArg dec hEq).trans hBoth.2)
      exact Bool.noConfusion hContra
  · intro ⟨defn, hSome⟩
    have hNo : (none : Option (W → Option (List W))) = some defn :=
      hBleached.symm.trans hSome
    exact nomatch hNo

/-- Direct bridge from `AttentionAndCompression.CompiledToken` drift to bleached-handle failure:
when a constituent slice `d ∈ C.dims` drifts inside a compiled token, the token stays blind,
every token-closed certificate and frozen decoder fails, and the pair `(C.token, FDrift.slice d)`
separates the two states. -/
theorem compiledTokenBleachedFailsAfterShift
    {S : Type u} {I : Type v} {Obs : Type w} {Code : Type z}
    (C : CompiledToken S I Obs Code)
    (FDrift : SliceFamily S I Obs) (d : I) (hd : d ∈ C.dims)
    (Viable : S → Prop) {s₁ s₂ : S}
    (hPreAgree : focusFiber C.family C.dims s₁ s₂)
    (hDrift : FDrift.slice d s₁ ≠ FDrift.slice d s₂)
    (hV1 : Viable s₁) (hnV2 : ¬ Viable s₂) :
    VerbalFiberSplit C.token Viable ∧
    (∀ cert : Code → Prop,
      ¬ ((∀ s : S, cert (C.token s) → Viable s) ∧
         (∀ s : S, Viable s → cert (C.token s)))) ∧
    (∀ decode : Code → Bool, ¬ (decode (C.token s₁) = true ∧ decode (C.token s₂) = false)) ∧
    ((C.token s₁, FDrift.slice d s₁) ≠ (C.token s₂, FDrift.slice d s₂)) := by
  have hInatt := cachedCompressionInducesAutomatedInattention
    C FDrift d hd Viable hPreAgree hDrift hV1 hnV2
  have hSplit : VerbalFiberSplit C.token Viable := ⟨s₁, s₂, hInatt.1, hV1, hnV2⟩
  exact ⟨hSplit,
    fun cert => verbalFiberSplitRefutesCert C.token Viable hSplit cert,
    hInatt.2.2.1,
    hInatt.2.2.2⟩

/-- Sharp countermodel for irreversible bleaching on `Bool × Bool`:
before shift, `ViablePre (a, b) := a = true` factors through `Prod.fst`;
after shift, `ViablePost (a, b) := a = true ∧ b = true` splits the handle fiber `(true, true)`
vs `(true, false)` so the bleached fast cache cannot recover. -/
theorem bleachedShiftCountermodel :
    let sys : TwoSpeedSystem (Bool × Bool) Bool Bool Unit :=
      { fastHandle := Prod.fst
        fastDecode := id
        slowEval := fun p => p.1 && p.2
        cFast := 1
        cSlow := 4
        cUnpack := 3
        fastCheaper := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))
        provenance := none }
    let ViablePre : Bool × Bool → Prop := fun p => p.1 = true
    let ViablePost : Bool × Bool → Prop := fun p => p.1 = true ∧ p.2 = true
    VerbalInvariant sys.fastHandle ViablePre ∧
    VerbalFiberSplit sys.fastHandle ViablePost ∧
    (∀ cert : Bool → Prop,
      ¬ ((∀ s, cert (sys.fastHandle s) → ViablePost s) ∧
         (∀ s, ViablePost s → cert (sys.fastHandle s)))) ∧
    (¬ ∃ defn : Unit → Option (List Unit), sys.provenance = some defn) := by
  intro sys ViablePre ViablePost
  have hInv : VerbalInvariant sys.fastHandle ViablePre := by
    intro x y hEq
    constructor
    · intro hx; exact hEq.symm.trans hx
    · intro hy; exact hEq.trans hy
  have hSplit : VerbalFiberSplit sys.fastHandle ViablePost :=
    ⟨(true, true), (true, false), rfl, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.2⟩
  have hMain := irreversibleBleachingFailsAfterShift sys rfl ViablePost hSplit
  exact ⟨hInv, hSplit, hMain.2.1, hMain.2.2.2.2⟩

/-! ## 3. Theorem 2: Two-Speed Sweet-Spot Inequalities -/

/-- Single-epoch cost of a pure bleached fast cache incurring shift penalty `pFail`. -/
def pureFastEpochCost (cFast pFail L : Nat) : Nat :=
  L * cFast + pFail

/-- Single-epoch cost of a pure slow compositional backbone over dwell length `L`. -/
def pureSlowEpochCost (cSlow L : Nat) : Nat :=
  L * cSlow

/-- Single-epoch cost of a two-speed system running fast for `L` steps plus one unpack (`cUnpack`). -/
def twoSpeedEpochCost (cFast cUnpack L : Nat) : Nat :=
  L * cFast + cUnpack

/-- Helper: strict inequality commutes with multiplication on the left by `E ≥ 1`. -/
private theorem mulLtMulLeftIffOfPos {E a b : Nat} (hE : 0 < E) :
    E * a < E * b ↔ a < b := by
  constructor
  · exact ltOfMulLtMulLeft
  · intro hab
    cases E with
    | zero => exact absurd hE (Nat.lt_irrefl 0)
    | succ e =>
      show (e + 1) * a < (e + 1) * b
      rw [Nat.succ_mul, Nat.succ_mul]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left e (Nat.le_of_lt hab)) hab

/-- Helper: exact subtraction-free split `L * cFast + cUnpack < L * cSlow ↔ cUnpack < L * (cSlow - cFast)`. -/
theorem twoSpeedBeatsPureSlowIff {cFast cSlow cUnpack L : Nat} (hLe : cFast ≤ cSlow) :
    twoSpeedEpochCost cFast cUnpack L < pureSlowEpochCost cSlow L ↔
      cUnpack < L * (cSlow - cFast) := by
  have hSplit : L * cSlow = L * cFast + L * (cSlow - cFast) := by
    rw [← Nat.mul_add, addSubOfLe hLe]
  unfold twoSpeedEpochCost pureSlowEpochCost
  rw [hSplit]
  exact addLtAddLeftIff

/-- Exact bridge between `twoSpeedEpochCost < pureSlowEpochCost` and
`CausalCompression.EarnsCoalescence` with `cDef = 0`. -/
theorem twoSpeedBeatsSlowIffEarnsCoalescence (cFast cSlow cUnpack L : Nat) :
    twoSpeedEpochCost cFast cUnpack L < pureSlowEpochCost cSlow L ↔
      EarnsCoalescence L cSlow 0 cFast cUnpack := by
  unfold twoSpeedEpochCost pureSlowEpochCost EarnsCoalescence coalescedTotalCost inlineTotalCost
  rw [Nat.zero_add]

/-- Exact single-epoch comparison against pure fast: `twoSpeed < pureFast ↔ cUnpack < pFail`. -/
theorem twoSpeedBeatsPureFastIff (cFast cUnpack pFail L : Nat) :
    twoSpeedEpochCost cFast cUnpack L < pureFastEpochCost cFast pFail L ↔
      cUnpack < pFail :=
  addLtAddLeftIff

/-- **Two-Speed Sweet Spot Beats Pure Fast AND Pure Slow (`0` axioms):**
for any `TwoSpeedSystem` (with `cFast < cSlow`), dwell length `L`, shift penalty `pFail`, and
epoch count `E` with `1 ≤ E`:
1. single-epoch sweet spot holds iff `cUnpack < pFail` AND `cUnpack < L * (cSlow - cFast)`;
2. subtraction-free equivalent form: `cUnpack < pFail` AND `L * cFast + cUnpack < L * cSlow`;
3. multi-epoch (`E ≥ 1`) strict dominance over both baselines holds under the exact same condition;
4. positive per-step gain `0 < cSlow - cFast` and equivalence with `CausalCompression.EarnsCoalescence`. -/
theorem twoSpeedSweetSpotBeatsPureFastAndPureSlow
    {S : Type u} {Handle : Type v} {Out : Type w} {W : Type z}
    (sys : TwoSpeedSystem S Handle Out W)
    (L pFail E : Nat) (hE : 1 ≤ E) :
    ((twoSpeedEpochCost sys.cFast sys.cUnpack L < pureFastEpochCost sys.cFast pFail L ∧
      twoSpeedEpochCost sys.cFast sys.cUnpack L < pureSlowEpochCost sys.cSlow L) ↔
     (sys.cUnpack < pFail ∧ sys.cUnpack < L * (sys.cSlow - sys.cFast))) ∧
    ((E * twoSpeedEpochCost sys.cFast sys.cUnpack L < E * pureFastEpochCost sys.cFast pFail L ∧
      E * twoSpeedEpochCost sys.cFast sys.cUnpack L < E * pureSlowEpochCost sys.cSlow L) ↔
     (sys.cUnpack < pFail ∧ L * sys.cFast + sys.cUnpack < L * sys.cSlow)) ∧
    (0 < sys.cSlow - sys.cFast) ∧
    (twoSpeedEpochCost sys.cFast sys.cUnpack L < pureSlowEpochCost sys.cSlow L ↔
      EarnsCoalescence L sys.cSlow 0 sys.cFast sys.cUnpack) := by
  have hLe : sys.cFast ≤ sys.cSlow := Nat.le_of_lt sys.fastCheaper
  have hFast := twoSpeedBeatsPureFastIff sys.cFast sys.cUnpack pFail L
  have hSlow := twoSpeedBeatsPureSlowIff (cUnpack := sys.cUnpack) (L := L) hLe
  have hEPos : 0 < E := Nat.lt_of_lt_of_le Nat.zero_lt_one hE
  have hMulFast := mulLtMulLeftIffOfPos (a := twoSpeedEpochCost sys.cFast sys.cUnpack L)
    (b := pureFastEpochCost sys.cFast pFail L) hEPos
  have hMulSlow := mulLtMulLeftIffOfPos (a := twoSpeedEpochCost sys.cFast sys.cUnpack L)
    (b := pureSlowEpochCost sys.cSlow L) hEPos
  refine ⟨⟨fun ⟨hf, hs⟩ => ⟨hFast.mp hf, hSlow.mp hs⟩,
           fun ⟨hf, hs⟩ => ⟨hFast.mpr hf, hSlow.mpr hs⟩⟩,
          ⟨fun ⟨hf, hs⟩ => ⟨hFast.mp (hMulFast.mp hf), hMulSlow.mp hs⟩,
           fun ⟨hf, hs⟩ => ⟨hMulFast.mpr (hFast.mpr hf), hMulSlow.mpr hs⟩⟩,
          subPosOfLt sys.fastCheaper,
          twoSpeedBeatsSlowIffEarnsCoalescence sys.cFast sys.cSlow sys.cUnpack L⟩

/-- Sharpness countermodel: when shift penalty `pFail ≤ cUnpack`, pure fast is at least as cheap
as two-speed (no unpack pays for itself). -/
theorem lowPenaltyPrefersPureFast (cFast cUnpack pFail L : Nat) (hLow : pFail ≤ cUnpack) :
    pureFastEpochCost cFast pFail L ≤ twoSpeedEpochCost cFast cUnpack L :=
  Nat.add_le_add_left hLow (L * cFast)

/-- Sharpness countermodel: when dwell `L * (cSlow - cFast) ≤ cUnpack`, pure slow is at least
as cheap as two-speed (caching never amortizes before the next shift). -/
theorem shortDwellPrefersPureSlow {cFast cSlow cUnpack L : Nat}
    (hLe : cFast ≤ cSlow) (hShort : L * (cSlow - cFast) ≤ cUnpack) :
    pureSlowEpochCost cSlow L ≤ twoSpeedEpochCost cFast cUnpack L := by
  have hSplit : L * cSlow = L * cFast + L * (cSlow - cFast) := by
    rw [← Nat.mul_add, addSubOfLe hLe]
  unfold pureSlowEpochCost twoSpeedEpochCost
  rw [hSplit]
  exact Nat.add_le_add_left hShort (L * cFast)

/-! ## 4. Theorem 3: Masked Drift Defeats Purely Reactive Unpack -/

/-- The never-triggering bleached monitor (`always false`). -/
def bleachedMonitor {Obs : Type} : PremiseMonitor Obs :=
  ⟨fun _ => false⟩

/-- **Masked Drift Defeats Purely Reactive Unpack (`0` axioms):**
suppose a plant `P` from `s₀` follows an unswitched `rawDrainOrbit P s₀` that hits its
`Deadlines.CutAt` deadline at `tDead` (`res = 0`, `0 < floor`), while a healthy trajectory
`trHealthy` satisfies `Healthy trHealthy`, stays safe forever, and matches `obsFast` on every
step `t < tDead`. Then:
1. `FiniteLog.PrefixSplit` holds on fast-observation prefixes at every `t < tDead`;
2. ANY purely reactive unpack policy `m : PremiseMonitor ObsFast` that is sound on `Healthy`
   (`Deadlines.MonitorSound Healthy obsFast m`) NEVER triggers at any `t < tDead` (verdict `.u`);
3. `m`'s closed-loop orbit agrees identically with `bleachedMonitor` for all `t ≤ tDead`;
4. at `tDead`, `m` remains unswitched with `res = 0 < floor`;
5. `m` violates `Fixpoint.ViabilityKernel` for `floor ≤ P.res` identically to `bleachedMonitor`. -/
theorem maskedDriftDefeatsReactiveUnpack
    {S ObsFast : Type}
    (P : MonitorControlledPlant S) (s₀ : S)
    (tDead floor : Nat) (hFloorPos : 0 < floor)
    (hCut : CutAt (fun t => floor ≤ P.res (rawDrainOrbit P s₀ t)) tDead)
    (hRawDead : P.res (rawDrainOrbit P s₀ tDead) = 0)
    (Healthy : (Nat → S) → Prop) (obsFast : S → ObsFast)
    (trHealthy : Nat → S) (hHealthy : Healthy trHealthy)
    (hHealthySafe : ∀ t, floor ≤ P.res (trHealthy t))
    (hAgreeBefore : ∀ t, t < tDead → obsFast (trHealthy t) = obsFast (rawDrainOrbit P s₀ t)) :
    (∀ t, t < tDead →
      PrefixSplit (fun k tr => tracePrefix (upStreamOf obsFast tr) k)
        (fun _ => True) (fun tr => ∀ n, floor ≤ P.res (tr n)) t) ∧
    (∀ m : PremiseMonitor ObsFast, MonitorSound Healthy obsFast m →
      (∀ t, t < tDead →
        m.refutes (tracePrefix (upStreamOf obsFast (rawDrainOrbit P s₀)) t) = false ∧
        monitorVerdict m (tracePrefix (upStreamOf obsFast (rawDrainOrbit P s₀)) t) = .u) ∧
      (∀ t, t ≤ tDead →
        monitorControlledOrbit P obsFast m s₀ t =
        monitorControlledOrbit P obsFast bleachedMonitor s₀ t) ∧
      (monitorControlledOrbit P obsFast m s₀ tDead).2.1 = false ∧
      P.res (monitorControlledOrbit P obsFast m s₀ tDead).1 = 0 ∧
      ¬ ViabilityKernel (monitorLoopProcess P obsFast m)
          (fun st => floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obsFast m s₀ 0)) := by
  have hNotDrainSafe : ¬ (∀ n, floor ≤ P.res (rawDrainOrbit P s₀ n)) :=
    fun hAll => hCut.1 (hAll tDead)
  refine ⟨?_, ?_⟩
  · intro t ht
    refine ⟨trHealthy, rawDrainOrbit P s₀, trivial, trivial, ?_, hHealthySafe, hNotDrainSafe⟩
    exact tracePrefixEqOfAgree fun k hk => hAgreeBefore k (Nat.lt_of_le_of_lt hk ht)
  · intro m hSound
    have hSilent : ∀ t, t < tDead →
        m.refutes (tracePrefix (upStreamOf obsFast (rawDrainOrbit P s₀)) t) = false ∧
        monitorVerdict m (tracePrefix (upStreamOf obsFast (rawDrainOrbit P s₀)) t) = .u := by
      intro t ht
      have hNoGreen := noGreenLightFromAgreement Healthy obsFast t trHealthy
        (rawDrainOrbit P s₀) hHealthy
        (fun k hk => hAgreeBefore k (Nat.lt_of_le_of_lt hk ht))
        m hSound t (Nat.le_refl t)
      exact ⟨hNoGreen.1, hNoGreen.2.1⟩
    have hEqBleached : ∀ t, t ≤ tDead →
        monitorControlledOrbit P obsFast m s₀ t =
        monitorControlledOrbit P obsFast bleachedMonitor s₀ t := by
      intro t ht
      have hLeft := monitorControlledOrbitBeforeRefute P obsFast m s₀ t
        (fun k hk => (hSilent k (Nat.lt_of_lt_of_le hk ht)).1)
      have hRight := monitorControlledOrbitBeforeRefute P obsFast bleachedMonitor s₀ t
        (fun _ _ => rfl)
      exact hLeft.trans hRight.symm
    have hAtDead := monitorControlledOrbitBeforeRefute P obsFast m s₀ tDead
      (fun k hk => (hSilent k hk).1)
    have hNotViab : ¬ ViabilityKernel (monitorLoopProcess P obsFast m)
        (fun st => floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obsFast m s₀ 0) := by
      intro hViab
      have hReach := reachMonitorLoopProcess P obsFast m s₀ 0 tDead
      rw [Nat.zero_add] at hReach
      have hFl := hViab (tDead, monitorControlledOrbit P obsFast m s₀ tDead) hReach
      rw [hAtDead, hRawDead] at hFl
      exact Nat.not_lt_of_ge hFl hFloorPos
    refine ⟨hSilent, hEqBleached, ?_, ?_, hNotViab⟩
    · rw [hAtDead]
    · rw [hAtDead]; exact hRawDead

/-- Concrete masked-drain countermodel with deadline margin `M`:
- reserve starts at `M + 1` with `floor = 1`;
- fast cache reads `obsFast r := Nat.blt 0 r` (`true` iff reserve is positive);
- while healthy stays at `M + 1` (`obsFast = true` forever), masked drain drops by `1` per step;
- at every `t < M + 1`, `obsFast` is identically `true`, so no sound reactive monitor triggers
  before the reserve crashes to `0` at `tDead = M + 1`. -/
def maskedDrainPlant (M : Nat) : MonitorControlledPlant Nat where
  res := id
  drainStep _ r := r - 1
  switchStep _ := M + 1
  safeStep _ := M + 1

theorem rawDrainOrbitMasked (M : Nat) :
    ∀ t, rawDrainOrbit (maskedDrainPlant M) (M + 1) t = M + 1 - t
  | 0 => rfl
  | t + 1 => by
    show rawDrainOrbit (maskedDrainPlant M) (M + 1) t - 1 = M + 1 - (t + 1)
    rw [rawDrainOrbitMasked M t]
    exact subSub (M + 1) t 1

theorem maskedDriftCountermodel (M : Nat) :
    let P := maskedDrainPlant M
    let obsFast : Nat → Bool := fun r => Nat.blt 0 r
    let Healthy : (Nat → Nat) → Prop := fun tr => ∀ t, tr t = M + 1
    CutAt (fun t => 1 ≤ P.res (rawDrainOrbit P (M + 1) t)) (M + 1) ∧
    (∀ m : PremiseMonitor Bool, MonitorSound Healthy obsFast m →
      (∀ t, t < M + 1 →
        m.refutes (tracePrefix (upStreamOf obsFast (rawDrainOrbit P (M + 1))) t) = false) ∧
      (∀ t, t ≤ M + 1 →
        monitorControlledOrbit P obsFast m (M + 1) t =
        monitorControlledOrbit P obsFast bleachedMonitor (M + 1) t) ∧
      P.res (monitorControlledOrbit P obsFast m (M + 1) (M + 1)).1 = 0 ∧
      ¬ ViabilityKernel (monitorLoopProcess P obsFast m)
          (fun st => 1 ≤ P.res st.2.1) (0, monitorControlledOrbit P obsFast m (M + 1) 0)) := by
  intro P obsFast Healthy
  let trHealthy : Nat → Nat := fun _ => M + 1
  have hCut : CutAt (fun t => 1 ≤ P.res (rawDrainOrbit P (M + 1) t)) (M + 1) := by
    refine ⟨?_, ?_⟩
    · show ¬ (1 ≤ rawDrainOrbit P (M + 1) (M + 1))
      rw [rawDrainOrbitMasked M (M + 1), subEqZeroOfLe (Nat.le_refl (M + 1))]
      exact Nat.not_succ_le_zero 0
    · intro n hn
      show 1 ≤ rawDrainOrbit P (M + 1) n
      rw [rawDrainOrbitMasked M n]
      exact subPosOfLt hn
  have hRawDead : P.res (rawDrainOrbit P (M + 1) (M + 1)) = 0 := by
    show rawDrainOrbit P (M + 1) (M + 1) = 0
    rw [rawDrainOrbitMasked M (M + 1)]
    exact subEqZeroOfLe (Nat.le_refl (M + 1))
  have hAgree : ∀ t, t < M + 1 →
      obsFast (trHealthy t) = obsFast (rawDrainOrbit P (M + 1) t) := by
    intro t ht
    have hL : obsFast (M + 1) = true := natBltTrueIff.mpr (Nat.succ_pos M)
    have hPos : 0 < rawDrainOrbit P (M + 1) t := by
      rw [rawDrainOrbitMasked M t]
      exact subPosOfLt ht
    have hR : obsFast (rawDrainOrbit P (M + 1) t) = true := natBltTrueIff.mpr hPos
    exact hL.trans hR.symm
  have hMain := maskedDriftDefeatsReactiveUnpack P (M + 1) (M + 1) 1 Nat.zero_lt_one
    hCut hRawDead Healthy obsFast trHealthy (fun _ => rfl)
    (fun _ => Nat.succ_le_succ (Nat.zero_le M)) hAgree
  refine ⟨hCut, fun m hSound => ?_⟩
  have hm := hMain.2 m hSound
  exact ⟨fun t ht => (hm.1 t ht).1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

/-! ## 5. Theorem 4: Audit-Frequency Sandwich & Collapse of Caching Window -/

/-- State of a proactive audit loop under worst-case silent drain rate `1` per step:
`age` tracks steps elapsed since the last unpack; `reserve` tracks remaining headroom. -/
structure AuditState where
  age : Nat
  reserve : Nat

/-- Deterministic transition step for proactive audit period `p` starting at reserve `floor + M`:
if `age + 1 < p`, one un-audited step elapses (`age + 1`, `reserve - 1`);
if `p ≤ age + 1`, the proactive slow-backbone audit fires and restores `(0, floor + M)`. -/
def auditStep (floor M p : Nat) (s : AuditState) : AuditState :=
  if s.age + 1 < p then
    { age := s.age + 1, reserve := s.reserve - 1 }
  else
    { age := 0, reserve := floor + M }

/-- Autonomous process induced by `auditStep`. -/
def auditProcess (floor M p : Nat) : Process AuditState Unit :=
  detProcess (auditStep floor M p)

/-- Pre-audit step safety guard: reserve remains at least `floor` both now and after one
worst-case silent drain step (before the audit completes). -/
def preAuditSafe (floor : Nat) (s : AuditState) : Prop :=
  floor ≤ s.reserve ∧ floor ≤ s.reserve - 1

/-- Inductive viability certificate for `auditProcess` under `1 ≤ p ≤ M`. -/
def auditInv (floor M p : Nat) (s : AuditState) : Prop :=
  s.age < p ∧ floor + M ≤ s.reserve + s.age

private theorem auditInvWithin {floor M p : Nat} (hpM : p ≤ M) {s : AuditState}
    (hInv : auditInv floor M p s) : preAuditSafe floor s := by
  have hAgeLtM : s.age < M := Nat.lt_of_lt_of_le hInv.1 hpM
  have hAgeSuccLeM : s.age + 1 ≤ M := hAgeLtM
  have h1 : floor + M ≤ s.reserve + M :=
    Nat.le_trans hInv.2 (Nat.add_le_add_left (Nat.le_of_lt hAgeLtM) s.reserve)
  have hFl : floor ≤ s.reserve := leOfAddLeAddRight M h1
  have h2 : (floor + 1) + s.age ≤ s.reserve + s.age := by
    have hSub : floor + (s.age + 1) ≤ floor + M := Nat.add_le_add_left hAgeSuccLeM floor
    have hRearr : (floor + 1) + s.age = floor + (s.age + 1) :=
      (Nat.add_assoc floor 1 s.age).trans (congrArg (floor + ·) (Nat.add_comm 1 s.age))
    exact Nat.le_trans (hRearr ▸ hSub) hInv.2
  have hFl1 : floor + 1 ≤ s.reserve := leOfAddLeAddRight s.age h2
  have hSubFl : floor ≤ s.reserve - 1 :=
    leSubOfAddLe (Nat.add_comm 1 floor ▸ hFl1)
  exact ⟨hFl, hSubFl⟩

private theorem auditInvClosed (floor M p : Nat) (hpPos : 1 ≤ p) (hpM : p ≤ M) :
    Invariant (auditProcess floor M p) (auditInv floor M p) := by
  intro s _ t hStep hInv
  have ht : t = auditStep floor M p s := hStep
  subst ht
  unfold auditStep
  cases hDec : Nat.decLt (s.age + 1) p with
  | isTrue hLt =>
    rw [if_pos hLt]
    have hFl1 : floor + 1 ≤ s.reserve := by
      have hAgeSuccLeM : s.age + 1 ≤ M := Nat.le_trans (Nat.le_of_lt hLt) hpM
      have hSub : floor + (s.age + 1) ≤ floor + M := Nat.add_le_add_left hAgeSuccLeM floor
      have hRearr : (floor + 1) + s.age = floor + (s.age + 1) :=
        (Nat.add_assoc floor 1 s.age).trans (congrArg (floor + ·) (Nat.add_comm 1 s.age))
      exact leOfAddLeAddRight s.age (Nat.le_trans (hRearr ▸ hSub) hInv.2)
    have hResPos : 1 ≤ s.reserve := Nat.le_trans (Nat.le_add_left 1 floor) hFl1
    refine ⟨hLt, ?_⟩
    have hCancel : s.reserve - 1 + (s.age + 1) = s.reserve + s.age := by
      calc s.reserve - 1 + (s.age + 1)
          = s.reserve - 1 + (1 + s.age) := congrArg (s.reserve - 1 + ·) (Nat.add_comm s.age 1)
        _ = (s.reserve - 1 + 1) + s.age := (Nat.add_assoc (s.reserve - 1) 1 s.age).symm
        _ = s.reserve + s.age := congrArg (· + s.age) (subAddCancel hResPos)
    exact hCancel ▸ hInv.2
  | isFalse hNotLt =>
    rw [if_neg hNotLt]
    exact ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hpPos, Nat.le_of_eq (Nat.add_zero (floor + M)).symm⟩

private theorem auditReachBeforePeriod (floor M p : Nat) :
    ∀ k : Nat, k < p → k ≤ M →
      Reach (auditProcess floor M p) { age := 0, reserve := floor + M }
        { age := k, reserve := floor + M - k }
  | 0, _, _ => Reach.refl (auditProcess floor M p) _
  | k + 1, hkLt, hkM => by
    have ih := auditReachBeforePeriod floor M p k (Nat.lt_of_succ_lt hkLt) (Nat.le_of_succ_le hkM)
    have hStep : (auditProcess floor M p).step
        { age := k, reserve := floor + M - k } ()
        { age := k + 1, reserve := floor + M - (k + 1) } := by
      show { age := k + 1, reserve := floor + M - (k + 1) } =
        auditStep floor M p { age := k, reserve := floor + M - k }
      unfold auditStep
      rw [if_pos hkLt, subSub (floor + M) k 1]
    exact Reach.trans ih (Reach.ofStep hStep)

/-- Exact safety characterization for proactive audit period `p` under masked drain margin `M`:
for `0 < floor` and `1 ≤ p`, `ViabilityKernel` (equivalently `Gfp`) holds iff `p ≤ M`. -/
theorem auditSafeIff (floor M p : Nat) (hFloorPos : 0 < floor) (hpPos : 1 ≤ p) :
    ViabilityKernel (auditProcess floor M p) (preAuditSafe floor)
      { age := 0, reserve := floor + M } ↔ p ≤ M := by
  constructor
  · intro hViab
    cases Nat.lt_or_ge M p with
    | inl hMp =>
      have hReach := auditReachBeforePeriod floor M p M hMp (Nat.le_refl M)
      have hSafe := hViab { age := M, reserve := floor + M - M } hReach
      have hEq : floor + M - M = floor := addSubCancel floor M
      have hBad : floor ≤ floor - 1 := by
        have h : floor ≤ floor + M - M - 1 := hSafe.2
        rw [hEq] at h
        exact h
      have hLt : floor - 1 < floor := by
        have hDecomp : floor = (floor - 1) + 1 := (subAddCancel hFloorPos).symm
        calc floor - 1 < (floor - 1) + 1 := Nat.lt_succ_self (floor - 1)
          _ = floor := hDecomp.symm
      exact False.elim (Nat.not_lt_of_ge hBad hLt)
    | inr hpM => exact hpM
  · intro hpM
    have hCert : ViabilityCert (auditProcess floor M p) (preAuditSafe floor) (auditInv floor M p) :=
      ⟨fun _ hInv => auditInvWithin hpM hInv, auditInvClosed floor M p hpPos hpM⟩
    exact hCert.kernel ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hpPos,
      Nat.le_of_eq (Nat.add_zero (floor + M)).symm⟩

/-- **Audit-Frequency Sandwich (`0` axioms):**
for a `TwoSpeedSystem`, deadline margin `M`, floor `0 < floor`, and candidate period `p`:
1. safety (`ViabilityKernel` / `Gfp`) holds iff `1 ≤ p ∧ p ≤ M` (for positive `p`);
2. cost advantage over pure slow over every `p`-step window holds iff `cUnpack < p * (cSlow - cFast)`;
3. both hold simultaneously iff `1 ≤ p ∧ p ≤ M ∧ cUnpack < p * (cSlow - cFast)`. -/
theorem auditPeriodSandwichIff
    {S : Type u} {Handle : Type v} {Out : Type w} {W : Type z}
    (sys : TwoSpeedSystem S Handle Out W)
    (floor M p : Nat) (hFloorPos : 0 < floor) :
    (1 ≤ p ∧
      Gfp (guardBoxOp (stepRel (auditProcess floor M p)) (preAuditSafe floor))
        { age := 0, reserve := floor + M } ∧
      p * sys.cFast + sys.cUnpack < p * sys.cSlow) ↔
    (1 ≤ p ∧ p ≤ M ∧ sys.cUnpack < p * (sys.cSlow - sys.cFast)) := by
  have hLe : sys.cFast ≤ sys.cSlow := Nat.le_of_lt sys.fastCheaper
  have hCost := twoSpeedBeatsPureSlowIff (cUnpack := sys.cUnpack) (L := p) hLe
  constructor
  · rintro ⟨hpPos, hGfp, hCheaper⟩
    have hViab := kernelIffGfp.mpr hGfp
    have hpM := (auditSafeIff floor M p hFloorPos hpPos).mp hViab
    exact ⟨hpPos, hpM, hCost.mp hCheaper⟩
  · rintro ⟨hpPos, hpM, hGain⟩
    have hViab := (auditSafeIff floor M p hFloorPos hpPos).mpr hpM
    exact ⟨hpPos, kernelIffGfp.mp hViab, hCost.mpr hGain⟩

/-- **Collapse of Caching Window (`shortDeadlineForcesPureSlow`, `0` axioms):**
whenever `M * (cSlow - cFast) ≤ cUnpack`, NO audit period `p ≤ M` can simultaneously be safe
(`1 ≤ p ∧ p ≤ M`) AND strictly cheaper than pure slow compositional evaluation. -/
theorem shortDeadlineForcesPureSlow
    {S : Type u} {Handle : Type v} {Out : Type w} {W : Type z}
    (sys : TwoSpeedSystem S Handle Out W)
    (M : Nat) (hShort : M * (sys.cSlow - sys.cFast) ≤ sys.cUnpack) :
    ¬ ∃ p : Nat, 1 ≤ p ∧ p ≤ M ∧ p * sys.cFast + sys.cUnpack < p * sys.cSlow := by
  rintro ⟨p, _, hpM, hCheaper⟩
  have hLe : sys.cFast ≤ sys.cSlow := Nat.le_of_lt sys.fastCheaper
  have hGain : sys.cUnpack < p * (sys.cSlow - sys.cFast) :=
    (twoSpeedBeatsPureSlowIff (cUnpack := sys.cUnpack) (L := p) hLe).mp hCheaper
  have hMono : p * (sys.cSlow - sys.cFast) ≤ M * (sys.cSlow - sys.cFast) :=
    Nat.mul_le_mul_right (sys.cSlow - sys.cFast) hpM
  exact Nat.not_lt_of_ge (Nat.le_trans hMono hShort) hGain

/-- Exact non-emptiness criterion for the proactive audit sandwich:
a safe and strictly cheaper period `p` exists iff `cUnpack < M * (cSlow - cFast)`
(achieved at `p = M`). -/
theorem auditWindowExistsIff
    {S : Type u} {Handle : Type v} {Out : Type w} {W : Type z}
    (sys : TwoSpeedSystem S Handle Out W) (M : Nat) :
    (∃ p : Nat, 1 ≤ p ∧ p ≤ M ∧ p * sys.cFast + sys.cUnpack < p * sys.cSlow) ↔
      sys.cUnpack < M * (sys.cSlow - sys.cFast) := by
  have hLe : sys.cFast ≤ sys.cSlow := Nat.le_of_lt sys.fastCheaper
  constructor
  · intro hEx
    cases Nat.lt_or_ge sys.cUnpack (M * (sys.cSlow - sys.cFast)) with
    | inl hLt => exact hLt
    | inr hGe => exact False.elim (shortDeadlineForcesPureSlow sys M hGe hEx)
  · intro hGain
    have hMPos : 1 ≤ M := by
      cases M with
      | zero =>
        rw [Nat.zero_mul] at hGain
        exact False.elim (Nat.not_lt_zero _ hGain)
      | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
    exact ⟨M, hMPos, Nat.le_refl M,
      (twoSpeedBeatsPureSlowIff (cUnpack := sys.cUnpack) (L := M) hLe).mpr hGain⟩

/-! ## 6. Theorem 5: Handles That Do Not Rest on the Changed Root Keep Their Meaning -/

/-- Number of handles in `handles` touched by a repair filter `touched : W → Bool`. -/
def repairTouchCount {W : Type u} (touched : W → Bool) : List W → Nat
  | [] => 0
  | w :: ws => (if touched w then 1 else 0) + repairTouchCount touched ws

theorem repairTouchCountLeLength {W : Type u} (touched : W → Bool) :
    ∀ handles : List W, repairTouchCount touched handles ≤ handles.length
  | [] => Nat.le_refl 0
  | w :: ws => by
    have ih := repairTouchCountLeLength touched ws
    show (if touched w then 1 else 0) + repairTouchCount touched ws ≤ ws.length + 1
    cases touched w with
    | true =>
      rw [if_pos rfl, Nat.add_comm 1]
      exact Nat.succ_le_succ ih
    | false =>
      rw [if_neg (fun h => Bool.noConfusion h), Nat.zero_add]
      exact Nat.le_succ_of_le ih

theorem repairTouchCountLtLengthOfClean {W : Type u} (touched : W → Bool) :
    ∀ {handles : List W} {h : W}, h ∈ handles → touched h = false →
      repairTouchCount touched handles < handles.length
  | [], _, hMem, _ => nomatch hMem
  | w :: ws, h, hMem, hClean => by
    cases hMem with
    | head =>
      show (if touched w then 1 else 0) + repairTouchCount touched ws < ws.length + 1
      rw [hClean, if_neg (fun hc => Bool.noConfusion hc), Nat.zero_add]
      exact Nat.lt_succ_of_le (repairTouchCountLeLength touched ws)
    | tail _ hTail =>
      have ih := repairTouchCountLtLengthOfClean touched hTail hClean
      show (if touched w then 1 else 0) + repairTouchCount touched ws < ws.length + 1
      cases touched w with
      | true =>
        rw [if_pos rfl, Nat.add_comm 1]
        exact Nat.succ_lt_succ ih
      | false =>
        rw [if_neg (fun hc => Bool.noConfusion hc), Nat.zero_add]
        exact Nat.lt_trans ih (Nat.lt_succ_self ws.length)

/-- Opaque full-table repair touches every handle in the table. -/
theorem opaqueFullTableRepairTouchesAll {W : Type u} :
    ∀ handles : List W, repairTouchCount (fun _ => true) handles = handles.length
  | [] => rfl
  | _ :: ws => by
    show 1 + repairTouchCount (fun _ => true) ws = ws.length + 1
    rw [opaqueFullTableRepairTouchesAll ws, Nat.add_comm 1 ws.length]

/-- Every handle in a grounded provenance DAG admits a terminating root spelling
(`Vocabulary.tracesToRoots`). -/
theorem groundedHandleHasRootSpelling {W : Type u} {S : Type v}
    {define : W → Option (List W)} (grounded : WellFoundedDef (uses define)) (h : W) :
    ∃ spelling : List W, Spells S define h spelling :=
  tracesToRoots (S := S) (grounded.apply h)

/-- **A Change at One Root Leaves Other Handles Alone (`rootChangeKeepsIndependentHandles`):**
in a grounded definition graph `define`, let `old` and `new` both follow `define` and agree on every
root other than `r`. The root `r` and this agreement are given; no unpacking and no way of finding
`r` is modelled. Then, by `Vocabulary.repairStaysLocal`:
1. every handle `h` whose dependency cone `RestsOn define h` excludes `r` keeps its exact
   continuation meaning `Same old ask (old s h) (new s h)` across all states `s`;
2. for any list `handles : List W` and any filter `touched : W → Bool` (not tied to `RestsOn`), the
   filtered count is at most the count of the full list;
3. whenever at least one handle `h ∈ handles` is untouched (`touched h = false`), the filtered count
   is strictly smaller than the count of the full list. -/
theorem rootChangeKeepsIndependentHandles
    {W : Type u} {S : Type v} {C : Type w}
    {define : W → Option (List W)} (grounded : WellFoundedDef (uses define))
    {old new : S → W → S} {ask : C → S → Prop}
    (keepOld : ∀ w, Keeps define old w)
    (keepNew : ∀ w, Keeps define new w)
    (r : W)
    (otherRootsSame : ∀ root, IsRoot define root → root ≠ r → ∀ s, new s root = old s root) :
    (∀ h : W, ¬ RestsOn define h r → ∀ s : S, Same old ask (old s h) (new s h)) ∧
    (∀ handles : List W, ∀ touched : W → Bool,
      repairTouchCount touched handles ≤ repairTouchCount (fun _ => true) handles) ∧
    (∀ handles : List W, ∀ touched : W → Bool, ∀ h : W,
      h ∈ handles → touched h = false →
      repairTouchCount touched handles < repairTouchCount (fun _ => true) handles) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hExcl s
    exact repairStaysLocal (define' := define) (grounded.apply h)
      (fun part _ => keepOld part)
      (fun part _ => keepNew part)
      (fun _ _ => rfl)
      (fun root hCone hIsRoot s' =>
        otherRootsSame root hIsRoot (fun hEq => hExcl (hEq ▸ hCone)) s')
      s
  · intro handles touched
    rw [opaqueFullTableRepairTouchesAll handles]
    exact repairTouchCountLeLength touched handles
  · intro handles touched h hMem hClean
    rw [opaqueFullTableRepairTouchesAll handles]
    exact repairTouchCountLtLengthOfClean touched hMem hClean

end Dao.Core.Communication.TwoSpeedCompression
