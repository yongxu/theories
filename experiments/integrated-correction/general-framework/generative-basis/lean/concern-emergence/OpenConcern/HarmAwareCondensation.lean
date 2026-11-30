import ConcernEmergence.Core
import OpenOntology.ScaleCondensation

/-!
# Harm-Aware Scale Condensation, Minority Erasure, & Coalition Phase Transitions (`ConcernEmergence.ScaleConcern`)

Deep-Water Track B `#26 ConcernEmergence`, 28 November 2026. Pure `0`-authored-axiom `L1`
module compiled without Mathlib (`0` Mathlib imports, `0` authored axioms across every authored
declaration — compiler-generated `*.injEq` helpers on `propext` are audited separately and never
used inside authored proofs — `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`,
`0` `admit`, `0` `native_decide`, `0` warnings, `0` market-word declaration names, `0` `have _ :=`).

Implements harm-aware endogenous scale condensation and open-coalition concern formation across four parts:
1. **Harm-aware endogenous behavioral congruence (`harmSignatureEq`, `harmBehavRefineEq`) & grammar
   core join:** `harmSignatureEq_equiv`, `harmBehavRefineEq_equiv`,
   `harmBehavRefineEq_refines_behavRefineEq`, `harmBehavRefineEq_implies_harm_agree`,
   `harmBehavRefineEq_stabilized_congruent`, `harmContextEq_core_is_coarsest_harm_lumpable`
   (calling `OpenOntology.ScaleCondensation.contextEq_core_is_coarsest_lumpable_class` and
   `Becoming.«定后遍后则核为其内最粗同行之类»`), `condensedConcernStage`,
   `condensationConcernPullbackAt` (with `entity_reserve_le`), `condensationConcernHandoff`,
   `condensationConcern_uniform_fiber_protection`, `condensationConcern_preserves_anchor_and_kernel`.
2. **Witness W2 Majority-Debit-Only Minority Erasure Wall, Probe D Contrast, & Multi-Step Moore Refinement:**
   shared 4-state `dom4`, 3-action `W3Act`, 2-entity `W2Entity`, `w3Next`, `w3DynDebit` (majority-only),
   `w3MinDraw`, `w3JointDebitNat`, `w3HarmB`, `w3HarmEq`, `w2_endogenous_dynOnly_vs_harmAware`,
   `w2_jointDebit_behavRefine_matches_harmAware` (Probe D: when dynamics debit already internalizes
   minority harm, dynamics-only `behavRefineEq` already recovers `w3HarmEq`),
   `w2_multistep_moore_refinement_strict` (genuine `k = 0 ≠ k = 1` multi-step Moore lookahead split
   `2 < 3 < 4` stabilizing at `k = 2`), `w2_harmCore_matches_macroBlock`,
   `w2_dynamics_only_minority_erasure_wall`, `w2_harm_aware_condensation_protects_minority`.
3. **Witness W3 Reserve-Coupled Multi-Scale Concern Cone & All-15-Partition Uniqueness:**
   under the stated monotone upkeep schedule `w3CareIface` (`0 / 1 / 2 / 7`), `w3CareIface_mono`,
   `w3OOver` (`10 > 5`), `w3ODynOnly` (`11 > 5`), `w3OHarmCond` (`1 + 2 + 2 = 5 ≤ 5`), `w3OMicro` (`10 > 5`),
   `concern_unique_viable_partition_of_dom4`, `concern_scale_cone_necessity`,
   `w3_macro_kernel_lifts_to_micro_closedLoop`, `w3_micro_to_nextScale_concern_chain`
   (`4 → 3 → 4` finite configuration blocks, each full state carrying two reserve coordinates
   `(rJoint, rMin)`, `2 → 2 → 3` entities with dynamical `OpenLoopHarmableEntity w3NextOpenProc (.inr ())`,
   `10 → 5 → 5` joint reserves).
4. **Open Reciprocal `careFieldGate` Coalition Phase Transition & Evaluative Firewall:**
   bundled cross-regime specs (`CoalitionCommonsSpec`, `CoalitionAssortmentSpec`, `CoalitionNashGateSpec`,
   `CoalitionCareFieldSpec`), `open_careFieldGate_coalition_phase_transition` (cross-regime synthesis join
   across four upstream coalition/gate specs — not a single common trajectory), `careFieldSoloStage`,
   `careFieldCoalitionStage`, `careFieldOpenProc` (shared pool reserve `R`, individual floors `floor`,
   and open-loop unguarded overdraw dropping `R → 0 < floor`),
   `careField_concern_handoff_admits_vulnerable_and_rejects_predator`
   (with dynamical `OpenLoopHarmableEntity`), `ScaleConcernWitness`, `scaleConcern_evaluative_firewall`.

What is not shown: whether any empirical multi-scale system meets `MicroConstant`, monotone upkeep
schedules, or care-field surplus premises (`AGENTS.md` Rule 2). No ethical premise is entailed.
-/

namespace ConcernEmergence.ScaleConcern

open Becoming Generative OpenOntology OpenOntology.ScaleCondensation ConcernEmergence

universe u v

/-! ## Part 1: Harm-Aware Endogenous Behavioral Congruence & Grammar Core Join -/

/-- Zero-step harm-aware endogenous behavioral signature equivalence: two micro states agree on
guard, step debits across `acts`, AND per-action harm indicator `harmB` across `acts`. -/
def harmSignatureEq {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool)
    (x y : S) : Bool :=
  microSignatureEq acts guardB debitB x y &&
  acts.all (fun a => CoreHelpers.boolEq (harmB x a) (harmB y a))

theorem harmSignatureEq_equiv {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool) :
    BoolEquiv (harmSignatureEq acts guardB debitB harmB) where
  refl x :=
    ListTests.and_true_iff.mpr
      ⟨(microSignatureEq_equiv acts guardB debitB).refl x,
       ListTests.all_true_iff.mpr fun a _ => CoreHelpers.boolEq_refl (harmB x a)⟩
  symm h :=
    let ⟨hSig, hHarm⟩ := ListTests.and_true_iff.mp h
    ListTests.and_true_iff.mpr
      ⟨(microSignatureEq_equiv acts guardB debitB).symm hSig,
       ListTests.all_true_iff.mpr fun a hMem =>
         (CoreHelpers.boolEq_true_iff _ _).mpr
           ((CoreHelpers.boolEq_true_iff _ _).mp (ListTests.all_true_iff.mp hHarm a hMem)).symm⟩
  trans h1 h2 :=
    let ⟨hSig1, hHarm1⟩ := ListTests.and_true_iff.mp h1
    let ⟨hSig2, hHarm2⟩ := ListTests.and_true_iff.mp h2
    ListTests.and_true_iff.mpr
      ⟨(microSignatureEq_equiv acts guardB debitB).trans hSig1 hSig2,
       ListTests.all_true_iff.mpr fun a hMem =>
         (CoreHelpers.boolEq_true_iff _ _).mpr
           (((CoreHelpers.boolEq_true_iff _ _).mp (ListTests.all_true_iff.mp hHarm1 a hMem)).trans
            ((CoreHelpers.boolEq_true_iff _ _).mp (ListTests.all_true_iff.mp hHarm2 a hMem)))⟩

/-- `k`-step iterative harm-aware Moore/bisimulation refinement derived endogenously from micro
guards, debits, harm indicators, and dynamics (`next`). -/
def harmBehavRefineEq {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool)
    (next : S → Act → S) : Nat → S → S → Bool
  | 0, x, y => harmSignatureEq acts guardB debitB harmB x y
  | k + 1, x, y =>
    harmBehavRefineEq acts guardB debitB harmB next k x y &&
    acts.all (fun a => harmBehavRefineEq acts guardB debitB harmB next k (next x a) (next y a))

theorem harmBehavRefineEq_equiv {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool)
    (next : S → Act → S) :
    ∀ k : Nat, BoolEquiv (harmBehavRefineEq acts guardB debitB harmB next k)
  | 0 => harmSignatureEq_equiv acts guardB debitB harmB
  | k + 1 =>
    let ih := harmBehavRefineEq_equiv acts guardB debitB harmB next k
    { refl := fun x =>
        ListTests.and_true_iff.mpr
          ⟨ih.refl x, ListTests.all_true_iff.mpr fun a _ => ih.refl (next x a)⟩
      symm := fun h =>
        let ⟨h0, hNext⟩ := ListTests.and_true_iff.mp h
        ListTests.and_true_iff.mpr
          ⟨ih.symm h0, ListTests.all_true_iff.mpr fun a hMem =>
            ih.symm (ListTests.all_true_iff.mp hNext a hMem)⟩
      trans := fun h1 h2 =>
        let ⟨h10, h1Next⟩ := ListTests.and_true_iff.mp h1
        let ⟨h20, h2Next⟩ := ListTests.and_true_iff.mp h2
        ListTests.and_true_iff.mpr
          ⟨ih.trans h10 h20, ListTests.all_true_iff.mpr fun a hMem =>
            ih.trans (ListTests.all_true_iff.mp h1Next a hMem)
              (ListTests.all_true_iff.mp h2Next a hMem)⟩ }

/-- Every `k`-step harm-aware congruence refines (is included in) the corresponding dynamics-only
`behavRefineEq` congruence (strict refinement holds on concrete witnesses like W2 where harm splits
dynamical fibers, not universally). -/
theorem harmBehavRefineEq_refines_behavRefineEq {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool)
    (next : S → Act → S) :
    ∀ (k : Nat) {x y : S},
      harmBehavRefineEq acts guardB debitB harmB next k x y = true →
      behavRefineEq acts guardB debitB next k x y = true
  | 0, _, _, h => ListTests.and_left h
  | k + 1, _, _, h =>
    let ⟨h0, hNext⟩ := ListTests.and_true_iff.mp h
    ListTests.and_true_iff.mpr
      ⟨harmBehavRefineEq_refines_behavRefineEq acts guardB debitB harmB next k h0,
       ListTests.all_true_iff.mpr fun a ha =>
         harmBehavRefineEq_refines_behavRefineEq acts guardB debitB harmB next k
           (ListTests.all_true_iff.mp hNext a ha)⟩

/-- Harm-aware congruence implies pointwise agreement on micro guard, step debits, and harm flags
across every action in `acts`. -/
theorem harmBehavRefineEq_implies_harm_agree {S Act : Type} (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool)
    (next : S → Act → S) :
    ∀ (k : Nat) {x y : S},
      harmBehavRefineEq acts guardB debitB harmB next k x y = true →
      guardB x = guardB y ∧
      (∀ a, a ∈ acts → debitB x a = debitB y a ∧ harmB x a = harmB y a)
  | 0, _, _, h =>
    let ⟨hSig, hHarm⟩ := ListTests.and_true_iff.mp h
    let ⟨hG, hD⟩ := behavRefineEq_implies_signature acts guardB debitB next 0 hSig
    ⟨hG, fun a ha =>
      ⟨hD a ha, (CoreHelpers.boolEq_true_iff _ _).mp (ListTests.all_true_iff.mp hHarm a ha)⟩⟩
  | k + 1, _, _, h =>
    harmBehavRefineEq_implies_harm_agree acts guardB debitB harmB next k (ListTests.and_left h)

/-- **Harm-Aware Endogenous Congruence Stabilization (`harmBehavRefineEq_stabilized_congruent`):**
Whenever iterative harm-aware refinement stabilizes from step `k` to `k + 1` on `dom`, the
synthesized relation is automatically an equivalence, congruent on all `dom` transitions across
`acts` (globally `MicroCongruent` when `dom` and `acts` cover), refines `behavRefineEq`, and
enforces uniform guard, debit, and harm agreement. -/
theorem harmBehavRefineEq_stabilized_congruent {S Act : Type} (dom : List S) (acts : List Act)
    (guardB : S → Bool) (debitB : S → Act → Nat) (harmB : S → Act → Bool)
    (next : S → Act → S) (k : Nat)
    (hStab : ∀ x y, x ∈ dom → y ∈ dom →
      harmBehavRefineEq acts guardB debitB harmB next k x y = true →
      harmBehavRefineEq acts guardB debitB harmB next (k + 1) x y = true) :
    let eqB := harmBehavRefineEq acts guardB debitB harmB next k
    BoolEquiv eqB ∧
    (∀ x y, x ∈ dom → y ∈ dom → eqB x y = true →
      ∀ a, a ∈ acts → eqB (next x a) (next y a) = true) ∧
    (∀ x y, eqB x y = true → behavRefineEq acts guardB debitB next k x y = true) ∧
    (∀ x y, eqB x y = true →
      guardB x = guardB y ∧ ∀ a, a ∈ acts → debitB x a = debitB y a ∧ harmB x a = harmB y a) ∧
    ((∀ x, x ∈ dom) → (∀ a, a ∈ acts) → MicroCongruent next eqB) := by
  let eqB := harmBehavRefineEq acts guardB debitB harmB next k
  have hCongDom : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true →
      ∀ a, a ∈ acts → eqB (next x a) (next y a) = true := by
    intro x y hx hy hXY a ha
    have hNext := ListTests.and_right (hStab x y hx hy hXY)
    exact ListTests.all_true_iff.mp hNext a ha
  exact ⟨harmBehavRefineEq_equiv acts guardB debitB harmB next k,
    hCongDom,
    fun _ _ hXY => harmBehavRefineEq_refines_behavRefineEq acts guardB debitB harmB next k hXY,
    fun _ _ hXY => harmBehavRefineEq_implies_harm_agree acts guardB debitB harmB next k hXY,
    fun hCovDom hCovActs x y hXY a => hCongDom x y (hCovDom x) (hCovDom y) hXY a (hCovActs a)⟩

/-- **Coarsest Harm-Aware Lumpable Grammar Core (`harmContextEq_core_is_coarsest_harm_lumpable`):**
Directly calls `OpenOntology.ScaleCondensation.contextEq_core_is_coarsest_lumpable_class` AND
`Becoming.«定后遍后则核为其内最粗同行之类»`: combining dynamical liveness `live` with harm
contexts `harmCtx` into `jointLive`, the grammar core `«核» R (ContextEq jointLive)` is the coarsest
`«同行»`-lumpable equivalence class simultaneously respecting both `ContextEq live` and
`ContextEq harmCtx`, and refines (is included in) the dynamics-only core `«核» R (ContextEq live)`
(strict refinement holds on concrete witnesses like W2 where harm splits dynamical fibers, not
universally when harm duplicates `live`). -/
theorem harmContextEq_core_is_coarsest_harm_lumpable {C H : Type u} {S : Type v}
    (live : C → S → Prop) (harmCtx : H → S → Prop) (R : «际» S)
    (hFixed : «定后» R) (hTotal : ∀ x, ∃ y, R x y) :
    let jointLive : Sum C H → S → Prop := fun ch s => Sum.casesOn ch (fun c => live c s) (fun h => harmCtx h s)
    («类» («核» R (ContextEq jointLive)) ∧
     «则» («核» R (ContextEq jointLive)) (ContextEq live) ∧
     «则» («核» R (ContextEq jointLive)) (ContextEq harmCtx) ∧
     «同行» R («核» R (ContextEq jointLive)) ∧
     «则» («核» R (ContextEq jointLive)) («核» R (ContextEq live))) ∧
    ∀ E : «际» S, «类» E → «则» E (ContextEq live) → «则» E (ContextEq harmCtx) → «同行» R E →
      «则» E («核» R (ContextEq jointLive)) := by
  let jointLive : Sum C H → S → Prop :=
    fun ch s => Sum.casesOn ch (fun c => live c s) (fun h => harmCtx h s)
  have hJoint := Becoming.«定后遍后则核为其内最粗同行之类»
    (contextEq_is_grammar_class jointLive) hFixed hTotal
  have hDyn := OpenOntology.ScaleCondensation.contextEq_core_is_coarsest_lumpable_class
    live R hFixed hTotal
  have hLeLive : «则» («核» R (ContextEq jointLive)) (ContextEq live) :=
    fun x y hK c => hJoint.1.2.1 x y hK (.inl c)
  have hLeHarm : «则» («核» R (ContextEq jointLive)) (ContextEq harmCtx) :=
    fun x y hK h => hJoint.1.2.1 x y hK (.inr h)
  have hRefDyn : «则» («核» R (ContextEq jointLive)) («核» R (ContextEq live)) :=
    hDyn.2 («核» R (ContextEq jointLive)) hJoint.1.1 hLeLive hJoint.1.2.2
  refine ⟨⟨hJoint.1.1, hLeLive, hLeHarm, hJoint.1.2.2, hRefDyn⟩,
    fun E hCls hEL hEH hAlike => ?_⟩
  refine hJoint.2 E hCls (fun x y hE ch => ?_) hAlike
  cases ch with
  | inl c => exact hEL x y hE c
  | inr h => exact hEH x y hE h

/-- Lift a condensed `MacroBlock` carrier directly into a first-class local `ConcernStage.{0}`. -/
def condensedConcernStage (C : ConcernStage.{0}) (dom : List C.base.State)
    (eqB : C.base.State → C.base.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat) : ConcernStage.{0} where
  base := OpenOntology.ScaleCondensation.condensedStage C.base dom eqB hEq hCover macroIface
  Entity := C.Entity
  concerned := C.concerned
  entityFloor b e := C.entityFloor b.rep e
  entityReserve b e := C.entityReserve b.rep e
  harm b a e := C.harm b.rep a e
  concern_guard_floor b e hG hC := C.concern_guard_floor b.rep e hG hC

/-- Source-pinned contravariant concern pullback via `sectionAt`, preserving every entity floor,
entity reserve upper bound (`entity_reserve_le`), and harm risk under intra-fiber invariance. -/
def condensationConcernPullbackAt (C : ConcernStage.{0}) (dom : List C.base.State)
    (eqB : C.base.State → C.base.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat) (s₁ : C.base.State)
    (hAnchorResp : ∀ x y, eqB x y = true → C.base.anchorGuard x → C.base.anchorGuard y)
    (hFloorAgree : ∀ x y, eqB x y = true → C.base.floor x = C.base.floor y)
    (hEntFloorAgree : ∀ x y, eqB x y = true → ∀ e, C.entityFloor x e = C.entityFloor y e)
    (hEntResAgree : ∀ x y, eqB x y = true → ∀ e, C.entityReserve x e = C.entityReserve y e)
    (hHarmResp : ∀ x y, eqB x y = true → ∀ a e, C.harm x a e → C.harm y a e) :
    ConcernPullback C (condensedConcernStage C dom eqB hEq hCover macroIface) where
  basePullback :=
    OpenOntology.ScaleCondensation.condensationPullbackAt C.base dom eqB hEq hCover macroIface s₁
      hAnchorResp hFloorAgree
  embedEntity e := e
  embed_inj _ _ h := h
  concern_monotone _ h := h
  entity_floor_le b e :=
    Nat.le_of_eq (hEntFloorAgree (sectionAt dom eqB s₁ b) b.rep (sectionAt_equiv_rep dom eqB hEq s₁ b) e)
  entity_reserve_le b e :=
    Nat.le_of_eq (hEntResAgree b.rep (sectionAt dom eqB s₁ b) (hEq.symm (sectionAt_equiv_rep dom eqB hEq s₁ b)) e)
  harm_pullback b e hRisk :=
    match hRisk with
    | ⟨a₁, hH⟩ =>
      ⟨a₁, hHarmResp (sectionAt dom eqB s₁ b) b.rep (sectionAt_equiv_rep dom eqB hEq s₁ b) a₁ e hH⟩

/-- Anchored concern condensation handoff requiring intra-fiber harm invariance (`hHarmResp`),
reserve invariance (`hResAgree`), step-draw invariance (`hDrawAgree`), per-entity floor invariance
(`hEntFloorAgree`), and per-entity reserve invariance (`hEntResAgree`). -/
def condensationConcernHandoff (C : ConcernStage.{0}) (dom : List C.base.State)
    (eqB : C.base.State → C.base.State → Bool) (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat)
    (hConst : MicroConstant C.base.proc eqB)
    (hAnchorResp : ∀ x y, eqB x y = true → C.base.anchorGuard x → C.base.anchorGuard y)
    (hLocalResp : ∀ x y, eqB x y = true → C.base.localGuard x → C.base.localGuard y)
    (hFloorAgree : ∀ x y, eqB x y = true → C.base.floor x = C.base.floor y)
    (hResAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → C.base.reserve x = C.base.reserve y)
    (hDrawAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → ∀ a, C.base.stepDraw x a = C.base.stepDraw y a)
    (hEntFloorAgree : ∀ x y, eqB x y = true → ∀ e, C.entityFloor x e = C.entityFloor y e)
    (hEntResAgree : ∀ x y, eqB x y = true → ∀ e, C.entityReserve x e = C.entityReserve y e)
    (hHarmResp : ∀ x y, eqB x y = true → ∀ a e, C.harm x a e → C.harm y a e)
    (s₁ : C.base.State) (switchDraw : Nat)
    (hAfford : C.base.floor s₁ + switchDraw ≤ C.base.reserve s₁)
    (hRes : switchDraw + C.base.reserve s₁ ≤ C.base.reserve s₁)
    (hCone : ∃ a : C.base.Act,
      C.base.floor s₁ + C.base.stepDraw s₁ a + macroIface (condense dom eqB hEq hCover s₁) ≤ C.base.reserve s₁)
    (hKern : Viability.Kernel C.base.proc C.base.fullGuard s₁) :
    ConcernHandoff C (condensedConcernStage C dom eqB hEq hCover macroIface)
      s₁ (condense dom eqB hEq hCover s₁) switchDraw where
  baseHandoff :=
    OpenOntology.ScaleCondensation.condensationHandoff C.base dom eqB hEq hCover macroIface
      hConst hAnchorResp hLocalResp hFloorAgree hResAgree hDrawAgree s₁ switchDraw hAfford hRes hCone hKern
  pullback :=
    condensationConcernPullbackAt C dom eqB hEq hCover macroIface s₁
      hAnchorResp hFloorAgree hEntFloorAgree hEntResAgree hHarmResp
  pullback_agree := rfl

/-- **Uniform Intra-Fiber Concern Protection (`condensationConcern_uniform_fiber_protection`):**
Directly uses `OpenOntology.ScaleCondensation.condensation_uniform_fiber_headroom` to transport
a headroom-safe action from `b.rep` to every micro state `x` inside block `b`, and combines it
with `hHarmFreeOfHeadroom`, `hHarmResp`, `hEntFloorAgree`, and `hEntResAgree` to certify BOTH
uniform headroom + harm-free action existence AND per-entity floor protection across the entire fiber. -/
theorem condensationConcern_uniform_fiber_protection (C : ConcernStage.{0}) (dom : List C.base.State)
    (eqB : C.base.State → C.base.State → Bool)
    (macroIface : MacroBlock dom eqB → Nat)
    (hFloorAgree : ∀ x y, eqB x y = true → C.base.floor x = C.base.floor y)
    (hResAgree : ∀ x y, eqB x y = true → C.base.reserve x = C.base.reserve y)
    (hDrawAgree : ∀ x y, eqB x y = true → ∀ a, C.base.stepDraw x a = C.base.stepDraw y a)
    (hEntFloorAgree : ∀ x y, eqB x y = true → ∀ e, C.entityFloor x e = C.entityFloor y e)
    (hEntResAgree : ∀ x y, eqB x y = true → ∀ e, C.entityReserve x e = C.entityReserve y e)
    (hHarmResp : ∀ x y, eqB x y = true → ∀ a e, C.harm x a e → C.harm y a e)
    (b : MacroBlock dom eqB)
    (hCone : ∃ a : C.base.Act,
      C.base.floor b.rep + C.base.stepDraw b.rep a + macroIface b ≤ C.base.reserve b.rep)
    (hHarmFreeOfHeadroom : ∀ a : C.base.Act,
      C.base.floor b.rep + C.base.stepDraw b.rep a + macroIface b ≤ C.base.reserve b.rep →
      ∀ e, C.concerned e → ¬ C.harm b.rep a e)
    (hGuardB : C.base.anchorGuard b.rep) :
    ∀ x : C.base.State, eqB x b.rep = true →
      (∃ a : C.base.Act,
        C.base.floor x + C.base.stepDraw x a + macroIface b ≤ C.base.reserve x ∧
        ∀ e, C.concerned e → ¬ C.harm x a e) ∧
      (∀ e, C.concerned e → C.entityFloor x e ≤ C.entityReserve x e) := by
  intro x hEqX
  obtain ⟨a, hHeadX⟩ := OpenOntology.ScaleCondensation.condensation_uniform_fiber_headroom C.base dom eqB
    macroIface hFloorAgree hResAgree hDrawAgree b hCone x hEqX
  have hHeadB : C.base.floor b.rep + C.base.stepDraw b.rep a + macroIface b ≤ C.base.reserve b.rep := by
    have hTmp := hHeadX
    rw [hFloorAgree x b.rep hEqX, hDrawAgree x b.rep hEqX a, hResAgree x b.rep hEqX] at hTmp
    exact hTmp
  refine ⟨⟨a, hHeadX, fun e hC hHx =>
      hHarmFreeOfHeadroom a hHeadB e hC (hHarmResp x b.rep hEqX a e hHx)⟩, fun e hC => ?_⟩
  rw [hEntFloorAgree x b.rep hEqX e, hEntResAgree x b.rep hEqX e]
  exact C.concern_guard_floor b.rep e hGuardB hC

/-- Extending an `OpenConcernChain` by `condensationConcernHandoff` preserves eternal viability,
origin anchor/floor, origin concern circle, and uniform intra-fiber headroom. -/
theorem condensationConcern_preserves_anchor_and_kernel {C₀ C : ConcernStage.{0}}
    {s₀ : C₀.base.State} {s₁ : C.base.State}
    (ch : OpenConcernChain C₀ s₀ C s₁)
    (dom : List C.base.State) (eqB : C.base.State → C.base.State → Bool)
    (hEq : BoolEquiv eqB) (hCover : ∀ x, x ∈ dom)
    (macroIface : MacroBlock dom eqB → Nat)
    (hConst : MicroConstant C.base.proc eqB)
    (hAnchorResp : ∀ x y, eqB x y = true → C.base.anchorGuard x → C.base.anchorGuard y)
    (hLocalResp : ∀ x y, eqB x y = true → C.base.localGuard x → C.base.localGuard y)
    (hFloorAgree : ∀ x y, eqB x y = true → C.base.floor x = C.base.floor y)
    (hResAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → C.base.reserve x = C.base.reserve y)
    (hDrawAgree : ∀ x y, x ∈ dom → y ∈ dom → eqB x y = true → ∀ a, C.base.stepDraw x a = C.base.stepDraw y a)
    (hEntFloorAgree : ∀ x y, eqB x y = true → ∀ e, C.entityFloor x e = C.entityFloor y e)
    (hEntResAgree : ∀ x y, eqB x y = true → ∀ e, C.entityReserve x e = C.entityReserve y e)
    (hHarmResp : ∀ x y, eqB x y = true → ∀ a e, C.harm x a e → C.harm y a e)
    (switchDraw : Nat)
    (hAfford : C.base.floor s₁ + switchDraw ≤ C.base.reserve s₁)
    (hRes : switchDraw + C.base.reserve s₁ ≤ C.base.reserve s₁)
    (hCone : ∃ a : C.base.Act,
      C.base.floor s₁ + C.base.stepDraw s₁ a + macroIface (condense dom eqB hEq hCover s₁) ≤ C.base.reserve s₁) :
    let h := condensationConcernHandoff C dom eqB hEq hCover macroIface hConst hAnchorResp hLocalResp
      hFloorAgree hResAgree hDrawAgree hEntFloorAgree hEntResAgree hHarmResp s₁ switchDraw hAfford hRes hCone
      ch.toOpenChain.currentKernel
    let ch' := OpenConcernChain.handoff ch h
    Viability.Kernel (condensedConcernStage C dom eqB hEq hCover macroIface).base.proc
      (condensedConcernStage C dom eqB hEq hCover macroIface).base.fullGuard
      (condense dom eqB hEq hCover s₁) ∧
    C₀.base.anchorGuard (ch'.pullback.basePullback.projState (condense dom eqB hEq hCover s₁)) ∧
    C₀.base.floor (ch'.pullback.basePullback.projState (condense dom eqB hEq hCover s₁)) ≤
      (condensedConcernStage C dom eqB hEq hCover macroIface).base.reserve (condense dom eqB hEq hCover s₁) ∧
    (∀ e : C₀.Entity, C₀.concerned e →
      (condensedConcernStage C dom eqB hEq hCover macroIface).concerned (ch'.pullback.embedEntity e) ∧
      C₀.entityFloor (ch'.pullback.basePullback.projState (condense dom eqB hEq hCover s₁)) e ≤
        (condensedConcernStage C dom eqB hEq hCover macroIface).entityReserve
          (condense dom eqB hEq hCover s₁) (ch'.pullback.embedEntity e)) ∧
    (∀ x : C.base.State, eqB x (condense dom eqB hEq hCover s₁).rep = true →
      ∃ a : C.base.Act,
        C.base.floor x + C.base.stepDraw x a + macroIface (condense dom eqB hEq hCover s₁) ≤
          C.base.reserve x) := by
  let h := condensationConcernHandoff C dom eqB hEq hCover macroIface hConst hAnchorResp hLocalResp
    hFloorAgree hResAgree hDrawAgree hEntFloorAgree hEntResAgree hHarmResp s₁ switchDraw hAfford hRes hCone
    ch.toOpenChain.currentKernel
  have hBase := OpenOntology.ScaleCondensation.condensation_preserves_anchor_and_kernel
    ch.toOpenChain dom eqB hEq hCover macroIface hConst hAnchorResp hLocalResp hFloorAgree
    hResAgree hDrawAgree switchDraw hAfford hRes hCone
  have hEntry := openConcernChain_non_sealing_next_entry ch h
  exact ⟨hEntry.1, hEntry.2.1, hEntry.2.2.2.1,
    fun e hc => let hE := hEntry.2.2.2.2 e hc; ⟨hE.1, hE.2.2⟩,
    hBase.2.2.2⟩

/-! ## Part 2: Witness W2 Majority-Debit-Only Minority Erasure Wall, Probe D Contrast, & Multi-Step Moore Refinement -/

/-- Three actions shared across Witnesses W2 & W3. -/
inductive W3Act : Type where
  | actA
  | actB
  | actC

def w3Acts : List W3Act := [.actA, .actB, .actC]

theorem mem_w3Acts : ∀ a : W3Act, a ∈ w3Acts
  | .actA => .head _
  | .actB => .tail _ (.head _)
  | .actC => .tail _ (.tail _ (.head _))

/-- Two entities shared across Witnesses W2 & W3: majority and minority. -/
inductive W2Entity : Type where
  | majority
  | minority

/-- Micro dynamics on `dom4` congruent with BOTH `eqLeft` (2-block) and `w3HarmEq` (3-block). -/
def w3Next (x : Bool × Bool) (a : W3Act) : Bool × Bool :=
  match a with
  | .actA => (false, if x.1 then false else !x.2)
  | .actB => (true, !x.2)
  | .actC => (false, if x.1 then true else !x.2)

/-- Majority / dynamics-only debit: depends ONLY on `x.1` (blind to `x.2` on `x.1 = false`). -/
def w3DynDebit (x : Bool × Bool) (a : W3Act) : Nat :=
  match x.1, a with
  | false, .actA => 1
  | false, .actB => 8
  | false, .actC => 1
  | true, .actA => 8
  | true, .actB => 1
  | true, .actC => 8

/-- Minority draw: strictly separates `(false, false)` (`.actA` safe, `.actC` drains `8`) from
`(false, true)` (`.actC` safe, `.actA` drains `8`) while staying uniform across `(true, *)`. -/
def w3MinDraw (x : Bool × Bool) (a : W3Act) : Nat :=
  match x.1, x.2, a with
  | false, false, .actA => 1
  | false, false, .actB => 1
  | false, false, .actC => 8
  | false, true, .actA => 8
  | false, true, .actB => 1
  | false, true, .actC => 1
  | true, false, .actA => 1
  | true, false, .actB => 1
  | true, false, .actC => 1
  | true, true, .actA => 1
  | true, true, .actB => 1
  | true, true, .actC => 1

/-- Joint majority+minority step debit (`2` on optimal safe action, `9` on any mismatched or
minority-harming action). -/
def w3JointDebitNat (x : Bool × Bool) (a : W3Act) : Nat :=
  w3DynDebit x a + w3MinDraw x a

/-- Boolean minority-harm indicator (`true` iff `w3MinDraw x a = 8`). -/
def w3HarmB (x : Bool × Bool) (a : W3Act) : Bool :=
  match x.1, x.2, a with
  | false, false, .actA => false
  | false, false, .actB => false
  | false, false, .actC => true
  | false, true, .actA => true
  | false, true, .actB => false
  | false, true, .actC => false
  | true, false, .actA => false
  | true, false, .actB => false
  | true, false, .actC => false
  | true, true, .actA => false
  | true, true, .actB => false
  | true, true, .actC => false

/-- Three-block harm-aware equivalence `{(F,F)}, {(F,T)}, {(T,F), (T,T)}`. -/
def w3HarmEq (x y : Bool × Bool) : Bool :=
  if x.1 then y.1 else (!y.1 && CoreHelpers.boolEq x.2 y.2)

theorem w3HarmEq_equiv : BoolEquiv w3HarmEq where
  refl x := by
    rcases x with ⟨b1, b2⟩
    cases b1 <;> cases b2 <;> rfl
  symm := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ h
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> first | rfl | exact Bool.noConfusion h
  trans := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ h1 h2
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;>
      first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

def w3GuardB (_ : Bool × Bool) : Bool := true

theorem w3Next_eqLeft_congruent : MicroCongruent w3Next eqLeft := by
  intro ⟨x1, x2⟩ ⟨y1, y2⟩ _ a
  cases a <;> rfl

theorem w3Next_harmEq_congruent : MicroCongruent w3Next w3HarmEq := by
  intro ⟨x1, x2⟩ ⟨y1, y2⟩ hEq a
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases a <;>
    first | rfl | exact Bool.noConfusion hEq

theorem w3Next_harmEq_constant : MicroConstant (Assurance.ofMap w3Next) w3HarmEq := by
  intro s s' hEq a t hStep
  refine ⟨w3Next s' a, rfl, ?_⟩
  rw [hStep]
  exact w3Next_harmEq_congruent s s' hEq a

/-- **Majority-Debit-Only vs. Harm-Aware Endogenous Derivation (`w2_endogenous_dynOnly_vs_harmAware`):**
Without hand-supplying any partition:
1. Majority-debit-only `behavRefineEq` (using `w3DynDebit`, which tracks only majority debit and omits
   minority harm) derives 2-block `eqLeft` (merging `(F,F)` & `(F,T)`) stabilizing at `k = 1`;
2. Harm-aware `harmBehavRefineEq` (adjoining `w3HarmB`) derives 3-block `w3HarmEq`
   (`{(F,F)}, {(F,T)}, {(T,F),(T,T)}`) stabilizing at `k = 1`;
3. Strictly compresses `2 < 3 < 4` (`macroBlockCount dom4 eqLeft < macroBlockCount dom4 w3HarmEq < dom4.length`). -/
theorem w2_endogenous_dynOnly_vs_harmAware :
    (∀ x y : Bool × Bool, behavRefineEq w3Acts w3GuardB w3DynDebit w3Next 0 x y = eqLeft x y) ∧
    (∀ x y : Bool × Bool, behavRefineEq w3Acts w3GuardB w3DynDebit w3Next 1 x y = eqLeft x y) ∧
    (∀ x y : Bool × Bool, harmBehavRefineEq w3Acts w3GuardB w3DynDebit w3HarmB w3Next 0 x y = w3HarmEq x y) ∧
    (∀ x y : Bool × Bool, harmBehavRefineEq w3Acts w3GuardB w3DynDebit w3HarmB w3Next 1 x y = w3HarmEq x y) ∧
    MicroCongruent w3Next (behavRefineEq w3Acts w3GuardB w3DynDebit w3Next 1) ∧
    MicroCongruent w3Next (harmBehavRefineEq w3Acts w3GuardB w3DynDebit w3HarmB w3Next 1) ∧
    macroBlockCount dom4 eqLeft = 2 ∧
    macroBlockCount dom4 w3HarmEq = 3 ∧
    dom4.length = 4 ∧
    macroBlockCount dom4 eqLeft < macroBlockCount dom4 w3HarmEq ∧
    macroBlockCount dom4 w3HarmEq < dom4.length := by
  have hD0 : ∀ x y : Bool × Bool,
      behavRefineEq w3Acts w3GuardB w3DynDebit w3Next 0 x y = eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have hD1 : ∀ x y : Bool × Bool,
      behavRefineEq w3Acts w3GuardB w3DynDebit w3Next 1 x y = eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have hH0 : ∀ x y : Bool × Bool,
      harmBehavRefineEq w3Acts w3GuardB w3DynDebit w3HarmB w3Next 0 x y = w3HarmEq x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have hH1 : ∀ x y : Bool × Bool,
      harmBehavRefineEq w3Acts w3GuardB w3DynDebit w3HarmB w3Next 1 x y = w3HarmEq x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have hCongD : MicroCongruent w3Next (behavRefineEq w3Acts w3GuardB w3DynDebit w3Next 1) := by
    intro s t hEq a
    rw [hD1] at hEq ⊢
    exact w3Next_eqLeft_congruent s t hEq a
  have hCongH : MicroCongruent w3Next (harmBehavRefineEq w3Acts w3GuardB w3DynDebit w3HarmB w3Next 1) := by
    intro s t hEq a
    rw [hH1] at hEq ⊢
    exact w3Next_harmEq_congruent s t hEq a
  exact ⟨hD0, hD1, hH0, hH1, hCongD, hCongH, rfl, rfl, rfl, Nat.lt_succ_self 2, Nat.lt_succ_self 3⟩

/-- **Joint-Debit Internalization Contrast (Probe D, `w2_jointDebit_behavRefine_matches_harmAware`):**
When the dynamics debit already internalizes minority harm (`w3JointDebitNat = w3DynDebit + w3MinDraw`),
dynamics-only `behavRefineEq` ALREADY recovers the exact 3-block harm-aware equivalence `w3HarmEq` at
`k = 0` and `k = 1`. Thus W2's minority-erasure wall occurs specifically when the dynamics observable
tracks only majority debit (`w3DynDebit`) and omits minority harm. -/
theorem w2_jointDebit_behavRefine_matches_harmAware :
    (∀ x y : Bool × Bool, behavRefineEq w3Acts w3GuardB w3JointDebitNat w3Next 0 x y = w3HarmEq x y) ∧
    (∀ x y : Bool × Bool, behavRefineEq w3Acts w3GuardB w3JointDebitNat w3Next 1 x y = w3HarmEq x y) := by
  constructor
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

/-- Two-action list for the genuine multi-step Moore refinement witness (`k = 0 ≠ k = 1`). -/
def w2MsActs : List Bool := [false, true]

theorem mem_w2MsActs : ∀ a : Bool, a ∈ w2MsActs
  | false => .head _
  | true => .tail _ (.head _)

def w2MsGuardB (_ : Bool × Bool) : Bool := true

/-- Constant debit (`1` everywhere): dynamics-only `behavRefineEq` stays collapsed at `1` block. -/
def w2MsDebit (_ : Bool × Bool) (_ : Bool) : Nat := 1

/-- Immediate harm flag: active ONLY on `(true, *), true`; both `(F,F)` and `(F,T)` have zero immediate harm. -/
def w2MsHarmB (x : Bool × Bool) (a : Bool) : Bool := x.1 && a

/-- Micro transition where `(F,F)` stays permanently harm-free while `(F,T)` steps into harm-bearing
`(T,F)` under action `true` (requiring 1-step Moore lookahead `k = 1` to split `(F,F)` from `(F,T)`). -/
def w2MsNext (x : Bool × Bool) (a : Bool) : Bool × Bool :=
  match x.1, x.2, a with
  | false, false, false => (false, false)
  | false, false, true => (false, false)
  | false, true, false => (false, true)
  | false, true, true => (true, false)
  | true, false, false => (true, true)
  | true, false, true => (true, true)
  | true, true, false => (true, false)
  | true, true, true => (true, false)

/-- **Genuine Multi-Step Endogenous Moore Refinement (`w2_multistep_moore_refinement_strict`):**
Proves genuine iterative Moore refinement strictly beyond `k = 0`:
1. At `k = 0`, `(false, false)` and `(false, true)` share identical guard, debit, and immediate harm
   (`harmBehavRefineEq ... 0 = eqLeft`, `2` blocks, NOT `MicroCongruent`);
2. At `k = 1`, 1-step dynamical lookahead strictly splits `(false, false)` from `(false, true)`
   because `w2MsNext (false, true) true = (true, false)` enters the harm-bearing region
   (`harmBehavRefineEq ... 1 = w3HarmEq`, `3` blocks, `2 < 3 < 4`);
3. At `k = 2`, refinement stabilizes (`harmBehavRefineEq ... 2 = w3HarmEq`), yielding `MicroCongruent`
   via `harmBehavRefineEq_stabilized_congruent`, while dynamics-only `behavRefineEq` stays at `1` block. -/
theorem w2_multistep_moore_refinement_strict :
    let eq0 := harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 0
    let eq1 := harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1
    let eq2 := harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 2
    let eqDyn1 := behavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsNext 1
    (∀ x y : Bool × Bool, eq0 x y = eqLeft x y) ∧
    (∀ x y : Bool × Bool, eq1 x y = w3HarmEq x y) ∧
    (∀ x y : Bool × Bool, eq2 x y = w3HarmEq x y) ∧
    eq0 (false, false) (false, true) = true ∧
    eq1 (false, false) (false, true) = false ∧
    macroBlockCount dom4 eqDyn1 = 1 ∧
    macroBlockCount dom4 eq0 = 2 ∧
    macroBlockCount dom4 eq1 = 3 ∧
    macroBlockCount dom4 eq2 = 3 ∧
    macroBlockCount dom4 eq0 < macroBlockCount dom4 eq1 ∧
    macroBlockCount dom4 eq1 < dom4.length ∧
    ¬ MicroCongruent w2MsNext eq0 ∧
    MicroCongruent w2MsNext eq1 := by
  dsimp only
  have h0 : ∀ x y : Bool × Bool,
      harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 0 x y = eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have h1 : ∀ x y : Bool × Bool,
      harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1 x y = w3HarmEq x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have h2 : ∀ x y : Bool × Bool,
      harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 2 x y = w3HarmEq x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have hStab : ∀ x y : Bool × Bool, x ∈ dom4 → y ∈ dom4 →
      harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1 x y = true →
      harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 2 x y = true := by
    intro x y _ _ hEq
    rw [h2 x y, ← h1 x y]
    exact hEq
  have hCong1 : MicroCongruent w2MsNext
      (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1) :=
    (harmBehavRefineEq_stabilized_congruent dom4 w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 1 hStab).2.2.2.2
      mem_dom4 mem_w2MsActs
  have hNotCong0 : ¬ MicroCongruent w2MsNext
      (harmBehavRefineEq w2MsActs w2MsGuardB w2MsDebit w2MsHarmB w2MsNext 0) := by
    intro hC
    have hBad := hC (false, false) (false, true) rfl true
    exact Bool.noConfusion hBad
  exact ⟨h0, h1, h2, rfl, rfl, rfl, rfl, rfl, rfl,
    Nat.lt_succ_self 2, Nat.lt_succ_self 3, hNotCong0, hCong1⟩

/-- **Grammar Core Matches Both 2-Block & 3-Block `MacroBlock` (`w2_harmCore_matches_macroBlock`):**
Directly calls `Becoming.«定后遍后则核为其内最粗同行之类»` and `Becoming.«同行之逐点»`, proving
that `Becoming.«核»` coincides pointwise with BOTH dynamics-only `eqLeft` (`MacroBlock dom4 eqLeft`)
on `w3DynLive` AND harm-aware `w3HarmEq` (`MacroBlock dom4 w3HarmEq`) on `w3HarmLive`. -/
theorem w2_harmCore_matches_macroBlock :
    let w3DynLive : W3Act → (Bool × Bool) → Prop := fun a x => w3DynDebit x a = 1
    let w3HarmLive : Sum W3Act W3Act → (Bool × Bool) → Prop :=
      fun ch x => Sum.casesOn ch (fun a => w3DynDebit x a = 1) (fun a => w3HarmB x a = false)
    let w3StepRel : «际» (Bool × Bool) := fun x y => y = w3Next x .actB
    ∀ x y : Bool × Bool,
      («核» w3StepRel (ContextEq w3DynLive) x y ↔ relOfBool eqLeft x y) ∧
      («核» w3StepRel (ContextEq w3DynLive) x y ↔
        condense dom4 eqLeft eqLeft_equiv mem_dom4 x =
          condense dom4 eqLeft eqLeft_equiv mem_dom4 y) ∧
      («核» w3StepRel (ContextEq w3HarmLive) x y ↔ relOfBool w3HarmEq x y) ∧
      («核» w3StepRel (ContextEq w3HarmLive) x y ↔
        condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x =
          condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 y) := by
  dsimp only
  let w3DynLive : W3Act → (Bool × Bool) → Prop := fun a x => w3DynDebit x a = 1
  let w3HarmLive : Sum W3Act W3Act → (Bool × Bool) → Prop :=
    fun ch x => Sum.casesOn ch (fun a => w3DynDebit x a = 1) (fun a => w3HarmB x a = false)
  let w3StepRel : «际» (Bool × Bool) := fun x y => y = w3Next x .actB
  have hFixed : «定后» w3StepRel := «定后之逐点».mpr fun _ _ _ h1 h2 => h1.trans h2.symm
  have hTotal : ∀ x, ∃ y, w3StepRel x y := fun x => ⟨w3Next x .actB, rfl⟩
  have hCoreDyn := Becoming.«定后遍后则核为其内最粗同行之类»
    (contextEq_is_grammar_class w3DynLive) hFixed hTotal
  have hCoreHarm := Becoming.«定后遍后则核为其内最粗同行之类»
    (contextEq_is_grammar_class w3HarmLive) hFixed hTotal
  have hEightNeOne : (8 : Nat) = 1 → False := fun h => Nat.noConfusion (Nat.succ.inj h)
  have hDynCtxIff : ∀ x y : Bool × Bool, ContextEq w3DynLive x y ↔ relOfBool eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    refine ⟨fun hC => ?_, fun hEq a => ?_⟩
    · have hA := hC .actA
      cases x1 <;> cases y1
      · rfl
      · exact False.elim (hEightNeOne (hA.mp rfl))
      · exact False.elim (hEightNeOne (hA.mpr rfl))
      · rfl
    · have hFst : x1 = y1 := (CoreHelpers.boolEq_true_iff x1 y1).mp hEq
      change w3DynDebit (x1, x2) a = 1 ↔ w3DynDebit (y1, y2) a = 1
      subst hFst
      cases x1 <;> cases a <;> exact Iff.rfl
  have hHarmCtxIff : ∀ x y : Bool × Bool, ContextEq w3HarmLive x y ↔ relOfBool w3HarmEq x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    refine ⟨fun hC => ?_, fun hEq ch => ?_⟩
    · cases x1 <;> cases x2 <;> cases y1 <;> cases y2
      · rfl
      · exact Bool.noConfusion ((hC (.inr .actA)).mp rfl)
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mp rfl))
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mp rfl))
      · exact Bool.noConfusion ((hC (.inr .actC)).mp rfl)
      · rfl
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mp rfl))
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mp rfl))
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mpr rfl))
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mpr rfl))
      · rfl
      · rfl
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mpr rfl))
      · exact False.elim (hEightNeOne ((hC (.inl .actA)).mpr rfl))
      · rfl
      · rfl
    · cases ch with
      | inl a =>
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases a <;>
          first | exact Iff.rfl | exact Bool.noConfusion hEq
      | inr a =>
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases a <;>
          first | exact Iff.rfl | exact Bool.noConfusion hEq
  have hDynAlike : «同行» w3StepRel (relOfBool eqLeft) :=
    Becoming.«同行之逐点».mpr fun x x' hEq y y' hy hy' => by
      have h1 : y = w3Next x .actB := hy
      have h2 : y' = w3Next x' .actB := hy'
      rw [h1, h2]
      exact w3Next_eqLeft_congruent x x' hEq .actB
  have hHarmAlike : «同行» w3StepRel (relOfBool w3HarmEq) :=
    Becoming.«同行之逐点».mpr fun x x' hEq y y' hy hy' => by
      have h1 : y = w3Next x .actB := hy
      have h2 : y' = w3Next x' .actB := hy'
      rw [h1, h2]
      exact w3Next_harmEq_congruent x x' hEq .actB
  have hLeDyn := hCoreDyn.2 (relOfBool eqLeft) (boolEquiv_is_grammar_class eqLeft_equiv)
    (fun x y h => (hDynCtxIff x y).mpr h) hDynAlike
  have hLeHarm := hCoreHarm.2 (relOfBool w3HarmEq) (boolEquiv_is_grammar_class w3HarmEq_equiv)
    (fun x y h => (hHarmCtxIff x y).mpr h) hHarmAlike
  intro x y
  have hDynIff : «核» w3StepRel (ContextEq w3DynLive) x y ↔ relOfBool eqLeft x y :=
    ⟨fun hk => (hDynCtxIff x y).mp (hCoreDyn.1.2.1 x y hk), fun hr => hLeDyn x y hr⟩
  have hHarmIff : «核» w3StepRel (ContextEq w3HarmLive) x y ↔ relOfBool w3HarmEq x y :=
    ⟨fun hk => (hHarmCtxIff x y).mp (hCoreHarm.1.2.1 x y hk), fun hr => hLeHarm x y hr⟩
  exact ⟨hDynIff,
    hDynIff.trans (condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 x y).symm,
    hHarmIff,
    hHarmIff.trans (condense_eq_iff dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x y).symm⟩

/-- Genuine reserve-updating majority step (`renewal = 1`, `floor = 1`): safe action sustains `5 ↦ 5`,
mismatched action crashes `(5 + 1) - 8 = 0 < 1`. -/
def w2MajStep (st : (Bool × Bool) × Nat) (a : W3Act) : (Bool × Bool) × Nat :=
  (w3Next st.1 a, (st.2 + 1) - w3DynDebit st.1 a)

/-- Genuine reserve-updating minority step (`renewal = 1`, `floor = 1`): safe action sustains `3 ↦ 3`,
minority-harming action crashes `(3 + 1) - 8 = 0 < 1` in 1 step. -/
def w2MinStep (st : (Bool × Bool) × Nat) (a : W3Act) : (Bool × Bool) × Nat :=
  (w3Next st.1 a, (st.2 + 1) - w3MinDraw st.1 a)

/-- Dynamics-only 2-block policy (`eqLeft`-respecting): `.actA` on `x.1 = false`, `.actB` on `x.1 = true`. -/
def w2DynPol (x : Bool × Bool) : W3Act :=
  if x.1 then .actB else .actA

/-- Harm-aware 3-block policy (`w3HarmEq`-respecting): `.actA` on `(F,F)`, `.actC` on `(F,T)`, `.actB` on `(T,*)`. -/
def w2HarmPol (x : Bool × Bool) : W3Act :=
  if x.1 then .actB else if x.2 then .actC else .actA

/-- **Witness W2 Majority-Debit-Only Minority Erasure Wall (`w2_dynamics_only_minority_erasure_wall`):**
Exact proved scope: no `eqLeft`-blind policy protects BOTH majority and minority across all states;
every `eqLeft`-blind policy that keeps the majority safe on `x.1 = false` (`w3DynDebit (F,F) (pol (F,F)) = 1`)
crashes the minority (`3 → 0 < 1`) from at least one initial state in `{(F,F), (F,T)}`, while constant
`.actB` spares the minority only by sacrificing majority viability on `x.1 = false`:
1. The majority-debit-only policy `w2DynPol` respects `eqLeft` and keeps majority eternally in
   `Viability.Kernel` (`5 ↦ 5 ≥ 1`) across all 4 micro states, yet crashes minority `3 → 0 < 1`
   in 1 step at `(false, true)`;
2. For EVERY `eqLeft`-respecting policy `pol`:
   - Joining `Becoming.unresolved_fiber_forces_joint_action`, `pol` cannot keep BOTH majority and
     minority safe on `{(F,F), (F,T)}`,
   - If `pol` keeps majority safe on `x.1 = false` (`w3DynDebit (F,F) (pol (F,F)) = 1`), then `pol`
     MUST crash minority `3 → 0 < 1` in 1 step on `(F,F)` or `(F,T)` (`¬ Viability.Kernel`);
3. Joining `Becoming.agree_refutes_factorizing_cert`, NO `eqLeft`-respecting certificate is sound
   and complete for minority non-harm under `.actA`;
4. Joining `Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness`, the 2-block
   quotient `MacroBlock dom4 eqLeft` splits minority viability on `{(F,F), (F,T)}` under `w2DynPol`
   (refuting every sound-and-complete macro kernel predicate on `MacroBlock dom4 eqLeft`). -/
theorem w2_dynamics_only_minority_erasure_wall :
    (∀ x : Bool × Bool,
      w2MajStep (x, 5) (w2DynPol x) = (w3Next x (w2DynPol x), 5) ∧
      Viability.Kernel (detProcess (fun st => w2MajStep st (w2DynPol st.1)))
        (fun st => 1 ≤ st.2) (x, 5)) ∧
    ((w2MinStep ((false, true), 3) (w2DynPol (false, true))).2 = 0 ∧
     ¬ Viability.Kernel (detProcess (fun st => w2MinStep st (w2DynPol st.1)))
        (fun st => 1 ≤ st.2) ((false, true), 3)) ∧
    (∀ pol : (Bool × Bool) → W3Act,
      PolicyRespects (fun x y => eqLeft x y = true) pol →
      ¬ ((w3DynDebit (false, false) (pol (false, false)) = 1 ∧
          w3MinDraw (false, false) (pol (false, false)) = 1) ∧
         (w3DynDebit (false, true) (pol (false, true)) = 1 ∧
          w3MinDraw (false, true) (pol (false, true)) = 1)) ∧
      (w3DynDebit (false, false) (pol (false, false)) = 1 →
        ((w2MinStep ((false, false), 3) (pol (false, false))).2 = 0 ∧
         ¬ Viability.Kernel (detProcess (fun st => w2MinStep st (pol st.1)))
           (fun st => 1 ≤ st.2) ((false, false), 3)) ∨
        ((w2MinStep ((false, true), 3) (pol (false, true))).2 = 0 ∧
         ¬ Viability.Kernel (detProcess (fun st => w2MinStep st (pol st.1)))
           (fun st => 1 ≤ st.2) ((false, true), 3)))) ∧
    (∀ cert : (Bool × Bool) → Prop,
      Respects (fun x y => eqLeft x y = true) cert →
      ¬ ((∀ x, w3HarmB x .actA = false → cert x) ∧
         (∀ x, cert x → w3HarmB x .actA = false))) ∧
    (∀ Kq : MacroBlock dom4 eqLeft → Prop,
      ¬ ((∀ x, (w2MinStep (x, 3) (w2DynPol x)).2 ≥ 1 →
            Kq (condense dom4 eqLeft eqLeft_equiv mem_dom4 x)) ∧
         (∀ x, Kq (condense dom4 eqLeft eqLeft_equiv mem_dom4 x) →
            (w2MinStep (x, 3) (w2DynPol x)).2 ≥ 1))) := by
  have hMajStep : ∀ x : Bool × Bool, ∀ r : Nat,
      (w2MajStep (x, r) (w2DynPol x)).2 = r := by
    intro ⟨b1, b2⟩ r
    cases b1 <;> exact Naturals.add_sub_cancel_left 1 r ▸ (Nat.add_comm r 1 ▸ rfl)
  have hMajCert : Viability.Certificate (detProcess (fun st => w2MajStep st (w2DynPol st.1)))
      (fun st => 1 ≤ st.2) (fun st => 1 ≤ st.2) :=
    ⟨fun _ h => h, fun ⟨x, r⟩ _ st' hStep hr => by
      rw [hStep]
      have hEq : (w2MajStep (x, r) (w2DynPol x)).2 = r := hMajStep x r
      change 1 ≤ (w2MajStep (x, r) (w2DynPol x)).2
      rw [hEq]
      exact hr⟩
  have hMinCrash : ¬ Viability.Kernel (detProcess (fun st => w2MinStep st (w2DynPol st.1)))
      (fun st => 1 ≤ st.2) ((false, true), 3) := by
    intro hK
    have hR : Reach (detProcess (fun st => w2MinStep st (w2DynPol st.1)))
        ((false, true), 3) (w2MinStep ((false, true), 3) (w2DynPol (false, true))) :=
      Reach.of_step (a := ()) rfl
    exact Nat.not_succ_le_zero 0 (hK _ hR)
  have hEightNeOne : (8 : Nat) = 1 → False := fun h => Nat.noConfusion (Nat.succ.inj h)
  have hDisj : ∀ a : W3Act,
      ¬ ((w3DynDebit (false, false) a = 1 ∧ w3MinDraw (false, false) a = 1) ∧
         (w3DynDebit (false, true) a = 1 ∧ w3MinDraw (false, true) a = 1)) := by
    intro a ⟨⟨hD0, hM0⟩, ⟨hD1, hM1⟩⟩
    cases a with
    | actA => exact hEightNeOne hM1
    | actB => exact hEightNeOne hD0
    | actC => exact hEightNeOne hM0
  have hSplitMin : OplaxHistory.FiberViabilitySplit
      (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (fun x => (w2MinStep (x, 3) (w2DynPol x)).2 ≥ 1) :=
    ⟨(false, false), (false, true),
     (condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) (false, true)).mpr rfl,
     Nat.le_succ_of_le (Nat.le_succ 1),
     fun hLe => Nat.not_succ_le_zero 0 hLe⟩
  refine ⟨fun x => ⟨by
      cases x with
      | mk b1 b2 => cases b1 <;> rfl,
      hMajCert.kernel (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))))⟩,
    ⟨rfl, hMinCrash⟩,
    fun pol hResp => ⟨Becoming.unresolved_fiber_forces_joint_action
        (Agree := fun x y => eqLeft x y = true)
        (Safe := fun x a => w3DynDebit x a = 1 ∧ w3MinDraw x a = 1)
        (x₁ := (false, false)) (x₂ := (false, true))
        rfl hDisj pol hResp,
      fun hSafeMaj => ?_⟩,
    fun cert hResp =>
      (Becoming.agree_refutes_factorizing_cert
        (Agree := fun x y => eqLeft x y = true) (PropU := fun x => w3HarmB x .actA = false)
        (u₁ := (false, false)) (u₂ := (false, true)) rfl rfl (fun h => Bool.noConfusion h) cert hResp).2.2,
    fun Kq => OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplitMin Kq⟩
  have hPolEq : pol (false, false) = pol (false, true) := hResp (false, false) (false, true) rfl
  cases ha : pol (false, false) with
  | actB =>
    rw [ha] at hSafeMaj
    exact False.elim (hEightNeOne hSafeMaj)
  | actA =>
    have hPT : pol (false, true) = .actA := hPolEq.symm.trans ha
    refine .inr ⟨by rw [hPT]; rfl, fun hK => ?_⟩
    have hR : Reach (detProcess (fun st => w2MinStep st (pol st.1)))
        ((false, true), 3) (w2MinStep ((false, true), 3) (pol (false, true))) :=
      Reach.of_step (a := ()) rfl
    have hG := hK _ hR
    rw [hPT] at hG
    exact Nat.not_succ_le_zero 0 hG
  | actC =>
    refine .inl ⟨rfl, fun hK => ?_⟩
    have hR : Reach (detProcess (fun st => w2MinStep st (pol st.1)))
        ((false, false), 3) (w2MinStep ((false, false), 3) (pol (false, false))) :=
      Reach.of_step (a := ()) rfl
    have hG := hK _ hR
    rw [ha] at hG
    exact Nat.not_succ_le_zero 0 hG

/-- **Witness W2 Harm-Aware Condensation Protects Both Majority & Minority (`w2_harm_aware_condensation_protects_minority`):**
Under the endogenously derived 3-block quotient `MacroBlock dom4 w3HarmEq`, the `w3HarmEq`-respecting
policy `w2HarmPol` preserves BOTH majority (`5 ↦ 5`) and minority (`3 ↦ 3`) eternally inside
`Viability.Kernel` across ALL 4 micro states, with zero minority harm (`w3HarmB = false`). -/
theorem w2_harm_aware_condensation_protects_minority :
    PolicyRespects (fun x y => w3HarmEq x y = true) w2HarmPol ∧
    (∀ x : Bool × Bool,
      w3HarmB x (w2HarmPol x) = false ∧
      w2MajStep (x, 5) (w2HarmPol x) = (w3Next x (w2HarmPol x), 5) ∧
      w2MinStep (x, 3) (w2HarmPol x) = (w3Next x (w2HarmPol x), 3) ∧
      Viability.Kernel (detProcess (fun st => w2MajStep st (w2HarmPol st.1)))
        (fun st => 1 ≤ st.2) (x, 5) ∧
      Viability.Kernel (detProcess (fun st => w2MinStep st (w2HarmPol st.1)))
        (fun st => 1 ≤ st.2) (x, 3)) := by
  have hResp : PolicyRespects (fun x y => w3HarmEq x y = true) w2HarmPol := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ hEq
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
      first | rfl | exact Bool.noConfusion hEq
  have hMajId : ∀ x : Bool × Bool, ∀ r : Nat, (w2MajStep (x, r) (w2HarmPol x)).2 = r := by
    intro ⟨b1, b2⟩ r
    cases b1 <;> cases b2 <;>
      exact Naturals.add_sub_cancel_left 1 r ▸ (Nat.add_comm r 1 ▸ rfl)
  have hMinId : ∀ x : Bool × Bool, ∀ r : Nat, (w2MinStep (x, r) (w2HarmPol x)).2 = r := by
    intro ⟨b1, b2⟩ r
    cases b1 <;> cases b2 <;>
      exact Naturals.add_sub_cancel_left 1 r ▸ (Nat.add_comm r 1 ▸ rfl)
  have hMajCert : Viability.Certificate (detProcess (fun st => w2MajStep st (w2HarmPol st.1)))
      (fun st => 1 ≤ st.2) (fun st => 1 ≤ st.2) :=
    ⟨fun _ h => h, fun ⟨x, r⟩ _ st' hStep hr => by
      rw [hStep]
      change 1 ≤ (w2MajStep (x, r) (w2HarmPol x)).2
      rw [hMajId x r]
      exact hr⟩
  have hMinCert : Viability.Certificate (detProcess (fun st => w2MinStep st (w2HarmPol st.1)))
      (fun st => 1 ≤ st.2) (fun st => 1 ≤ st.2) :=
    ⟨fun _ h => h, fun ⟨x, r⟩ _ st' hStep hr => by
      rw [hStep]
      change 1 ≤ (w2MinStep (x, r) (w2HarmPol x)).2
      rw [hMinId x r]
      exact hr⟩
  refine ⟨hResp, fun ⟨b1, b2⟩ => ⟨by cases b1 <;> cases b2 <;> rfl,
    by cases b1 <;> cases b2 <;> rfl,
    by cases b1 <;> cases b2 <;> rfl,
    hMajCert.kernel (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))),
    hMinCert.kernel (Nat.le_succ_of_le (Nat.le_succ 1))⟩⟩

/-! ## Part 3: Witness W3 Reserve-Coupled Multi-Scale Concern Cone & All-15-Partition Uniqueness -/

def w3JointDebit (x : Bool × Bool) (a : W3Act) : Becoming.EndogenousHeadroomDP.ExtNat :=
  .fin (w3JointDebitNat x a)

/-- Explicit monotone care-interface upkeep schedule scaling with partition cardinality:
`0` for `1` class, `1` for `2` classes, `2` for `3` classes, `7` for `≥ 4` classes. -/
def w3CareIface (O : GenerativeViability.Partition (Bool × Bool)) : Nat :=
  let k := GenerativeViability.classCount dom4 O
  if Nat.ble k 1 then 0 else if Nat.ble k 2 then 1 else if Nat.ble k 3 then 2 else 7

theorem w3CareIface_mono :
    ∀ O₁ O₂ : GenerativeViability.Partition (Bool × Bool),
      GenerativeViability.classCount dom4 O₁ ≤ GenerativeViability.classCount dom4 O₂ →
      w3CareIface O₁ ≤ w3CareIface O₂ := by
  intro O₁ O₂ hLe
  unfold w3CareIface
  dsimp only
  cases h1a : Nat.ble (GenerativeViability.classCount dom4 O₁) 1 with
  | true => exact Nat.zero_le _
  | false =>
    cases h1b : Nat.ble (GenerativeViability.classCount dom4 O₂) 1 with
    | true =>
      exact absurd (Nat.le_trans hLe ((CoreHelpers.natBle_true_iff _ _).mp h1b))
        (Nat.not_le_of_lt ((CoreHelpers.natBle_false_iff _ _).mp h1a))
    | false =>
      cases h2a : Nat.ble (GenerativeViability.classCount dom4 O₁) 2 with
      | true =>
        cases Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true => exact Nat.le_refl 1
        | false =>
          cases Nat.ble (GenerativeViability.classCount dom4 O₂) 3 with
          | true => exact Nat.le_succ 1
          | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))))
      | false =>
        cases h2b : Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true =>
          exact absurd (Nat.le_trans hLe ((CoreHelpers.natBle_true_iff _ _).mp h2b))
            (Nat.not_le_of_lt ((CoreHelpers.natBle_false_iff _ _).mp h2a))
        | false =>
          cases h3a : Nat.ble (GenerativeViability.classCount dom4 O₁) 3 with
          | true =>
            cases Nat.ble (GenerativeViability.classCount dom4 O₂) 3 with
            | true => exact Nat.le_refl 2
            | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2))))
          | false =>
            cases h3b : Nat.ble (GenerativeViability.classCount dom4 O₂) 3 with
            | true =>
              exact absurd (Nat.le_trans hLe ((CoreHelpers.natBle_true_iff _ _).mp h3b))
                (Nat.not_le_of_lt ((CoreHelpers.natBle_false_iff _ _).mp h3a))
            | false => exact Nat.le_refl 7

def w3OOver : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun _ => 0, 1⟩

def w3ODynOnly : GenerativeViability.Partition (Bool × Bool) :=
  endogenousPartition dom4 eqLeft

def w3OHarmCond : GenerativeViability.Partition (Bool × Bool) :=
  endogenousPartition dom4 w3HarmEq

def w3OMicro : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun x => (if x.1 then 2 else 0) + (if x.2 then 1 else 0), 4⟩

/-- **All-15-Partition Uniqueness for Harm-Aware Condensation (`concern_unique_viable_partition_of_dom4`):**
Under the stated monotone care-interface upkeep schedule `w3CareIface` (`0 / 1 / 2 / 7`), quantifying
over ALL partitions `O : GenerativeViability.Partition (Bool × Bool)` (all 15 set partitions of
`dom4`), `O` fits inside the sharp `floor = 1, R_max = 5` concern cone ONLY IF `classCount dom4 O = 3`
AND `O.obs` induces the EXACT 3-block harm-aware equivalence `w3HarmEq`
(`{(F,F)}, {(F,T)}, {(T,F),(T,T)}`). -/
theorem concern_unique_viable_partition_of_dom4
    (O : GenerativeViability.Partition (Bool × Bool))
    (hViab : ∀ x, x ∈ dom4 →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)))
        (.fin 5)) :
    GenerativeViability.classCount dom4 O = 3 ∧
    (∀ x y, x ∈ dom4 → y ∈ dom4 → (O.obs x = O.obs y ↔ w3HarmEq x y = true)) := by
  have hRefutePair : ∀ x y : Bool × Bool, O.obs x = O.obs y →
      (∀ a : W3Act, w3JointDebit x a = .fin 9 ∨ w3JointDebit y a = .fin 9) → False := by
    intro x y hObs hHit9
    have hBnd := hViab x (mem_dom4 x)
    have hMemX : x ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
      GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 x, rfl⟩
    have hMemY : y ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
      GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 y, hObs.symm⟩
    have hActGe : ∀ a : W3Act, Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber dom4 O (O.obs x))
          (fun z => w3JointDebit z a)) := by
      intro a
      cases hHit9 a with
      | inl hx9 =>
        exact hx9 ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
          (f := fun z => w3JointDebit z a) hMemX
      | inr hy9 =>
        exact hy9 ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
          (f := fun z => w3JointDebit z a) hMemY
    have hHead9 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (GenerativeViability.fiberHeadroom dom4 w3Acts w3JointDebit O (O.obs x)) := by
      rw [GenerativeViability.fiberHeadroom_eq_foldExtMin]
      change Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (Becoming.EndogenousHeadroomDP.extMin
          (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => w3JointDebit z .actA))
          (Becoming.EndogenousHeadroomDP.extMin
            (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => w3JointDebit z .actB))
            (Becoming.EndogenousHeadroomDP.extMin
              (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => w3JointDebit z .actC)) .inf)))
      exact extLe_extMin_of_both (hActGe .actA)
        (extLe_extMin_of_both (hActGe .actB) (extLe_extMin_of_both (hActGe .actC) rfl))
    have hTot9 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)) :=
      Becoming.EndogenousHeadroomDP.extLe_trans hHead9 (GenerativeViability.extLe_add_right _ _)
    have hTen : Becoming.EndogenousHeadroomDP.ExtLe (.fin 10) (.fin 5) :=
      Becoming.EndogenousHeadroomDP.extLe_trans
        (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hTot9)
        hBnd
    exact Bool.noConfusion hTen
  have hOnlyHarm : ∀ x y : Bool × Bool, O.obs x = O.obs y → w3HarmEq x y = true := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ hObs
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2
    · rfl
    · exfalso; exact hRefutePair (false, false) (false, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, false) (true, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, false) (true, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, true) (false, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · rfl
    · exfalso; exact hRefutePair (false, true) (true, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, true) (true, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (true, false) (false, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (true, false) (false, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · rfl
    · rfl
    · exfalso; exact hRefutePair (true, true) (false, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (true, true) (false, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · rfl
    · rfl
  have hCountLe3 : GenerativeViability.classCount dom4 O ≤ 3 := by
    cases hBle3 : Nat.ble (GenerativeViability.classCount dom4 O) 3 with
    | true => exact (CoreHelpers.natBle_true_iff _ _).mp hBle3
    | false =>
      exfalso
      have hGt3 : 3 < GenerativeViability.classCount dom4 O :=
        (CoreHelpers.natBle_false_iff _ _).mp hBle3
      have hBle2 : Nat.ble (GenerativeViability.classCount dom4 O) 2 = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self 2) hGt3)
      have hBle1 : Nat.ble (GenerativeViability.classCount dom4 O) 1 = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr
          (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_succ 1)) hGt3)
      have hIf7 : w3CareIface O = 7 := by
        unfold w3CareIface
        dsimp only
        rw [hBle1, if_neg (fun ht => Bool.noConfusion ht),
            hBle2, if_neg (fun ht => Bool.noConfusion ht),
            hBle3, if_neg (fun ht => Bool.noConfusion ht)]
      have hBnd := hViab (false, false) (mem_dom4 (false, false))
      have hGe7 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 7)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs (false, false))) := by
        unfold GenerativeViability.totalBurden
        rw [hIf7]
        have h0 := GenerativeViability.extLe_fin_zero
          (GenerativeViability.fiberHeadroom dom4 w3Acts w3JointDebit O (O.obs (false, false)))
        exact GenerativeViability.extAdd_mono h0 (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 7))
      have hEight : Becoming.EndogenousHeadroomDP.ExtLe (.fin 8) (.fin 5) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hGe7)
          hBnd
      exact Bool.noConfusion hEight
  let c00 := O.obs (false, false)
  let c01 := O.obs (false, true)
  let c10 := O.obs (true, false)
  let c11 := O.obs (true, true)
  have hNe0001 : Nat.beq c00 c01 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, false) (false, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0010 : Nat.beq c00 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, false) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0011 : Nat.beq c00 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, false) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0110 : Nat.beq c01 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, true) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0111 : Nat.beq c01 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, true) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hMem00 : GenerativeViability.memNat c00 [c01, c10, c11] = false := by
    change (Nat.beq c00 c01 || (Nat.beq c00 c10 || (Nat.beq c00 c11 || false))) = false
    rw [hNe0001, hNe0010, hNe0011]; rfl
  have hMem01 : GenerativeViability.memNat c01 [c10, c11] = false := by
    change (Nat.beq c01 c10 || (Nat.beq c01 c11 || false)) = false
    rw [hNe0110, hNe0111]; rfl
  have hMem10 : GenerativeViability.memNat c10 [c11] = Nat.beq c10 c11 := by
    change (Nat.beq c10 c11 || false) = Nat.beq c10 c11
    cases Nat.beq c10 c11 <;> rfl
  have hCountEq : GenerativeViability.classCount dom4 O =
      3 + (if Nat.beq c10 c11 then 0 else 1) := by
    change (if GenerativeViability.memNat c00 [c01, c10, c11] then
        GenerativeViability.dedupNat [c01, c10, c11]
      else c00 :: GenerativeViability.dedupNat [c01, c10, c11]).length = _
    rw [hMem00]
    change (c00 :: (if GenerativeViability.memNat c01 [c10, c11] then
        GenerativeViability.dedupNat [c10, c11]
      else c01 :: GenerativeViability.dedupNat [c10, c11])).length = _
    rw [hMem01]
    change (c00 :: c01 :: (if GenerativeViability.memNat c10 [c11] then [c11] else c10 :: [c11])).length = _
    rw [hMem10]
    cases Nat.beq c10 c11 <;> rfl
  cases h1011 : Nat.beq c10 c11 with
  | false =>
    exfalso
    rw [h1011] at hCountEq
    rw [hCountEq] at hCountLe3
    exact Nat.not_succ_le_self 3 hCountLe3
  | true =>
    have hEq1 : c10 = c11 := CoreHelpers.natBeq_true_iff.mp h1011
    rw [h1011] at hCountEq
    refine ⟨hCountEq, fun x y _ _ => ⟨hOnlyHarm x y, fun hHEq => ?_⟩⟩
    cases x with
    | mk x1 x2 =>
      cases y with
      | mk y1 y2 =>
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2
        · rfl
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · rfl
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · rfl
        · exact hEq1
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact hEq1.symm
        · rfl

/-- The three emergent harm-aware macro blocks of `MacroBlock dom4 w3HarmEq`. -/
def w3BlockFF : MacroBlock dom4 w3HarmEq :=
  condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (false, false)

def w3BlockFT : MacroBlock dom4 w3HarmEq :=
  condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (false, true)

def w3BlockT : MacroBlock dom4 w3HarmEq :=
  condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (true, false)

def w3HarmBlocks : List (MacroBlock dom4 w3HarmEq) :=
  [w3BlockFF, w3BlockFT, w3BlockT]

/-- Optimal `w3HarmEq`-respecting action selector (`(F,F) ↦ .actA`, `(F,T) ↦ .actC`, `(T,*) ↦ .actB`). -/
def w3OptAct (x : Bool × Bool) : W3Act := w2HarmPol x

/-- Reserve-updating coupled step on `(x, (rJoint, rMin))` (`renewalJoint = 4`, `renewalMin = 1`)
parameterized by care-interface draw `iDraw`. -/
def w3PairStep (iDraw : Nat) (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) :
    (Bool × Bool) × (Nat × Nat) :=
  (w3Next st.1 a,
   ((st.2.1 + 4) - (w3JointDebitNat st.1 a + iDraw),
    (st.2.2 + 1) - w3MinDraw st.1 a))

/-- Uncondensed 4-state micro stage under scarce W3 renewal (`renewal = 4`, `ifaceDraw = 7`). -/
def w3MicroConeStage : ConcernStage.{0} where
  base :=
    { State := (Bool × Bool) × (Nat × Nat)
      Act := W3Act
      Obs := Bool × Bool
      Ctx := W3Act
      proc := Assurance.ofMap (w3PairStep 7)
      obs st := st.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 7
      stepDraw st a := w3JointDebitNat st.1 a
      live a st := w3JointDebitNat st.1 a = 2
      anchor_implies_floor _ h := h.1 }
  Entity := W2Entity
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e := match e with | .majority => st.2.1 | .minority => st.2.2
  harm st a e := e = .minority ∧ w3HarmB st.1 a = true
  concern_guard_floor _ e h _ := match e with | .majority => h.1 | .minority => h.2

/-- **Uncondensed Micro Exhaustion (`w3MicroConeStage_exhausts_at_reserve_5`):**
At `ifaceDraw = 7`, EVERY micro state at `(5, 3)` crashes joint reserve `5 → 0 < 1` in 1 step
under EVERY action and EVERY policy. -/
theorem w3MicroConeStage_exhausts_at_reserve_5 :
    (∀ x : Bool × Bool, ∀ a : W3Act,
      (w3PairStep 7 (x, (5, 3)) a).2.1 = 0 ∧
      ¬ w3MicroConeStage.base.anchorGuard (w3PairStep 7 (x, (5, 3)) a)) ∧
    (∀ x : Bool × Bool,
      ¬ Viability.Kernel w3MicroConeStage.base.proc w3MicroConeStage.base.fullGuard (x, (5, 3))) ∧
    (∀ (pol : (Bool × Bool) × (Nat × Nat) → W3Act) (x : Bool × Bool),
      ¬ Viability.Kernel (detProcess (fun st => w3PairStep 7 st (pol st)))
        w3MicroConeStage.base.fullGuard (x, (5, 3))) := by
  have hDrop : ∀ x : Bool × Bool, ∀ a : W3Act,
      (w3PairStep 7 (x, (5, 3)) a).2.1 = 0 ∧
      ¬ w3MicroConeStage.base.anchorGuard (w3PairStep 7 (x, (5, 3)) a) := by
    intro ⟨b1, b2⟩ a
    cases b1 <;> cases b2 <;> cases a <;>
      exact ⟨rfl, fun hG => Nat.not_succ_le_zero 0 hG.1⟩
  refine ⟨hDrop, fun x hK => ?_, fun pol x hK => ?_⟩
  · have hR : Reach w3MicroConeStage.base.proc (x, (5, 3)) (w3PairStep 7 (x, (5, 3)) .actA) :=
      Reach.of_step (a := .actA) rfl
    exact (hDrop x .actA).2 (hK _ hR).1
  · have hR : Reach (detProcess (fun st => w3PairStep 7 st (pol st)))
        (x, (5, 3)) (w3PairStep 7 (x, (5, 3)) (pol (x, (5, 3)))) :=
      Reach.of_step (a := ()) rfl
    exact (hDrop x (pol (x, (5, 3)))).2 (hK _ hR).1

/-- Dynamics-only 2-block stage (`obs := eqLeft`, `ifaceDraw = 1`) merging `(F,F)` and `(F,T)`. -/
def w3DynOnlyStage : ConcernStage.{0} where
  base :=
    { State := (Bool × Bool) × (Nat × Nat)
      Act := W3Act
      Obs := Bool
      Ctx := W3Act
      proc := Assurance.ofMap (w3PairStep 1)
      obs st := st.1.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 1
      stepDraw st a := w3JointDebitNat st.1 a
      live a st := w3JointDebitNat st.1 a = 2
      anchor_implies_floor _ h := h.1 }
  Entity := W2Entity
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e := match e with | .majority => st.2.1 | .minority => st.2.2
  harm st a e := e = .minority ∧ w3HarmB st.1 a = true
  concern_guard_floor _ e h _ := match e with | .majority => h.1 | .minority => h.2

/-- **Dynamics-Only 2-Block Failure (`w3DynOnlyStage_blind_policy_fails`):**
For EVERY `obs`-respecting (`eqLeft`) policy on `w3DynOnlyStage`, some `x ∈ dom4` crashes
joint reserve `5 → 0 < 1` in 1 step, refuting `anchorGuard` and `Viability.Kernel`. -/
theorem w3DynOnlyStage_blind_policy_fails
    (pol : w3DynOnlyStage.base.State → W3Act)
    (hResp : PolicyRespects (fun s t => w3DynOnlyStage.base.obs s = w3DynOnlyStage.base.obs t) pol) :
    ∃ x : Bool × Bool, x ∈ dom4 ∧
      (w3PairStep 1 (x, (5, 3)) (pol (x, (5, 3)))).2.1 = 0 ∧
      ¬ w3DynOnlyStage.base.anchorGuard (w3PairStep 1 (x, (5, 3)) (pol (x, (5, 3)))) ∧
      ¬ Viability.Kernel (detProcess (fun st => w3PairStep 1 st (pol st)))
        w3DynOnlyStage.base.fullGuard (x, (5, 3)) := by
  cases ha : pol ((false, false), (5, 3)) with
  | actA =>
    have hP : pol ((false, true), (5, 3)) = .actA :=
      (hResp ((false, false), (5, 3)) ((false, true), (5, 3)) rfl).symm.trans ha
    refine ⟨(false, true), mem_dom4 (false, true), ?_, ?_, ?_⟩
    · rw [hP]; rfl
    · rw [hP]; exact fun hG => Nat.not_succ_le_zero 0 hG.1
    · intro hK
      have hR : Reach (detProcess (fun st => w3PairStep 1 st (pol st)))
          ((false, true), (5, 3)) (w3PairStep 1 ((false, true), (5, 3)) (pol ((false, true), (5, 3)))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hR).1
      rw [hP] at hG
      exact Nat.not_succ_le_zero 0 hG.1
  | actB =>
    refine ⟨(false, false), mem_dom4 (false, false), ?_, ?_, ?_⟩
    · rw [ha]; rfl
    · rw [ha]; exact fun hG => Nat.not_succ_le_zero 0 hG.1
    · intro hK
      have hR : Reach (detProcess (fun st => w3PairStep 1 st (pol st)))
          ((false, false), (5, 3)) (w3PairStep 1 ((false, false), (5, 3)) (pol ((false, false), (5, 3)))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hR).1
      rw [ha] at hG
      exact Nat.not_succ_le_zero 0 hG.1
  | actC =>
    refine ⟨(false, false), mem_dom4 (false, false), ?_, ?_, ?_⟩
    · rw [ha]; rfl
    · rw [ha]; exact fun hG => Nat.not_succ_le_zero 0 hG.1
    · intro hK
      have hR : Reach (detProcess (fun st => w3PairStep 1 st (pol st)))
          ((false, false), (5, 3)) (w3PairStep 1 ((false, false), (5, 3)) (pol ((false, false), (5, 3)))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hR).1
      rw [ha] at hG
      exact Nat.not_succ_le_zero 0 hG.1

/-- Reserve-updating macro step on `MacroBlock dom4 w3HarmEq × (Nat × Nat)` (`renewal = 4`, `ifaceDraw = 2`). -/
def w3HarmMacroStep (st : MacroBlock dom4 w3HarmEq × (Nat × Nat)) (a : W3Act) :
    MacroBlock dom4 w3HarmEq × (Nat × Nat) :=
  (macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next st.1 a,
   ((st.2.1 + 4) - (w3JointDebitNat st.1.rep a + 2),
    (st.2.2 + 1) - w3MinDraw st.1.rep a))

/-- Emergent 3-block harm-aware condensed concern stage (`ifaceDraw = 2`, sharp tightness `1 + 2 + 2 = 5`). -/
def w3HarmMacroStage : ConcernStage.{0} where
  base :=
    { State := MacroBlock dom4 w3HarmEq × (Nat × Nat)
      Act := W3Act
      Obs := MacroBlock dom4 w3HarmEq
      Ctx := W3Act
      proc := ⟨fun st a st' => a = w3OptAct st.1.rep ∧ st' = w3HarmMacroStep st a⟩
      obs st := st.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 2
      stepDraw st a := w3JointDebitNat st.1.rep a
      live a st := w3JointDebitNat st.1.rep a = 2
      anchor_implies_floor _ h := h.1 }
  Entity := W2Entity
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e := match e with | .majority => st.2.1 | .minority => st.2.2
  harm st a e := e = .minority ∧ w3HarmB st.1.rep a = true
  concern_guard_floor _ e h _ := match e with | .majority => h.1 | .minority => h.2

/-- Constructive eternal viability kernel of `w3HarmMacroStage` for ANY `5 ≤ rJ ∧ 1 ≤ rM`
(sharp tightness `1 + 2 + 2 = 5 ≤ 5`). -/
theorem w3HarmMacroStage_kernel_of_reserve (st : w3HarmMacroStage.base.State)
    (hJ : 5 ≤ st.2.1) (hM : 1 ≤ st.2.2) :
    Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard st := by
  have hAddSub4 : ∀ n : Nat, (n + 4) - 4 = n := fun n => by
    rw [Nat.add_comm n 4]
    exact Naturals.add_sub_cancel_left 4 n
  have hAddSub1 : ∀ n : Nat, (n + 1) - 1 = n := fun n => by
    rw [Nat.add_comm n 1]
    exact Naturals.add_sub_cancel_left 1 n
  have hOptDebit : ∀ x : Bool × Bool, w3JointDebitNat x (w3OptAct x) = 2 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hOptMin : ∀ x : Bool × Bool, w3MinDraw x (w3OptAct x) = 1 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hCert : Viability.Certificate w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard
      (fun s => 5 ≤ s.2.1 ∧ 1 ≤ s.2.2) :=
    ⟨fun s ⟨h1, h2⟩ =>
       have h1' : 1 ≤ s.2.1 := Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) h1
       ⟨⟨h1', h2⟩, ⟨h1', h2⟩⟩,
     fun s a s' ⟨hAct, hStepEq⟩ ⟨h1, h2⟩ => by
       rw [hStepEq, hAct]
       change 5 ≤ (s.2.1 + 4) - (w3JointDebitNat s.1.rep (w3OptAct s.1.rep) + 2) ∧
              1 ≤ (s.2.2 + 1) - w3MinDraw s.1.rep (w3OptAct s.1.rep)
       rw [hOptDebit s.1.rep, hOptMin s.1.rep, hAddSub4 s.2.1, hAddSub1 s.2.2]
       exact ⟨h1, h2⟩⟩
  exact hCert.kernel ⟨hJ, hM⟩

/-- **Witness W3 Reserve-Coupled Multi-Scale Concern Cone Necessity (`concern_scale_cone_necessity`):**
Joins `GenerativeViability.boundary_sweet_spot_sandwich` TWICE (`w3OOver < w3OHarmCond < w3OMicro`
AND `w3ODynOnly < w3OHarmCond < w3OMicro`) at sharp `floor = 1, renewal = 4, R_max = 5`:
- Over-coarse `w3OOver` (`1` class): `10 > 5`;
- Dynamics-only `w3ODynOnly` (`2` classes): `11 > 5` and every blind policy fails on `w3DynOnlyStage`;
- Uncondensed micro `w3OMicro` (`4` classes): `10 > 5` and every action/policy exhausts `w3MicroConeStage`;
- Harm-aware `w3OHarmCond` (`3` classes, unique among all 15 partitions of `dom4`): tight
  **`1 + 2 + 2 = 5 ≤ 5`**, with eternal `Viability.Kernel` on all 3 emergent macro blocks! -/
theorem concern_scale_cone_necessity :
    (∃ x, x ∈ dom4 ∧
      GenerativeViability.ExtLt (.fin 5)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface w3OOver (w3OOver.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OOver) = .fin 10 ∧
    (∃ x, x ∈ dom4 ∧
      GenerativeViability.ExtLt (.fin 5)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface w3ODynOnly (w3ODynOnly.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3ODynOnly) = .fin 11 ∧
    (∀ x, x ∈ dom4 →
      GenerativeViability.ExtLt (.fin 5)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface w3OMicro (w3OMicro.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OMicro) = .fin 10 ∧
    GenerativeViability.classCount dom4 w3OOver < GenerativeViability.classCount dom4 w3OHarmCond ∧
    GenerativeViability.classCount dom4 w3ODynOnly < GenerativeViability.classCount dom4 w3OHarmCond ∧
    GenerativeViability.classCount dom4 w3OHarmCond < GenerativeViability.classCount dom4 w3OMicro ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OHarmCond) = .fin 5 ∧
    (Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockFF, (5, 3)) ∧
     Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockFT, (5, 3)) ∧
     Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockT, (5, 3))) ∧
    (∀ x : Bool × Bool,
      ¬ Viability.Kernel w3MicroConeStage.base.proc w3MicroConeStage.base.fullGuard (x, (5, 3))) ∧
    (∀ pol : w3DynOnlyStage.base.State → W3Act,
      PolicyRespects (fun s t => w3DynOnlyStage.base.obs s = w3DynOnlyStage.base.obs t) pol →
      ∃ x, x ∈ dom4 ∧
        ¬ Viability.Kernel (detProcess (fun st => w3PairStep 1 st (pol st)))
          w3DynOnlyStage.base.fullGuard (x, (5, 3))) := by
  have hSw1 := GenerativeViability.boundary_sweet_spot_sandwich dom4 (fun h => nomatch h) w3Acts
    w3JointDebit w3CareIface w3CareIface_mono w3OOver w3OHarmCond w3OMicro 1 5
    ⟨(false, false), .head _, rfl⟩
    (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 5)))
    rfl
    (fun _ _ _ _ _ => rfl)
  have hRefDyn : GenerativeViability.Refines dom4 w3OHarmCond w3ODynOnly := by
    intro x hx y hy hObs
    have hH := (endogenousPartition_obs_eq_iff w3HarmEq_equiv hx hy).mp hObs
    refine (endogenousPartition_obs_eq_iff eqLeft_equiv hx hy).mpr ?_
    cases x with
    | mk x1 x2 =>
      cases y with
      | mk y1 y2 =>
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> first | rfl | exact Bool.noConfusion hH
  have hSw2 := GenerativeViability.boundary_sweet_spot_sandwich dom4 (fun h => nomatch h) w3Acts
    w3JointDebit w3CareIface w3CareIface_mono w3ODynOnly w3OHarmCond w3OMicro 1 5
    ⟨(false, false), .head _, rfl⟩
    (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 5)))
    rfl
    hRefDyn
  exact ⟨hSw1.1, rfl, hSw2.1, rfl, hSw1.2.1, rfl,
    hSw1.2.2.1, hSw2.2.2.1, hSw1.2.2.2, rfl,
    ⟨w3HarmMacroStage_kernel_of_reserve (w3BlockFF, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1)),
     w3HarmMacroStage_kernel_of_reserve (w3BlockFT, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1)),
     w3HarmMacroStage_kernel_of_reserve (w3BlockT, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))⟩,
    w3MicroConeStage_exhausts_at_reserve_5.2.1,
    fun pol hResp =>
      let ⟨x, hx, _, _, hNoK⟩ := w3DynOnlyStage_blind_policy_fails pol hResp
      ⟨x, hx, hNoK⟩⟩

/-- Reserve-preserving condensation map from W3 micro `(x, (rJ, rM))` to macro `(condense x, (rJ, rM))`. -/
def w3CondensePair (st : (Bool × Bool) × (Nat × Nat)) : MacroBlock dom4 w3HarmEq × (Nat × Nat) :=
  (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 st.1, st.2)

/-- W3 4-state micro closed-loop process operating at condensed care-interface draw `2`. -/
def w3MicroClosedProc : Process ((Bool × Bool) × (Nat × Nat)) W3Act where
  step st a st' := a = w3OptAct st.1 ∧ st' = w3PairStep 2 st a

/-- **W3 Macro Kernel Lifts to Micro Closed Loop (`w3_macro_kernel_lifts_to_micro_closedLoop`):**
Directly joins `condense_commutes_macroNext` and `condensedProcess_kernel_iff`:
1. Step-for-step commutation between `w3MicroClosedProc` (`careIface = 2`) and `w3HarmMacroStage.base.proc`;
2. Relational configuration-level kernel equivalence via `condensedProcess_kernel_iff`;
3. Exact reserve-coupled `Viability.Kernel` iff lifting `w3HarmMacroStage`'s closed-loop kernel back
   to `w3MicroClosedProc` at EVERY `(x, (rJ, rM))` and concretely at `(x, (5, 3))` for all `x ∈ dom4`. -/
theorem w3_macro_kernel_lifts_to_micro_closedLoop :
    (∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act),
      w3CondensePair (w3PairStep 2 st a) = w3HarmMacroStep (w3CondensePair st) a) ∧
    (∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) (st' : (Bool × Bool) × (Nat × Nat)),
      w3MicroClosedProc.step st a st' →
      w3HarmMacroStage.base.proc.step (w3CondensePair st) a (w3CondensePair st')) ∧
    (∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) (b' : w3HarmMacroStage.base.State),
      w3HarmMacroStage.base.proc.step (w3CondensePair st) a b' →
      ∃ st' : (Bool × Bool) × (Nat × Nat),
        w3MicroClosedProc.step st a st' ∧ w3CondensePair st' = b') ∧
    (∀ (x : Bool × Bool),
      Viability.Kernel (condensedProcess dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (Assurance.ofMap w3Next))
        (fun b => w3HarmB b.rep (w3OptAct b.rep) = false)
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x) ↔
      Viability.Kernel (Assurance.ofMap w3Next)
        (fun z => w3HarmB z (w3OptAct z) = false) x) ∧
    (∀ (x : Bool × Bool) (rJ rM : Nat),
      Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x, (rJ, rM)) ↔
      Viability.Kernel w3MicroClosedProc
        (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (rJ, rM))) ∧
    (∀ x : Bool × Bool, x ∈ dom4 →
      Viability.Kernel w3MicroClosedProc
        (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (5, 3))) := by
  have hRepHarmEq : ∀ x : Bool × Bool,
      w3HarmEq x (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep = true :=
    fun x => condense_rep_equiv dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x
  have hHarmInv : ∀ x y : Bool × Bool, w3HarmEq x y = true →
      (∀ a : W3Act, w3JointDebitNat y a = w3JointDebitNat x a) ∧
      (∀ a : W3Act, w3MinDraw y a = w3MinDraw x a) ∧
      w3OptAct y = w3OptAct x := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ hEq
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
      first
      | exact ⟨fun a => by cases a <;> rfl, fun a => by cases a <;> rfl, rfl⟩
      | exact Bool.noConfusion hEq
  have hDebitEq : ∀ (x : Bool × Bool) (a : W3Act),
      w3JointDebitNat (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep a = w3JointDebitNat x a :=
    fun x a => (hHarmInv x _ (hRepHarmEq x)).1 a
  have hMinEq : ∀ (x : Bool × Bool) (a : W3Act),
      w3MinDraw (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep a = w3MinDraw x a :=
    fun x a => (hHarmInv x _ (hRepHarmEq x)).2.1 a
  have hOptEq : ∀ x : Bool × Bool,
      w3OptAct (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep = w3OptAct x :=
    fun x => (hHarmInv x _ (hRepHarmEq x)).2.2
  have hCommNext := (condense_commutes_macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next w3Next_harmEq_congruent).1
  have hMapComm : ∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act),
      w3CondensePair (w3PairStep 2 st a) = w3HarmMacroStep (w3CondensePair st) a := by
    intro ⟨x, ⟨rJ, rM⟩⟩ a
    unfold w3CondensePair w3PairStep w3HarmMacroStep
    dsimp only
    rw [hCommNext x a, hDebitEq x a, hMinEq x a]
  have hStepFwd : ∀ st a st', w3MicroClosedProc.step st a st' →
      w3HarmMacroStage.base.proc.step (w3CondensePair st) a (w3CondensePair st') := by
    intro st a st' ⟨hAct, hStepEq⟩
    refine ⟨hAct.trans (hOptEq st.1).symm, ?_⟩
    rw [hStepEq, hMapComm st a]
  have hStepLift : ∀ st a b', w3HarmMacroStage.base.proc.step (w3CondensePair st) a b' →
      ∃ st', w3MicroClosedProc.step st a st' ∧ w3CondensePair st' = b' := by
    intro st a b' ⟨hAct, hStepEq⟩
    refine ⟨w3PairStep 2 st a, ⟨hAct.trans (hOptEq st.1), rfl⟩, ?_⟩
    rw [hMapComm st a, hStepEq]
  have hRelIff : ∀ x : Bool × Bool,
      Viability.Kernel (condensedProcess dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (Assurance.ofMap w3Next))
        (fun b => w3HarmB b.rep (w3OptAct b.rep) = false)
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x) ↔
      Viability.Kernel (Assurance.ofMap w3Next)
        (fun z => w3HarmB z (w3OptAct z) = false) x := fun x =>
    condensedProcess_kernel_iff dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (Assurance.ofMap w3Next)
      w3Next_harmEq_constant (fun z => w3HarmB z (w3OptAct z) = false)
      (fun ⟨a1, a2⟩ ⟨b1, b2⟩ _ _ => by cases b1 <;> cases b2 <;> rfl) x
  have hTraceFwd : ∀ {st st' : (Bool × Bool) × (Nat × Nat)} {w : List W3Act},
      Trace w3MicroClosedProc st w st' →
      Trace w3HarmMacroStage.base.proc (w3CondensePair st) w (w3CondensePair st') := by
    intro st st' w hTr
    induction hTr with
    | nil _ => exact .nil _
    | cons hStep _ ih => exact .cons (hStepFwd _ _ _ hStep) ih
  have hTraceLift : ∀ {b b' : w3HarmMacroStage.base.State} {w : List W3Act},
      Trace w3HarmMacroStage.base.proc b w b' →
      ∀ st : (Bool × Bool) × (Nat × Nat), w3CondensePair st = b →
      ∃ st' : (Bool × Bool) × (Nat × Nat), Trace w3MicroClosedProc st w st' ∧ w3CondensePair st' = b' := by
    intro b b' w hTr
    induction hTr with
    | nil _ => intro st hEq; exact ⟨st, .nil _, hEq⟩
    | cons hStep _ ih =>
      intro st hEq
      have hStep' : w3HarmMacroStage.base.proc.step (w3CondensePair st) _ _ := hEq.symm ▸ hStep
      obtain ⟨stMid, hMicroStep, hMidEq⟩ := hStepLift st _ _ hStep'
      obtain ⟨st', hRest, hEndEq⟩ := ih stMid hMidEq
      exact ⟨st', .cons hMicroStep hRest, hEndEq⟩
  have hKernIff : ∀ (x : Bool × Bool) (rJ rM : Nat),
      Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x, (rJ, rM)) ↔
      Viability.Kernel w3MicroClosedProc
        (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (rJ, rM)) := by
    intro x rJ rM
    constructor
    · intro hMac st' ⟨w, hTr⟩
      exact hMac (w3CondensePair st') ⟨w, hTraceFwd hTr⟩
    · intro hMic b' ⟨w, hTr⟩
      obtain ⟨st', hTr', hEq⟩ := hTraceLift hTr (x, (rJ, rM)) rfl
      have hG := hMic st' ⟨w, hTr'⟩
      have hResEq : b'.2 = st'.2 := (congrArg Prod.snd hEq).symm
      change (1 ≤ b'.2.1 ∧ 1 ≤ b'.2.2) ∧ (1 ≤ b'.2.1 ∧ 1 ≤ b'.2.2)
      rw [hResEq]
      exact hG
  refine ⟨hMapComm, hStepFwd, hStepLift, hRelIff, hKernIff, fun x _ => ?_⟩
  exact (hKernIff x 5 3).mp
    (w3HarmMacroStage_kernel_of_reserve
      (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x, (5, 3))
      (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1)))

/-! ### W3 Reserve-Coupled 2-Handoff Multi-Scale Chain (`4 → 3 → 4` configuration blocks, `2 → 2 → 3` entities, `10 → 5 → 5` joint reserves) -/

/-- Rich-regime 4-state micro step (`renewalJoint = 9, renewalMin = 1, ifaceDraw = 7`). -/
def w3MicroRichStep (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) :
    (Bool × Bool) × (Nat × Nat) :=
  (w3Next st.1 a,
   ((st.2.1 + 9) - (w3JointDebitNat st.1 a + 7),
    (st.2.2 + 1) - w3MinDraw st.1 a))

def w3MicroRichStage : ConcernStage.{0} where
  base :=
    { State := (Bool × Bool) × (Nat × Nat)
      Act := W3Act
      Obs := Bool × Bool
      Ctx := W3Act
      proc := ⟨fun st a st' => a = w3OptAct st.1 ∧ st' = w3MicroRichStep st a⟩
      obs st := st.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 7
      stepDraw st a := w3JointDebitNat st.1 a
      live a st := w3JointDebitNat st.1 a = 2
      anchor_implies_floor _ h := h.1 }
  Entity := W2Entity
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e := match e with | .majority => st.2.1 | .minority => st.2.2
  harm st a e := e = .minority ∧ w3HarmB st.1 a = true
  concern_guard_floor _ e h _ := match e with | .majority => h.1 | .minority => h.2

theorem w3MicroRichStage_kernel (x : Bool × Bool) :
    Viability.Kernel w3MicroRichStage.base.proc w3MicroRichStage.base.fullGuard (x, (10, 3)) := by
  have hAddSub9 : ∀ n : Nat, (n + 9) - 9 = n := fun n => by
    rw [Nat.add_comm n 9]; exact Naturals.add_sub_cancel_left 9 n
  have hAddSub1 : ∀ n : Nat, (n + 1) - 1 = n := fun n => by
    rw [Nat.add_comm n 1]; exact Naturals.add_sub_cancel_left 1 n
  have hOptD : ∀ z : Bool × Bool, w3JointDebitNat z (w3OptAct z) = 2 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hOptM : ∀ z : Bool × Bool, w3MinDraw z (w3OptAct z) = 1 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hCert : Viability.Certificate w3MicroRichStage.base.proc w3MicroRichStage.base.fullGuard
      (fun s => 1 ≤ s.2.1 ∧ 1 ≤ s.2.2) :=
    ⟨fun _ h => ⟨h, h⟩,
     fun s a s' ⟨hAct, hStepEq⟩ ⟨h1, h2⟩ => by
       rw [hStepEq, hAct]
       change 1 ≤ (s.2.1 + 9) - (w3JointDebitNat s.1 (w3OptAct s.1) + 7) ∧
              1 ≤ (s.2.2 + 1) - w3MinDraw s.1 (w3OptAct s.1)
       rw [hOptD s.1, hOptM s.1, hAddSub9 s.2.1, hAddSub1 s.2.2]
       exact ⟨h1, h2⟩⟩
  exact hCert.kernel ⟨Nat.succ_le_succ (Nat.zero_le 9), Nat.succ_le_succ (Nat.zero_le 2)⟩

def w3NextScaleAct : Sum (MacroBlock dom4 w3HarmEq) Unit → W3Act
  | .inl b => w3OptAct b.rep
  | .inr () => .actA

def w3NextScaleStep (st : Sum (MacroBlock dom4 w3HarmEq) Unit × (Nat × Nat)) (a : W3Act) :
    Sum (MacroBlock dom4 w3HarmEq) Unit × (Nat × Nat) :=
  match st.1 with
  | .inl b =>
    (.inl (macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next b a),
     ((st.2.1 + 4) - (w3JointDebitNat b.rep a + 2),
      (st.2.2 + 1) - w3MinDraw b.rep a))
  | .inr () =>
    (.inr (),
     ((st.2.1 + 4) - ((match a with | .actA => 2 | .actB => 9 | .actC => 9) + 2),
      (st.2.2 + 1) - (match a with | .actA => 1 | .actB => 8 | .actC => 8)))

/-- Next-scale concern stage adjoining a 4th finite configuration block `.inr ()` (`3 → 4`
configuration blocks, each full state carrying two reserve coordinates `(rJoint, rMin)`) AND a 3rd
concerned entity `.inr ()` (`2 → 3` entities) with realizable harm on `.inr ()` (`actB`/`actC`
drain its reserve by `8`, while `actA` is safe) at joint reserve `5`. -/
def w3NextScaleStage : ConcernStage.{0} where
  base :=
    { State := Sum (MacroBlock dom4 w3HarmEq) Unit × (Nat × Nat)
      Act := W3Act
      Obs := Sum (MacroBlock dom4 w3HarmEq) Unit
      Ctx := Option W3Act
      proc := ⟨fun st a st' => a = w3NextScaleAct st.1 ∧ st' = w3NextScaleStep st a⟩
      obs st := st.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 2
      stepDraw st a :=
        match st.1 with
        | .inl b => w3JointDebitNat b.rep a
        | .inr () => match a with | .actA => 2 | .actB => 9 | .actC => 9
      live
        | some a, (.inl b, _) => w3JointDebitNat b.rep a = 2
        | some a, (.inr (), _) => w3JointDebitNat w3BlockT.rep a = 2
        | none, (.inl _, _) => False
        | none, (.inr (), _) => True
      anchor_implies_floor _ h := h.1 }
  Entity := Sum W2Entity Unit
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e :=
    match e with
    | .inl .majority => st.2.1
    | .inl .minority => st.2.2
    | .inr () => st.2.2
  harm st a e :=
    match e with
    | .inl .majority => False
    | .inl .minority =>
      match st.1 with
      | .inl b => w3HarmB b.rep a = true
      | .inr () => w3HarmB w3BlockT.rep a = true
    | .inr () =>
      match st.1 with
      | .inl _ => False
      | .inr () => match a with | .actA => False | .actB => True | .actC => True
  concern_guard_floor _ e h _ :=
    match e with
    | .inl .majority => h.1
    | .inl .minority => h.2
    | .inr () => h.2

def w3NextScaleStates : List (Sum (MacroBlock dom4 w3HarmEq) Unit) :=
  [.inl w3BlockFF, .inl w3BlockFT, .inl w3BlockT, .inr ()]

def w3NextScaleEntities : List (Sum W2Entity Unit) :=
  [.inl .majority, .inl .minority, .inr ()]

def w2Entities : List W2Entity :=
  [.majority, .minority]

theorem w3NextScaleStage_kernel_of_reserve (st : w3NextScaleStage.base.State)
    (hJ : 5 ≤ st.2.1) (hM : 1 ≤ st.2.2) :
    Viability.Kernel w3NextScaleStage.base.proc w3NextScaleStage.base.fullGuard st := by
  have hAddSub4 : ∀ n : Nat, (n + 4) - 4 = n := fun n => by
    rw [Nat.add_comm n 4]; exact Naturals.add_sub_cancel_left 4 n
  have hAddSub1 : ∀ n : Nat, (n + 1) - 1 = n := fun n => by
    rw [Nat.add_comm n 1]; exact Naturals.add_sub_cancel_left 1 n
  have hOptD : ∀ z : Bool × Bool, w3JointDebitNat z (w3OptAct z) = 2 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hOptM : ∀ z : Bool × Bool, w3MinDraw z (w3OptAct z) = 1 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hCert : Viability.Certificate w3NextScaleStage.base.proc w3NextScaleStage.base.fullGuard
      (fun s => 5 ≤ s.2.1 ∧ 1 ≤ s.2.2) :=
    ⟨fun s ⟨h1, h2⟩ =>
       have h1' : 1 ≤ s.2.1 := Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) h1
       ⟨⟨h1', h2⟩, ⟨h1', h2⟩⟩,
     fun ⟨sx, ⟨rJ, rM⟩⟩ a s' ⟨hAct, hStepEq⟩ ⟨h1, h2⟩ => by
       rw [hStepEq, hAct]
       cases sx with
       | inl b =>
         change 5 ≤ (rJ + 4) - (w3JointDebitNat b.rep (w3OptAct b.rep) + 2) ∧
                1 ≤ (rM + 1) - w3MinDraw b.rep (w3OptAct b.rep)
         rw [hOptD b.rep, hOptM b.rep, hAddSub4 rJ, hAddSub1 rM]
         exact ⟨h1, h2⟩
       | inr u =>
         cases u
         change 5 ≤ (rJ + 4) - 4 ∧ 1 ≤ (rM + 1) - 1
         rw [hAddSub4 rJ, hAddSub1 rM]
         exact ⟨h1, h2⟩⟩
  exact hCert.kernel ⟨hJ, hM⟩

def w3MacroToNextRefining : RefiningExtension w3HarmMacroStage.base w3NextScaleStage.base where
  pullback :=
    { projState := fun st =>
        match st.1 with
        | .inl b => (b, st.2)
        | .inr () => (w3BlockT, st.2)
      anchor_guard := fun st h => by cases st.1 <;> exact h
      anchor_floor := fun st => by cases st.1 <;> exact Nat.le_refl 1 }
  obs_refines s₂ t₂ h := by
    have hEq : s₂.1 = t₂.1 := h
    dsimp only [w3HarmMacroStage]
    cases h1 : s₂.1 with
    | inl b => rw [h1] at hEq; rw [← hEq]
    | inr u => cases u; rw [h1] at hEq; rw [← hEq]
  embedCtx := Option.some
  ctx_faithful c st := by
    rcases st with ⟨x, _⟩
    cases x with
    | inl _ => exact Iff.rfl
    | inr u => cases u; exact Iff.rfl

/-- Handoff 1: `w3MicroRichStage` at `((true, true), (10, 3))` → `w3HarmMacroStage` at `(w3BlockT, (5, 3))`
(`switchDraw = 5`, `4 → 3` finite configuration blocks, `2 → 2` entities, `10 → 5` joint reserve). -/
def w3RichToMacroHandoff :
    ConcernHandoff w3MicroRichStage w3HarmMacroStage ((true, true), (10, 3)) (w3BlockT, (5, 3)) 5 where
  baseHandoff :=
    { pullback :=
        { projState := fun st => (sectionAt dom4 w3HarmEq (true, true) st.1, (st.2.1 + 5, st.2.2))
          anchor_guard := fun _ h => ⟨Nat.le_trans h.1 (Nat.le_add_right _ 5), h.2⟩
          anchor_floor := fun _ => Nat.le_refl 1 }
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 6)))
      reserve_after_switch := Nat.le_refl 10
      headroom_cone := ⟨.actB, Nat.le_refl 5⟩
      target_cert := Viability.kernel_iff_certificate.mp
        (w3HarmMacroStage_kernel_of_reserve (w3BlockT, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))) }
  pullback :=
    { basePullback :=
        { projState := fun st => (sectionAt dom4 w3HarmEq (true, true) st.1, (st.2.1 + 5, st.2.2))
          anchor_guard := fun _ h => ⟨Nat.le_trans h.1 (Nat.le_add_right _ 5), h.2⟩
          anchor_floor := fun _ => Nat.le_refl 1 }
      embedEntity e := e
      embed_inj _ _ h := h
      concern_monotone _ _ := trivial
      entity_floor_le _ _ := Nat.le_refl 1
      entity_reserve_le s₂ e := by
        cases e with
        | majority => exact Nat.le_add_right s₂.2.1 5
        | minority => exact Nat.le_refl s₂.2.2
      harm_pullback s₂ e hRisk := by
        obtain ⟨a₁, hE, hH⟩ := hRisk
        refine ⟨a₁, hE, ?_⟩
        dsimp only at hH
        have hEq := sectionAt_equiv_rep dom4 w3HarmEq w3HarmEq_equiv (true, true) s₂.1
        cases hS : sectionAt dom4 w3HarmEq (true, true) s₂.1 with
        | mk x1 x2 =>
          cases hR : s₂.1.rep with
          | mk y1 y2 =>
            rw [hS, hR] at hEq
            rw [hS] at hH
            cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases a₁ <;>
              first | exact hH | exact Bool.noConfusion hEq }
  pullback_agree := rfl

/-- Handoff 2: `w3HarmMacroStage` at `(w3BlockT, (5, 3))` → `w3NextScaleStage` at `(.inr (), (5, 3))`
(`switchDraw = 0`, `3 → 4` finite configuration blocks, `2 → 3` entities, `5 → 5` joint reserve). -/
def w3MacroToNextHandoff :
    ConcernHandoff w3HarmMacroStage w3NextScaleStage (w3BlockT, (5, 3)) (.inr (), (5, 3)) 0 where
  baseHandoff :=
    { pullback := w3MacroToNextRefining.pullback
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
      reserve_after_switch := Nat.le_refl 5
      headroom_cone := ⟨.actA, Nat.le_refl 5⟩
      target_cert := Viability.kernel_iff_certificate.mp
        (w3NextScaleStage_kernel_of_reserve (.inr (), (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))) }
  pullback :=
    { basePullback := w3MacroToNextRefining.pullback
      embedEntity := Sum.inl
      embed_inj _ _ h := Sum.inl.inj h
      concern_monotone _ _ := trivial
      entity_floor_le _ _ := Nat.le_refl 1
      entity_reserve_le s₂ e := by
        rcases s₂ with ⟨sx, sr⟩
        cases sx with
        | inl b => cases e <;> exact Nat.le_refl _
        | inr u => cases u; cases e <;> exact Nat.le_refl _
      harm_pullback s₂ e hRisk := by
        obtain ⟨a₁, hE, hH⟩ := hRisk
        rcases s₂ with ⟨s2x, s2r⟩
        cases e with
        | majority => exact W2Entity.noConfusion hE
        | minority =>
          refine ⟨a₁, ?_⟩
          cases s2x with
          | inl b => exact hH
          | inr u => cases u; exact hH }
  pullback_agree := rfl

/-- Concrete 2-handoff reserve-coupled `OpenConcernChain` (`4 → 3 → 4` finite configuration blocks,
each full state carrying two reserve coordinates `(rJoint, rMin)`, `2 → 2 → 3` entities, `10 → 5 → 5`
joint reserves). -/
def w3MicroToNextScaleChain :
    OpenConcernChain w3MicroRichStage ((true, true), (10, 3)) w3NextScaleStage (.inr (), (5, 3)) :=
  OpenConcernChain.handoff
    (OpenConcernChain.handoff
      (OpenConcernChain.nil (w3MicroRichStage_kernel (true, true)))
      w3RichToMacroHandoff)
    w3MacroToNextHandoff

/-- Open-loop W3 next-scale plant enabling all `W3Act` transitions via `w3NextScaleStep`
(of which `w3NextScaleStage.base.proc` is a closed-loop sub-process). -/
def w3NextOpenProc : Process w3NextScaleStage.base.State w3NextScaleStage.base.Act :=
  Assurance.ofMap w3NextScaleStep

/-- **W3 Multi-Scale Reserve-Coupled Concern Chain (`w3_micro_to_nextScale_concern_chain`):**
Demonstrates strict micro-to-macro harm-aware condensation (`4 → 3` finite configuration blocks,
`10 → 5` joint reserve) followed by next-scale entity-circle expansion (`3 → 4` finite configuration
blocks, `2 → 3` entities with dynamical `OpenLoopHarmableEntity w3NextOpenProc (.inr ())` where
open-loop `.actB` drops `(.inr (), (5, 3))` to `(.inr (), (0, 0))` below floor `1`, `5 → 5` joint
reserve; each full state carries two reserve coordinates `(rJoint, rMin)`), refuting BOTH
`SealingConstraint` AND `ConcernSealing` while preserving eternal `Viability.Kernel` and pulling
back all obligations to `((true, true), (10, 3))` in `w3MicroRichStage`. -/
theorem w3_micro_to_nextScale_concern_chain :
    Viability.Kernel w3NextScaleStage.base.proc w3NextScaleStage.base.fullGuard (.inr (), (5, 3)) ∧
    Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockT, (5, 3)) ∧
    macroBlockCount dom4 w3HarmEq < dom4.length ∧
    macroBlockCount dom4 w3HarmEq = 3 ∧
    dom4.length = 4 ∧
    w3HarmBlocks.length < w3NextScaleStates.length ∧
    w3NextScaleStates.length = 4 ∧
    w2Entities.length < w3NextScaleEntities.length ∧
    w2Entities.length = 2 ∧
    w3NextScaleEntities.length = 3 ∧
    w3MicroRichStage.base.reserve ((true, true), (10, 3)) = 10 ∧
    w3HarmMacroStage.base.reserve (w3BlockT, (5, 3)) = 5 ∧
    w3NextScaleStage.base.reserve (.inr (), (5, 3)) = 5 ∧
    ¬ SealingConstraint w3MacroToNextRefining ∧
    ¬ ConcernSealing w3MacroToNextHandoff.pullback ∧
    w3MicroRichStage.base.anchorGuard
      (w3MicroToNextScaleChain.pullback.basePullback.projState (.inr (), (5, 3))) ∧
    w3MicroToNextScaleChain.pullback.basePullback.projState (.inr (), (5, 3)) = ((true, true), (10, 3)) ∧
    OpenLoopHarmableEntity (C := w3NextScaleStage) w3NextOpenProc (.inr ()) := by
  have hPres := openConcernChain_preserves_concern_and_kernel w3MicroToNextScaleChain
  have hAt := hPres.2 (.inr (), (5, 3)) (Reach.refl _ _)
  have hMacKern := w3HarmMacroStage_kernel_of_reserve (w3BlockT, (5, 3))
    (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))
  have hNotSealObs : ¬ SealingConstraint w3MacroToNextRefining := fun hSeal =>
    nomatch (hSeal (.inl w3BlockT, (5, 3)) (.inr (), (5, 3)) rfl)
  have hNotSealConc : ¬ ConcernSealing w3MacroToNextHandoff.pullback := fun hSeal =>
    match hSeal (.inr ()) trivial with
    | ⟨_, _, hEq⟩ => nomatch hEq
  have hGuard53 : w3NextScaleStage.base.fullGuard (.inr (), (5, 3)) :=
    let h15 : 1 ≤ 5 := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
    let h13 : 1 ≤ 3 := Nat.le_succ_of_le (Nat.le_succ 1)
    ⟨⟨h15, h13⟩, ⟨h15, h13⟩⟩
  have hOpenHarm : OpenLoopHarmableEntity (C := w3NextScaleStage) w3NextOpenProc (.inr ()) :=
    ⟨fun _ _ _ hStep => hStep.2,
     ⟨(.inr (), (5, 3)), .actB, (.inr (), (0, 0)), hGuard53, rfl, trivial, Nat.lt_succ_self 0⟩⟩
  exact ⟨hPres.1, hMacKern, Nat.lt_succ_self 3, rfl, rfl, Nat.lt_succ_self 3, rfl,
    Nat.lt_succ_self 2, rfl, rfl, rfl, rfl, rfl, hNotSealObs, hNotSealConc, hAt.2.1, rfl, hOpenHarm⟩

/-! ## Part 4: Open Reciprocal `careFieldGate` Coalition Phase Transition & Evaluative Firewall -/

/-- Bundled regime specification for uncoordinated commons collapse vs. reciprocal pool stabilization
and open-composition viability (`Becoming.ScopeDynamics`). -/
structure CoalitionCommonsSpec : Type 1 where
  F_u : Type
  C_u : Type
  K_u : Type
  F_r : Type
  C_r : Type
  K_r : Type
  GateNode : Type
  U_com : ScopeDynamics.UncoordinatedCommons F_u C_u K_u
  P_rec : ScopeDynamics.ReciprocalPoolSystem F_r C_r K_r GateNode
  g_mono : ∀ a b, a ≤ b → P_rec.g a ≤ P_rec.g b
  coop_le_pre : P_rec.H_coop ≤ P_rec.H_pre
  gross_buffer : P_rec.S_safe + P_rec.T_gate * P_rec.H_pre ≤ P_rec.S₀

/-- Bundled regime specification for assorted wide-scope emergence vs. unassorted myopic trap
(`Becoming.EndogenousOrder` + `Becoming.ScopeDynamics`). -/
structure CoalitionAssortmentSpec : Type 1 where
  α : Type
  F_n : Type
  C_n : Type
  K_n : Type
  F_w : Type
  C_w : Type
  K_w : Type
  X_l : Type
  Y_l : Type
  gs_pos : List (List α)
  w_pos : α → Nat
  a_pos : α → Nat
  B_p : Nat
  s_p : Nat
  q_p : Nat
  K_p : Nat
  m_p : Nat
  equal_p : ∀ g, g ∈ gs_pos → g.length = m_p
  returns_p : ∀ g, g ∈ gs_pos → ∀ p, p ∈ g → w_pos p + K_p * a_pos p = B_p + s_p * a_pos p + q_p * total g a_pos
  above_p : K_p * SelectionTerm.concord (SelectionLevels.whole gs_pos) a_pos a_pos <
    s_p * SelectionTerm.concord (SelectionLevels.whole gs_pos) a_pos a_pos +
      m_p * q_p * SelectionLevels.concordAmong gs_pos a_pos a_pos
  L_a : Flow X_l X_l
  W_a : Web X_l X_l
  acting : L_a.Acting W_a
  G_a : SelectionTerm.Generations X_l
  descended : SelectionTerm.Flow.Descended L_a W_a G_a
  lgs : List (List X_l)
  listed : SelectionLevels.whole lgs = G_a.family 0
  exact_a : ∀ t, SelectionTerm.Exact (G_a.family t) (G_a.kids t) (G_a.amount t) (G_a.amount (t + 1))
  v_a : List X_l → Nat
  founded : ∀ g, g ∈ lgs → ∀ p, p ∈ g → G_a.amount 0 p = v_a g
  t_a : Nat
  inactive : ∀ g h, g ∈ lgs → h ∈ lgs → v_a h < v_a g →
    ∀ p, p ∈ SelectionLevels.lineage G_a h t_a → ¬ W_a.active t_a p
  g_a : List X_l
  h_a : List X_l
  mg : g_a ∈ lgs
  mh : h_a ∈ lgs
  less_a : v_a h_a < v_a g_a
  p_a : X_l
  q_a : X_l
  mp : p_a ∈ SelectionLevels.lineage G_a g_a t_a
  mq : q_a ∈ SelectionLevels.lineage G_a h_a t_a
  leaves : 0 < G_a.offspringNumber t_a p_a
  sys_mf : ScopeDynamics.MutualFateSystem F_n C_n K_n F_w C_w K_w Y_l
  gs_neg : List (List α)
  w_neg : α → Nat
  a_neg : α → Nat
  B_n : Nat
  s_n : Nat
  q_n : Nat
  K_n' : Nat
  m_n : Nat
  equal_n : ∀ g, g ∈ gs_neg → g.length = m_n
  returns_n : ∀ g, g ∈ gs_neg → ∀ p, p ∈ g → w_neg p + K_n' * a_neg p = B_n + s_n * a_neg p + q_n * total g a_neg
  below_n : s_n * SelectionTerm.concord (SelectionLevels.whole gs_neg) a_neg a_neg +
    m_n * q_n * SelectionLevels.concordAmong gs_neg a_neg a_neg <
    K_n' * SelectionTerm.concord (SelectionLevels.whole gs_neg) a_neg a_neg
  nc : ScopeDynamics.NarrowCoalition F_n C_n K_n
  nl : ScopeDynamics.NarrowLineage X_l nc.sub

/-- Bundled regime specification for course-menu widening Nash obstruction and reciprocal-gate
restoration (`Becoming.EndogenousOrder`). -/
structure CoalitionNashGateSpec : Type 1 where
  Act_g : Type
  F_g : Type
  C_g : Type
  CR : EndogenousOrder.CourseRealization Act_g F_g C_g
  acts_g : List Act_g
  narrow_g : Act_g → Bool
  wide_g : Act_g → Bool
  r₀ : Act_g
  d₀ : Act_g
  rMem : r₀ ∈ acts_g
  dMem : d₀ ∈ acts_g
  apart : d₀ ≠ r₀
  narrow_spec : ∀ x, narrow_g x = true ↔ x = r₀
  wide_spec : ∀ x, wide_g x = true ↔ x = r₀ ∨ x = d₀
  rr_adm₁ : ∀ t, t ≤ CR.horizon → (CR.web r₀ r₀).active t CR.form₁ ∧
    (CR.web r₀ r₀).Admits ((CR.web r₀ r₀).level t) t CR.form₁
  rr_adm₂ : ∀ t, t ≤ CR.horizon → (CR.web r₀ r₀).active t CR.form₂ ∧
    (CR.web r₀ r₀).Admits ((CR.web r₀ r₀).level t) t CR.form₂
  T_u1 : Nat
  T_u2 : Nat
  T_c : Nat
  T_rd : Nat
  T_dr : Nat
  tu1_le : T_u1 ≤ CR.horizon
  tu2_le : T_u2 ≤ CR.horizon
  tc_le : T_c ≤ CR.horizon
  dr_adm₁ : ∀ t, t ≤ T_u1 → (CR.web d₀ r₀).active t CR.form₁ ∧
    (CR.web d₀ r₀).Admits ((CR.web d₀ r₀).level t) t CR.form₁
  rd_adm₂ : ∀ t, t ≤ T_u2 → (CR.web r₀ d₀).active t CR.form₂ ∧
    (CR.web r₀ d₀).Admits ((CR.web r₀ d₀).level t) t CR.form₂
  tempt₁ : (CR.horizon + 1) * CR.stepYield₁ r₀ < (T_u1 + 1) * CR.stepYield₁ d₀
  tempt₂ : (CR.horizon + 1) * CR.stepYield₂ r₀ < (T_u2 + 1) * CR.stepYield₂ d₀
  dd_adm₁ : ∀ t, t ≤ T_c → (CR.web d₀ d₀).active t CR.form₁ ∧
    (CR.web d₀ d₀).Admits ((CR.web d₀ d₀).level t) t CR.form₁
  dd_cut₁ : ∀ t, T_c < t → ¬ ((CR.web d₀ d₀).active t CR.form₁ ∧
    (CR.web d₀ d₀).Admits ((CR.web d₀ d₀).level t) t CR.form₁)
  dd_adm₂ : ∀ t, t ≤ T_c → (CR.web d₀ d₀).active t CR.form₂ ∧
    (CR.web d₀ d₀).Admits ((CR.web d₀ d₀).level t) t CR.form₂
  dd_cut₂ : ∀ t, T_c < t → ¬ ((CR.web d₀ d₀).active t CR.form₂ ∧
    (CR.web d₀ d₀).Admits ((CR.web d₀ d₀).level t) t CR.form₂)
  rd_cut₁ : ∀ t, T_rd < t → ¬ ((CR.web r₀ d₀).active t CR.form₁ ∧
    (CR.web r₀ d₀).Admits ((CR.web r₀ d₀).level t) t CR.form₁)
  dr_cut₂ : ∀ t, T_dr < t → ¬ ((CR.web d₀ r₀).active t CR.form₂ ∧
    (CR.web d₀ r₀).Admits ((CR.web d₀ r₀).level t) t CR.form₂)
  overtaken₁ : (T_rd + 1) * CR.stepYield₁ r₀ < (T_c + 1) * CR.stepYield₁ d₀
  overtaken₂ : (T_dr + 1) * CR.stepYield₂ r₀ < (T_c + 1) * CR.stepYield₂ d₀
  drop₁ : (T_c + 1) * CR.stepYield₁ d₀ < (CR.horizon + 1) * CR.stepYield₁ r₀
  drop₂ : (T_c + 1) * CR.stepYield₂ d₀ < (CR.horizon + 1) * CR.stepYield₂ r₀
  gated : EndogenousOrder.CourseRealization Act_g F_g C_g
  g_rr_adm₁ : ∀ t, t ≤ gated.horizon → (gated.web r₀ r₀).active t gated.form₁ ∧
    (gated.web r₀ r₀).Admits ((gated.web r₀ r₀).level t) t gated.form₁
  g_rr_adm₂ : ∀ t, t ≤ gated.horizon → (gated.web r₀ r₀).active t gated.form₂ ∧
    (gated.web r₀ r₀).Admits ((gated.web r₀ r₀).level t) t gated.form₂
  g_rd_adm₁ : ∀ t, t ≤ gated.horizon → (gated.web r₀ d₀).active t gated.form₁ ∧
    (gated.web r₀ d₀).Admits ((gated.web r₀ d₀).level t) t gated.form₁
  g_dr_adm₂ : ∀ t, t ≤ gated.horizon → (gated.web d₀ r₀).active t gated.form₂ ∧
    (gated.web d₀ r₀).Admits ((gated.web d₀ r₀).level t) t gated.form₂
  T_gate : Nat
  g_dr_cut₁ : ∀ t, T_gate < t → ¬ ((gated.web d₀ r₀).active t gated.form₁ ∧
    (gated.web d₀ r₀).Admits ((gated.web d₀ r₀).level t) t gated.form₁)
  g_rd_cut₂ : ∀ t, T_gate < t → ¬ ((gated.web r₀ d₀).active t gated.form₂ ∧
    (gated.web r₀ d₀).Admits ((gated.web r₀ d₀).level t) t gated.form₂)
  g_dd_cut₁ : ∀ t, T_gate < t → ¬ ((gated.web d₀ d₀).active t gated.form₁ ∧
    (gated.web d₀ d₀).Admits ((gated.web d₀ d₀).level t) t gated.form₁)
  g_dd_cut₂ : ∀ t, T_gate < t → ¬ ((gated.web d₀ d₀).active t gated.form₂ ∧
    (gated.web d₀ d₀).Admits ((gated.web d₀ d₀).level t) t gated.form₂)
  restored₁ : (T_gate + 1) * gated.stepYield₁ d₀ < (gated.horizon + 1) * gated.stepYield₁ r₀
  restored₂ : (T_gate + 1) * gated.stepYield₂ d₀ < (gated.horizon + 1) * gated.stepYield₂ r₀

/-- Bundled regime specification for `strictNonDrainGate`, vulnerability exclusion, predator drain,
and symmetric `careFieldGate` viability (`GenerativeViability.NonPossessiveSupport`). -/
structure CoalitionCareFieldSpec : Type where
  sp : GenerativeViability.SharedPoolParams
  hSpInit : sp.floor ≤ sp.R₀
  hSpSolo : sp.d₁ ≤ sp.Y
  R_v : Nat
  floor_v : Nat
  Y_v : Nat
  d1_v : Nat
  d_v : Nat
  c_v : Nat
  hVuln : c_v < d_v
  hFeas_v : floor_v + d1_v + d_v ≤ R_v + Y_v + c_v
  floor_p : Nat
  R0_p : Nat
  Y_p : Nat
  dBase_p : Nat
  dPred_p : Nat
  cPred_p : Nat
  hFloor_p : 0 < floor_p
  hPredOver : Y_p + cPred_p < dBase_p + dPred_p
  m_un : EvaluativeIndependence.ScopeContinuationModel
  hOutlay : 0 < m_un.downstreamSupport
  hNoRet : m_un.feedbackSupport = 0
  floor_f : Nat
  R0_f : Nat
  Y_f : Nat
  dBase_f : Nat
  vulnCap_f : Nat
  d_f : Nat
  c_f : Nat
  isVuln_f : Bool
  hInit_f : floor_f ≤ R0_f
  hSurplus_f : dBase_f + vulnCap_f ≤ Y_f
  m_med : EvaluativeIndependence.ScopeContinuationModel
  hMedRet : m_med.downstreamSupport < m_med.feedbackSupport

/-- **Open Reciprocal `careFieldGate` Coalition Phase Transition (`open_careFieldGate_coalition_phase_transition`):**
Cross-regime synthesis join across four bundled upstream coalition/gate specifications
(`CoalitionCommonsSpec`, `CoalitionAssortmentSpec`, `CoalitionNashGateSpec`, `CoalitionCareFieldSpec`),
joining all 12 L1 theorems across `Becoming.ScopeDynamics`, `Becoming.EndogenousOrder`, and
`GenerativeViability.NonPossessiveSupport` via direct proof-body calls. Each bundled spec stands for its own
upstream regime (this theorem synthesizes their combined structural landscape rather than claiming
a single common trajectory across all four regimes). -/
theorem open_careFieldGate_coalition_phase_transition
    (com : CoalitionCommonsSpec)
    (assort : CoalitionAssortmentSpec)
    (nash : CoalitionNashGateSpec)
    (cf : CoalitionCareFieldSpec) :
    (∃ T_end, ∀ t, T_end ≤ t → com.U_com.substrate t = 0) ∧
    (∀ t, com.P_rec.S_safe ≤ com.P_rec.substrate t) ∧
    (ScopeDynamics.UncoordCommonsWitness.commons.S₀ = ScopeDynamics.ReciprocalStabilityWitness.pool.S₀ ∧
      ∀ t, 8 ≤ ScopeDynamics.ReciprocalStabilityWitness.pool.substrate t) ∧
    Viability.Kernel
      (OpenComposition.closedProcess
        ((ScopeDynamics.OpenCompositionBridge.gatedDefectorComponent (com.P_rec.H_pre - com.P_rec.H_coop) 0 com.P_rec.T_gate).compose
          (ScopeDynamics.OpenCompositionBridge.coopComponent com.P_rec.H_coop))
        (OpenComposition.composeContract
          (ScopeDynamics.OpenCompositionBridge.gatedDefectorContract (com.P_rec.H_pre - com.P_rec.H_coop) 0 com.P_rec.T_gate (Nat.zero_le _))
          (ScopeDynamics.OpenCompositionBridge.coopContract com.P_rec.H_coop))
        (fun x => (ScopeDynamics.reciprocalObs (com.P_rec.S_safe + (com.P_rec.T_gate + 1) * com.P_rec.H_pre) () x, ()))
        ScopeDynamics.OpenCompositionBridge.openReciprocalChannel (fun _ e => com.P_rec.g (e ())) (fun _ _ => 0) (fun _ => True))
      (OpenComposition.closedGuard
        ((ScopeDynamics.OpenCompositionBridge.gatedDefectorComponent (com.P_rec.H_pre - com.P_rec.H_coop) 0 com.P_rec.T_gate).compose
          (ScopeDynamics.OpenCompositionBridge.coopComponent com.P_rec.H_coop))
        (OpenComposition.composeContract
          (ScopeDynamics.OpenCompositionBridge.gatedDefectorContract (com.P_rec.H_pre - com.P_rec.H_coop) 0 com.P_rec.T_gate (Nat.zero_le _))
          (ScopeDynamics.OpenCompositionBridge.coopContract com.P_rec.H_coop))
        (fun _ => com.P_rec.S_safe))
      (fun _ => com.P_rec.S₀, (com.P_rec.T_gate, ())) ∧
    (SelectionTerm.discord (SelectionLevels.whole assort.gs_pos) assort.w_pos assort.a_pos <
        SelectionTerm.concord (SelectionLevels.whole assort.gs_pos) assort.w_pos assort.a_pos ∧
     assort.G_a.Raises assort.t_a) ∧
    (SelectionTerm.concord (SelectionLevels.whole assort.gs_neg) assort.w_neg assort.a_neg <
        SelectionTerm.discord (SelectionLevels.whole assort.gs_neg) assort.w_neg assort.a_neg) ∧
    (∀ x y, EndogenousOrder.PureNash nash.CR.rank₁ nash.CR.rank₂ nash.wide_g nash.wide_g x y ↔ x = nash.d₀ ∧ y = nash.d₀) ∧
    (∀ x y, EndogenousOrder.PureNash nash.gated.rank₁ nash.gated.rank₂ nash.wide_g nash.wide_g x y ↔ x = nash.r₀ ∧ y = nash.r₀) ∧
    Viability.Kernel
      (GenerativeViability.SharedPoolProcess
        (GenerativeViability.strictNonDrainPoolStep cf.sp.floor cf.sp.Y cf.sp.d₁ cf.sp.d₂ cf.sp.c₂))
      (fun R => cf.sp.R₀ ≤ R ∧ cf.sp.floor ≤ R) cf.sp.R₀ ∧
    (GenerativeViability.postProposalHeadroomGate cf.R_v cf.floor_v cf.Y_v cf.d1_v cf.d_v cf.c_v = true ∧
     GenerativeViability.strictNonDrainGate cf.R_v cf.floor_v cf.Y_v cf.d1_v cf.d_v cf.c_v = false) ∧
    ((∃ t, t ≤ (cf.R0_p - cf.floor_p) / ((cf.dBase_p + cf.dPred_p) - (cf.Y_p + cf.cPred_p)) + 1 ∧
        GenerativeViability.sharedOrbitUncond ⟨cf.floor_p, cf.R0_p, cf.Y_p, cf.dBase_p, cf.dPred_p, cf.cPred_p⟩ t < cf.floor_p) ∧
     cf.m_un.wideContinuation < cf.m_un.narrowContinuation) ∧
    (Viability.Kernel
      (GenerativeViability.SharedPoolProcess
        (GenerativeViability.careFieldStep cf.floor_f cf.Y_f cf.dBase_f cf.vulnCap_f cf.d_f cf.c_f cf.isVuln_f))
      (fun R => cf.R0_f ≤ R ∧ cf.floor_f ≤ R) cf.R0_f ∧
     cf.m_med.narrowContinuation < cf.m_med.wideContinuation) := by
  have hUnc := ScopeDynamics.uncoordinated_myopic_invasion com.U_com
  have hRec := ScopeDynamics.reciprocal_coupling_stabilizes_scope com.P_rec
  have hCtr := ScopeDynamics.uncoord_vs_reciprocal_contrast
  have hOpen := ScopeDynamics.OpenCompositionBridge.reciprocal_open_compose_viable com.P_rec com.g_mono com.coop_le_pre com.gross_buffer
  have hAssort := EndogenousOrder.assorted_wide_scope_emerges assort.gs_pos assort.w_pos assort.a_pos assort.equal_p assort.returns_p
    assort.above_p assort.acting assort.descended assort.listed assort.exact_a assort.founded assort.inactive assort.mg assort.mh
    assort.less_a assort.mp assort.mq assort.leaves assort.sys_mf
  have hUnassort := EndogenousOrder.unassorted_myopic_trap assort.gs_neg assort.w_neg assort.a_neg assort.equal_n assort.returns_n
    assort.below_n assort.nc assort.nl
  have hNashObs := EndogenousOrder.course_menu_widening_nash_obstruction nash.CR nash.acts_g nash.narrow_g nash.wide_g
    nash.r₀ nash.d₀ nash.rMem nash.dMem nash.apart nash.narrow_spec nash.wide_spec nash.rr_adm₁ nash.rr_adm₂
    nash.tu1_le nash.tu2_le nash.tc_le nash.dr_adm₁ nash.rd_adm₂ nash.tempt₁ nash.tempt₂ nash.dd_adm₁ nash.dd_cut₁
    nash.dd_adm₂ nash.dd_cut₂ nash.rd_cut₁ nash.dr_cut₂ nash.overtaken₁ nash.overtaken₂ nash.drop₁ nash.drop₂
  have hNashRest := EndogenousOrder.reciprocal_gate_restores_viable_nash nash.gated nash.wide_g nash.r₀ nash.d₀ nash.wide_spec
    nash.g_rr_adm₁ nash.g_rr_adm₂ nash.g_rd_adm₁ nash.g_dr_adm₂ nash.g_dr_cut₁ nash.g_rd_cut₂ nash.g_dd_cut₁ nash.g_dd_cut₂
    nash.restored₁ nash.restored₂
  have hStrict := GenerativeViability.strictNonDrainGate_rejects_net_drain cf.sp cf.hSpInit cf.hSpSolo
  have hExcl := GenerativeViability.strictNonDrainGate_excludes_vulnerable_member cf.R_v cf.floor_v cf.Y_v cf.d1_v cf.d_v cf.c_v cf.hVuln cf.hFeas_v
  have hPred := GenerativeViability.unguarded_field_predator_drain_wall cf.floor_p cf.R0_p cf.Y_p cf.dBase_p cf.dPred_p cf.cPred_p
    cf.hFloor_p cf.hPredOver cf.m_un cf.hOutlay cf.hNoRet
  have hCare := GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    cf.floor_f cf.R0_f cf.Y_f cf.dBase_f cf.vulnCap_f cf.d_f cf.c_f cf.isVuln_f cf.hInit_f cf.hSurplus_f cf.m_med cf.hMedRet
  exact ⟨let ⟨T_e, hTe⟩ := hUnc.2.2; ⟨T_e, fun t ht => (hTe t ht).1⟩,
    hRec.2.1,
    ⟨hCtr.1, fun t => (hCtr.2.2.2.2.2.2.2.1 t).1⟩,
    hOpen,
    ⟨hAssort.1, hAssort.2.1⟩,
    hUnassort.1,
    hNashObs.2.2.1,
    hNashRest,
    hStrict.2.2.1,
    hExcl,
    hPred,
    ⟨hCare.2.2.2.2.1, hCare.2.2.2.2.2.2.1⟩⟩

/-- Solo healthy pool concern stage (`Entity := Unit`, `concerned _ := True`, shared pool reserve `R`,
individual floor `floor`). `Act := Bool` models guarded pool operation (`true`) vs. realizable
unguarded overdraw harm (`false`); `proc` admits only guarded `a = true` steps. -/
def careFieldSoloStage (floor R₀ Y dBase : Nat) : ConcernStage.{0} where
  base :=
    { State := Nat
      Act := Bool
      Obs := Nat
      Ctx := Unit
      proc := ⟨fun R a R' => a = true ∧ R' = (R + Y) - dBase⟩
      obs R := R
      anchorGuard R := floor ≤ R
      localGuard R := R₀ ≤ R
      reserve R := R
      floor _ := floor
      ifaceDraw _ := 0
      stepDraw _ _ := 0
      live _ R := floor ≤ R
      anchor_implies_floor _ h := h }
  Entity := Unit
  concerned _ := True
  entityFloor _ _ := floor
  entityReserve R _ := R
  harm _ a _ := a = false
  concern_guard_floor _ _ h _ := h

/-- Open reciprocal `careFieldGate` coalition concern stage (`Entity := Bool`: `false` is the
incumbent healthy member, `true` is the candidate member admitted iff `careFieldGate` accepts).
Both members draw on the shared pool reserve `R` (`entityReserve R _ := R`) with individual floors
(`entityFloor _ _ := floor`) and realizable unguarded-overdraw harm (`harm _ a _ := a = false`,
prevented by every guarded `a = true` transition of `proc`). -/
def careFieldCoalitionStage (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool) : ConcernStage.{0} where
  base :=
    { State := Nat
      Act := Bool
      Obs := Nat
      Ctx := Unit
      proc := ⟨fun R a R' =>
        a = true ∧ R' = GenerativeViability.careFieldStep floor Y dBase vulnCap d c isVuln R⟩
      obs R := R
      anchorGuard R := floor ≤ R
      localGuard R := R₀ ≤ R
      reserve R := R
      floor _ := floor
      ifaceDraw _ := 0
      stepDraw _ _ := 0
      live _ R := floor ≤ R
      anchor_implies_floor _ h := h }
  Entity := Bool
  concerned e :=
    if e then GenerativeViability.careFieldGate R₀ floor Y dBase vulnCap d c isVuln = true else True
  entityFloor _ _ := floor
  entityReserve R _ := R
  harm _ a _ := a = false
  concern_guard_floor _ _ h _ := h

/-- Open-loop care-field plant: `a = true` runs the guarded sustaining `careFieldStep`, while
`a = false` is an enabled unguarded overdraw step dropping the pool reserve to `0` (`< floor`).
`careFieldCoalitionStage.base.proc` is the guarded closed-loop sub-process (`a = true`). -/
def careFieldOpenProc (floor Y dBase vulnCap d c : Nat) (isVuln : Bool) : Process Nat Bool where
  step R a R' :=
    match a with
    | true => R' = GenerativeViability.careFieldStep floor Y dBase vulnCap d c isVuln R
    | false => R' = 0

/-- **Non-Sealing `careFieldGate` Concern Handoff (`careField_concern_handoff_admits_vulnerable_and_rejects_predator`):**
Expands `careFieldSoloStage` via a non-sealing `ConcernHandoff` into `careFieldCoalitionStage`
admitting a bounded temporarily vulnerable member (`isVuln = true, cV < dV ≤ cV + vulnCap`,
dynamical `OpenLoopHarmableEntity (careFieldOpenProc ...) true` where open-loop `a = false` drops
pool reserve `R₀ → 0 < floor`, while every guarded closed-loop step is harm-free) inside eternal
`Viability.Kernel` (`¬ ConcernSealing`, while `strictNonDrainGate` would reject them), AND
simultaneously rejects a healthy net-draining predator (`isVuln = false, cP < dP`) from the
coalition concern circle while keeping the field inside eternal `Viability.Kernel`. -/
theorem careField_concern_handoff_admits_vulnerable_and_rejects_predator
    (floor R₀ Y dBase vulnCap dV cV dP cP : Nat)
    (hFloorPos : 0 < floor)
    (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (hVulnNet : cV < dV) (hVulnCap : dV ≤ cV + vulnCap)
    (hPredNet : cP < dP) :
    let Csolo := careFieldSoloStage floor R₀ Y dBase
    let Cvuln := careFieldCoalitionStage floor R₀ Y dBase vulnCap dV cV true
    let Cpred := careFieldCoalitionStage floor R₀ Y dBase vulnCap dP cP false
    (∃ h : ConcernHandoff Csolo Cvuln R₀ R₀ 0,
      ¬ ConcernSealing h.pullback ∧
      Cvuln.concerned true ∧
      OpenLoopHarmableEntity (C := Cvuln) (careFieldOpenProc floor Y dBase vulnCap dV cV true) true ∧
      (∀ R a R', Cvuln.base.proc.step R a R' → ∀ e, ¬ Cvuln.harm R a e) ∧
      Viability.Kernel Cvuln.base.proc Cvuln.base.fullGuard R₀) ∧
    (GenerativeViability.strictNonDrainGate R₀ floor Y dBase dV cV = false) ∧
    (¬ Cpred.concerned true ∧
     (∀ R : Nat, GenerativeViability.careFieldGate R floor Y dBase vulnCap dP cP false = false) ∧
     Viability.Kernel Cpred.base.proc Cpred.base.fullGuard R₀) := by
  let Csolo := careFieldSoloStage floor R₀ Y dBase
  let Cvuln := careFieldCoalitionStage floor R₀ Y dBase vulnCap dV cV true
  let Cpred := careFieldCoalitionStage floor R₀ Y dBase vulnCap dP cP false
  let mW : EvaluativeIndependence.ScopeContinuationModel := ⟨5, 1, 2, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))⟩
  have hMed : mW.downstreamSupport < mW.feedbackSupport := Nat.lt_succ_self 1
  have hV := GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    floor R₀ Y dBase vulnCap dV cV true hInit hSurplus mW hMed
  have hP := GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    floor R₀ Y dBase vulnCap dP cP false hInit hSurplus mW hMed
  have hLiftReach : ∀ (step : Nat → Nat) (R₁ R₂ : Nat),
      Reach ⟨fun s (a : Bool) s' => a = true ∧ s' = step s⟩ R₁ R₂ →
      Reach (GenerativeViability.SharedPoolProcess step) R₁ R₂ := by
    intro step R₁ R₂ ⟨w, hTr⟩
    induction hTr with
    | nil _ => exact Reach.refl _ _
    | cons hStep _ ih =>
      exact Reach.trans (Reach.of_step (a := ()) ⟨trivial, hStep.2⟩) ih
  have hAdmit : GenerativeViability.careFieldGate R₀ floor Y dBase vulnCap dV cV true = true :=
    hV.2.1 rfl hVulnCap R₀ (Nat.le_refl R₀)
  have hRejPred : ∀ R : Nat, GenerativeViability.careFieldGate R floor Y dBase vulnCap dP cP false = false :=
    fun R => (hP.2.2.1 rfl hPredNet R).1
  have hKernVuln : Viability.Kernel Cvuln.base.proc Cvuln.base.fullGuard R₀ := by
    intro R hReach
    have hK := hV.2.2.2.2.1 R (hLiftReach _ R₀ R hReach)
    exact ⟨hK.2, hK.1⟩
  have hKernPred : Viability.Kernel Cpred.base.proc Cpred.base.fullGuard R₀ := by
    intro R hReach
    have hK := hP.2.2.2.2.1 R (hLiftReach _ R₀ R hReach)
    exact ⟨hK.2, hK.1⟩
  have hHeadV : floor + dBase + dV ≤ R₀ + Y + cV := ((hV.1 R₀).mp hAdmit).1
  have hStrictRej : GenerativeViability.strictNonDrainGate R₀ floor Y dBase dV cV = false :=
    (GenerativeViability.strictNonDrainGate_excludes_vulnerable_member R₀ floor Y dBase dV cV hVulnNet hHeadV).2
  let pb : ConcernPullback Csolo Cvuln :=
    { basePullback :=
        { projState := fun R => R
          anchor_guard := fun _ h => h
          anchor_floor := fun _ => Nat.le_refl floor }
      embedEntity := fun _ => false
      embed_inj := fun () () _ => rfl
      concern_monotone := fun _ _ => trivial
      entity_floor_le := fun _ _ => Nat.le_refl floor
      entity_reserve_le := fun R _ => Nat.le_refl R
      harm_pullback := fun _ _ hRisk => hRisk }
  let hHandoff : ConcernHandoff Csolo Cvuln R₀ R₀ 0 :=
    { baseHandoff :=
        { pullback := pb.basePullback
          proj_source := rfl
          afford_switch := (Nat.add_zero floor).symm ▸ hInit
          reserve_after_switch := (Nat.zero_add R₀).symm ▸ Nat.le_refl R₀
          headroom_cone := ⟨true, (Nat.add_zero (floor + 0)).symm ▸ ((Nat.add_zero floor).symm ▸ hInit)⟩
          target_cert := Viability.kernel_iff_certificate.mp hKernVuln }
      pullback := pb
      pullback_agree := rfl }
  have hNotSeal : ¬ ConcernSealing hHandoff.pullback := fun hSeal =>
    match hSeal true hAdmit with
    | ⟨_, _, hEq⟩ => Bool.noConfusion hEq
  have hOpenHarmVuln : OpenLoopHarmableEntity (C := Cvuln)
      (careFieldOpenProc floor Y dBase vulnCap dV cV true) true :=
    ⟨fun _ a _ ⟨hAct, hStep⟩ => by subst hAct; exact hStep,
     ⟨R₀, false, (0 : Nat), ⟨hInit, Nat.le_refl R₀⟩, rfl, rfl, hFloorPos⟩⟩
  have hGuardedNoHarm : ∀ R a R', Cvuln.base.proc.step R a R' → ∀ e, ¬ Cvuln.harm R a e :=
    fun _ _ _ hStep _ hHarm => Bool.noConfusion (hStep.1.symm.trans hHarm)
  have hPredNotConc : ¬ Cpred.concerned true := fun hT =>
    Bool.noConfusion ((hRejPred R₀).symm.trans hT)
  exact ⟨⟨hHandoff, hNotSeal, hAdmit, hOpenHarmVuln, hGuardedNoHarm, hKernVuln⟩, hStrictRej, ⟨hPredNotConc, hRejPred, hKernPred⟩⟩

/-- Combined multi-scale concern witness pairing `ConcernEmergenceWitness` with W3 condensation
and `GenerativeViability.NonPossessiveSupportWitnessParams`. -/
structure ScaleConcernWitness : Type 2 where
  coreWitness : ConcernEmergenceWitness
  loveParams : GenerativeViability.NonPossessiveSupportWitnessParams

/-- Two conjuncts on the witness, `ConcernKeptNonSealingEntitiesGrow w.coreWitness` and
`GenerativeViability.CareKeepsFloorsOnlyEnablingSurvivesExit w.loveParams`, plus two closed facts at the fixed W3
stages that do not depend on `w`: the `w3HarmMacroStage` viability kernel holds at
`(w3BlockT, (5, 3))`, and `w3MacroToNextHandoff.pullback` is not `ConcernSealing`. -/
def ScaleConcernKeptNonSealingEntitiesGrow (w : ScaleConcernWitness) : Prop :=
  ConcernKeptNonSealingEntitiesGrow w.coreWitness ∧
  GenerativeViability.CareKeepsFloorsOnlyEnablingSurvivesExit w.loveParams ∧
  Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockT, (5, 3)) ∧
  ¬ ConcernSealing w3MacroToNextHandoff.pullback

def canonicalScaleConcernWitness : ScaleConcernWitness where
  coreWitness := canonicalConcernWitness
  loveParams := GenerativeViability.witnessNonPossessiveSupportParams

/-- `ScaleConcernKeptNonSealingEntitiesGrow` holds at `canonicalScaleConcernWitness`, whose core
witness is `canonicalConcernWitness` and whose non-possessive-support parameters are
`GenerativeViability.witnessNonPossessiveSupportParams`. -/
theorem scaleConcernKeptNonSealingEntitiesGrow_canonical :
    ScaleConcernKeptNonSealingEntitiesGrow canonicalScaleConcernWitness :=
  ⟨concernKeptNonSealingEntitiesGrow_towerStep,
   GenerativeViability.careKeepsFloorsOnlyEnablingSurvivesExit_witness,
   w3_micro_to_nextScale_concern_chain.2.1,
   w3_micro_to_nextScale_concern_chain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Multi-Scale Concern Evaluative Firewall (`scaleConcern_evaluative_firewall`):**
Directly joins `concernEmergence_evaluative_firewall` AND `GenerativeViability.nonPossessiveSupport_evaluative_firewall`,
plus proves `ScaleConcernKeptNonSealingEntitiesGrow` entails NONE of `Unrestricted`, `NonWindowMyopic`,
`BothSupported` preference, or either direction of symmetric stochastic risk attitude. -/
theorem scaleConcern_evaluative_firewall {Pos F : Type} (p : Pos) (f : F)
    (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f') (T N K : Nat) :
    (ScaleConcernKeptNonSealingEntitiesGrow canonicalScaleConcernWitness ∧
      ConcernKeptNonSealingEntitiesGrow canonicalConcernWitness ∧
      GenerativeViability.CareKeepsFloorsOnlyEnablingSurvivesExit GenerativeViability.witnessNonPossessiveSupportParams) ∧
    (¬ (∀ (w : ScaleConcernWitness) (sig : Pos → Nat → F → Prop),
        ScaleConcernKeptNonSealingEntitiesGrow w → Unrestricted sig) ∧
     ¬ (∀ (w : ConcernEmergenceWitness) (sig : Pos → Nat → F → Prop),
        ConcernKeptNonSealingEntitiesGrow w → Unrestricted sig) ∧
     ¬ (∀ (lp : GenerativeViability.NonPossessiveSupportWitnessParams) (sig : Pos → Nat → F → Prop),
        GenerativeViability.CareKeepsFloorsOnlyEnablingSurvivesExit lp → Unrestricted sig)) ∧
    (¬ (∀ (w : ScaleConcernWitness) (wt : Pos → Nat → F → Nat),
        ScaleConcernKeptNonSealingEntitiesGrow w →
        EvaluativeIndependence.PositiveWeight wt →
        EvaluativeIndependence.NonWindowMyopic wt T N K)) ∧
    (¬ (∀ (w : ScaleConcernWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile → EvaluativeIndependence.TwoPartyProfile → Prop),
        ScaleConcernKeptNonSealingEntitiesGrow w →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b → ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
     ¬ (∀ (w : ScaleConcernWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        ScaleConcernKeptNonSealingEntitiesGrow w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
     ¬ (∀ (w : ScaleConcernWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        ScaleConcernKeptNonSealingEntitiesGrow w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) := by
  have hCoreFw := concernEmergence_evaluative_firewall p f region outside T N K
  have hLoveFw := GenerativeViability.nonPossessiveSupport_evaluative_firewall p f region outside T N K
  have hInh := scaleConcernKeptNonSealingEntitiesGrow_canonical
  have hNotUnrScale : ¬ (∀ (w : ScaleConcernWitness) (sig : Pos → Nat → F → Prop),
      ScaleConcernKeptNonSealingEntitiesGrow w → Unrestricted sig) :=
    (EvaluativeIndependence.independent_of_dynamics
      (D := ScaleConcernWitness) (V := Pos → Nat → F → Prop) ScaleConcernKeptNonSealingEntitiesGrow).cannot_entail
      (Target := Unrestricted) (v := fun _ _ _ => True) hInh
      (v₀ := fun _ _ _ => False) (fun u => u (p, 0, f))
  have hNotMyop := EvaluativeIndependence.nonWindowMyopic_not_entails
    (Pos := Pos) (F := F) hInh T N K
  have hNotBoth := (EvaluativeIndependence.bothSupported_preference_not_entails hInh).2
  have hNotRisk := EvaluativeIndependence.risk_attitude_not_entails_both hInh
  exact ⟨⟨hInh, hCoreFw.1.1, hLoveFw.1.1⟩,
    ⟨hNotUnrScale, hCoreFw.2.2.1.2, fun h => hLoveFw.2.1 (fun lp hL sig => h lp sig hL)⟩,
    hNotMyop,
    ⟨hNotBoth, hNotRisk.1, hNotRisk.2⟩⟩

/-! ## W3 return paths and successor observations (Phase L2) -/

/-- Under W3's harm-aware selector a second update reverses the first. Hence every finite
closed-loop path has a return path, including paths on which FF and FT exchange places. -/
theorem w3_closed_paths_return (x : Bool × Bool) :
    ReturnsAlong (fun s t => t = w3Next s (w3OptAct s)) x := by
  intro y path
  apply WithinClosure.symm _ path
  intro ⟨a, b⟩ _ step
  subst step
  cases a <;> cases b <;> rfl

/-- Actions A and C distinguish precisely the three W3 harm blocks. Reading both after a
transition determines a unique successor block even when two micro successors share its profile. -/
theorem w3_unique_successor_harm_profile (s : Bool × Bool) (a : W3Act) :
    let next := w3Next s a
    ∃ b : MacroBlock dom4 w3HarmEq,
      (w3HarmB b.rep .actA, w3HarmB b.rep .actC) =
        (w3HarmB next .actA, w3HarmB next .actC) ∧
      ∀ d : MacroBlock dom4 w3HarmEq,
        (w3HarmB d.rep .actA, w3HarmB d.rep .actC) =
          (w3HarmB next .actA, w3HarmB next .actC) → d = b := by
  let profile (x : Bool × Bool) := (w3HarmB x .actA, w3HarmB x .actC)
  have identifies (x y : Bool × Bool) : profile x = profile y ↔ w3HarmEq x y = true := by
    rcases x with ⟨p,q⟩
    rcases y with ⟨r,t⟩
    cases p <;> cases q <;> cases r <;> cases t <;> decide
  let next := w3Next s a
  let q := condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4
  refine ⟨q next, ((identifies next (q next).rep).mpr
    (condense_rep_equiv _ _ w3HarmEq_equiv mem_dom4 next)).symm, ?_⟩
  intro d hd
  exact (condense_rep _ _ w3HarmEq_equiv mem_dom4 d).symm.trans
    ((condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 _ _).mpr ((identifies _ _).mp hd))

/-! ## Comparing responses with several outcomes (Phase L2) -/

/-- Hoare lifting of an outcome comparison. Each outcome of b is exceeded by some outcome of a. -/
def HoareBetter {S A C : Type} (F : Frame S A C) (better : S → S → Prop) (s : S) (a b : A) :
    Prop := ∀ y, F.P.step s b y → ∃ x, F.P.step s a x ∧ better x y

/-- Every unanimous comparison between live responses is also a Hoare comparison. -/
theorem hoareBetter_of_unanimous {S A C : Type} {F : Frame S A C} {better : S → S → Prop}
    {s : S} {a b : A} (live : Enabled F.P s a) (unanimous : LiftBetter F better s a b) :
    HoareBetter F better s a b :=
  fun y hy => match live with
    | ⟨x, hx⟩ => ⟨x, hx, unanimous x hx y hy⟩

/-- Transitivity is inherited by chaining witnesses, just as LiftBetter.trans chains through a
live middle response. -/
theorem HoareBetter.trans {S A C : Type} {F : Frame S A C} {better : S → S → Prop}
    {s : S} {a b c : A} (transitive : ∀ {x y z}, better x y → better y z → better x z)
    (ab : HoareBetter F better s a b) (bc : HoareBetter F better s b c) :
    HoareBetter F better s a c :=
  fun z hz => match bc z hz with
    | ⟨y, hy, hyz⟩ => match ab y hy with
      | ⟨x, hx, hxy⟩ => ⟨x, hx, transitive hxy hyz⟩

/-- Both lifts recover the same outcome comparison for every pair of singleton responses. -/
theorem outcome_lifts_agree_on_singletons {S A C : Type} {F : Frame S A C} (better : S → S → Prop)
    {s x y : S} {a b : A} (ha : ∀ t, F.P.step s a t ↔ t = x)
    (hb : ∀ t, F.P.step s b t ↔ t = y) :
    (LiftBetter F better s a b ↔ better x y) ∧ (HoareBetter F better s a b ↔ better x y) := by
  have ax := (ha x).2 rfl
  have by' := (hb y).2 rfl
  have unanimous (h : better x y) : LiftBetter F better s a b := by
    intro u hu v hv
    exact (ha u).1 hu ▸ (hb v).1 hv ▸ h
  refine ⟨⟨fun all => all x ax y by', unanimous⟩, ⟨?_, fun h =>
    hoareBetter_of_unanimous ⟨x, ax⟩ (unanimous h)⟩⟩
  intro lifted
  obtain ⟨u, hu, huy⟩ := lifted y by'
  exact (ha u).1 hu ▸ huy

/-- In the existing mixed/high frame, outcome 4 beats 3 while outcome 0 falls below 3.
Singleton agreement and preservation of unanimous comparisons leave the lifts distinct. -/
theorem mixed_high_separates_outcome_lifts :
    HoareBetter LiftModel.frame LiftModel.larger 0 .mixed .high ∧
    ¬ LiftBetter LiftModel.frame LiftModel.larger 0 .mixed .high := by
  refine ⟨?_, LiftModel.some_outcome_does_not_lift.2.1⟩
  intro y hy
  obtain ⟨_, rfl⟩ := hy
  exact ⟨4, ⟨rfl, Or.inr rfl⟩, Nat.lt_succ_self 3⟩

end ConcernEmergence.ScaleConcern
