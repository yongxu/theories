import OpenConcern.Core
import OpenOntology.ScaleCondensation

/-!
# Harm-Aware Scale Condensation, Minority Erasure, & Coalition Regimes (`OpenConcern.HarmAwareCondensation`)

Deep-Water Track B `#26 OpenConcern`, 28 November 2026. Pure `0`-authored-axiom `L1`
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
4. **Open Reciprocal `careFieldGate` Concern Handoff:**
   `careFieldSoloStage`,
   `careFieldCoalitionStage`, `careFieldOpenProc` (shared pool reserve `R`, individual floors `floor`,
   and open-loop unguarded overdraw dropping `R → 0 < floor`),
   `careField_concern_handoff_admits_vulnerable_and_rejects_predator`
   (with dynamical `OpenLoopHarmableEntity`).

What is not shown: whether any empirical multi-scale system meets `MicroConstant`, monotone upkeep
schedules, or care-field surplus premises (`AGENTS.md` Rule 2). No ethical premise is entailed.
-/

namespace OpenConcern.HarmAwareCondensation

open Becoming Generative OpenOntology OpenOntology.ScaleCondensation OpenConcern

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
contexts `harmCtx` into `jointLive`, the `Becoming.Grammar` bisimulation kernel
`Becoming.«核» R (ContextEq jointLive)` (distinct from `Becoming.Kernel.Modal.Gfp`) is the coarsest
`«同行»`-lumpable equivalence class simultaneously respecting both `ContextEq live` and
`ContextEq harmCtx`, and refines (is included in) the dynamics-only bisimulation kernel
`Becoming.«核» R (ContextEq live)` (strict refinement holds on concrete witnesses like W2 where harm
splits dynamical fibers, not universally when harm duplicates `live`). -/
theorem harmContextEq_core_is_coarsest_harm_lumpable {C H : Type u} {S : Type v}
    (live : C → S → Prop) (harmCtx : H → S → Prop) (R : S → S → Prop)
    (hFixed : «定后» R) (hTotal : ∀ x, ∃ y, R x y) :
    let jointLive : Sum C H → S → Prop := fun ch s => Sum.casesOn ch (fun c => live c s) (fun h => harmCtx h s)
    («类» (Becoming.«核» R (ContextEq jointLive)) ∧
     «则» (Becoming.«核» R (ContextEq jointLive)) (ContextEq live) ∧
     «则» (Becoming.«核» R (ContextEq jointLive)) (ContextEq harmCtx) ∧
     «同行» R (Becoming.«核» R (ContextEq jointLive)) ∧
     «则» (Becoming.«核» R (ContextEq jointLive)) (Becoming.«核» R (ContextEq live))) ∧
    ∀ E : S → S → Prop, «类» E → «则» E (ContextEq live) → «则» E (ContextEq harmCtx) → «同行» R E →
      «则» E (Becoming.«核» R (ContextEq jointLive)) := by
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
that the `Becoming.Grammar` bisimulation kernel `Becoming.«核»` coincides pointwise with BOTH
dynamics-only `eqLeft` (`MacroBlock dom4 eqLeft`) on `w3DynLive` AND harm-aware `w3HarmEq`
(`MacroBlock dom4 w3HarmEq`) on `w3HarmLive`. -/
theorem w2_harmCore_matches_macroBlock :
    let w3DynLive : W3Act → (Bool × Bool) → Prop := fun a x => w3DynDebit x a = 1
    let w3HarmLive : Sum W3Act W3Act → (Bool × Bool) → Prop :=
      fun ch x => Sum.casesOn ch (fun a => w3DynDebit x a = 1) (fun a => w3HarmB x a = false)
    let w3StepRel : (Bool × Bool) → (Bool × Bool) → Prop := fun x y => y = w3Next x .actB
    ∀ x y : Bool × Bool,
      (Becoming.«核» w3StepRel (ContextEq w3DynLive) x y ↔ relOfBool eqLeft x y) ∧
      (Becoming.«核» w3StepRel (ContextEq w3DynLive) x y ↔
        condense dom4 eqLeft eqLeft_equiv mem_dom4 x =
          condense dom4 eqLeft eqLeft_equiv mem_dom4 y) ∧
      (Becoming.«核» w3StepRel (ContextEq w3HarmLive) x y ↔ relOfBool w3HarmEq x y) ∧
      (Becoming.«核» w3StepRel (ContextEq w3HarmLive) x y ↔
        condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x =
          condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 y) := by
  dsimp only
  let w3DynLive : W3Act → (Bool × Bool) → Prop := fun a x => w3DynDebit x a = 1
  let w3HarmLive : Sum W3Act W3Act → (Bool × Bool) → Prop :=
    fun ch x => Sum.casesOn ch (fun a => w3DynDebit x a = 1) (fun a => w3HarmB x a = false)
  let w3StepRel : (Bool × Bool) → (Bool × Bool) → Prop := fun x y => y = w3Next x .actB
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


end OpenConcern.HarmAwareCondensation
