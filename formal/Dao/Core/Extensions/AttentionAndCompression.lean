import Dao.Core.Meta
import Dao.Core.Kernel.Observation
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries

set_option genInjectivity false

/-!
# Attention as Reading Slices, Compression as a Cached Token

**Main theorem.** `focusEmergesAtIntersection`: a list of slices whose joint fiber is trivial separates every pair of states, refuting certificates closed under any single slice that splits a target predicate while admitting an exact certificate on the joint fiber.

(`Dao.Core.Extensions.AttentionAndCompression`)

Pure, domain-agnostic facts about one model, in 7 groups: attention
is a list of slices, focus is the set of states they leave together, compression is a cached token:

1. **Attention & Focus as Orthogonal Slice Intersection:**
   - `sliceIntersectionMonotone`: adding slices monotonically narrows the residual focal fiber.
   - `redundantSliceAddsNoFocus`: repeating or factoring a slice through an existing cut adds zero
     focal sharpness.
   - `orthogonalSliceRefinesFocus` (`@[pillar P1 construction]`): an orthogonal slice that splits
     a currently merged pair strictly sharpens focus.
   - `focusEmergesAtIntersection` (`@[pillar P1 construction, analogous_to Dao.Core.Kernel.Observation.wideningRefinesSeparates]`):
     a sharp focal point `t = s` emerges at the intersection of slices whose joint kernel is
     trivial, strictly refining any single slice `i ∈ dims` that splits a target predicate.
   - `triSliceFocalEmergenceWitness`: finite witness on `Bool × Bool × Bool` proving
     every 1-axis slice merges distinct states, every 2-axis subset still leaves ambiguity, and
     all 3 orthogonal axes pin down `t = s`.
2. **Non-Dual Cut-Relativity of Partial Focus:**
   - `focusIsCutRelative` (`@[pillar P3 construction]`): on the same `Bool × Bool × Bool`
     substrate, partial cut subsets `[axis0, axis1]` and `[axis1, axis2]` yield mutually
     incomparable focal fibers (whereas any joint-trivial basis collapses to identity `t = s`).
3. **Dual Modes of Attention (Zoom-In Intersection vs. Zoom-Out Polarity Spanning):**
   - `attentionZoomInVsZoomOutDuality` (`@[pillar P4 construction]`): intersection isolates overlap
     while excluding both poles of a `ConjugateAxisWitness`, whereas polar spanning holds both
     conjugate poles simultaneously.
4. **A Cached Token That Merges Exactly What Its Slices Merge, and Its Assumed Cost:**
   - `onlineSliceEvalCost` / `compiledLookupCost` & `compressionPreservesExactFocusAtUnitCost`
     (`@[pillar P2 construction]`): in the lossless `CompiledToken` regime (`Dims.length ≥ 2`),
     compiled token lookup matches `focusFiber C.family C.dims` and costs less than online
     multi-slice evaluation. A lookup costs one unit by definition, every slice is assumed to
     cost at least that unit, and building the token is not counted.
     `compiledTwoSliceWitness` exhibits a non-vacuous `CompiledToken`.
   - `pigeonholeForcesLossyCompression` (`@[pillar P1 obstruction, refines Dao.Core.Structure.OrderAndCycles.natPigeonholeBounded]`):
     for any `C < M`, every encoding `Nat → Nat` into `< C` collides on two indices `< M`.
5. **The Fundamental Tradeoff (Automated Inattention & Bounded-Budget Necessity):**
   - `cachedCompressionInducesAutomatedInattention` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
     when world drift splits a constituent slice `d ∈ C.dims` of a `CompiledToken` (`FDrift.slice d s₁ ≠ FDrift.slice d s₂`)
     and `Viable` splits on `(s₁, s₂)` while pre-drift `C.family` agreed across `C.dims`,
     `C.token s₁ = C.token s₂` is derived from `C.exactFactor`, refuting all `C.token`-closed
     certificates and frozen decoders.
   - `compressionAttentionCapacityWall` (`@[pillar P2 obstruction]`) & `missingDimsCountLowerBound`:
     any online slice list of length `≤ B < N` omits at least `N - B` dimensions (`N - B ≤ countUncovered N dims`).
6. **Three Separate Cases (Token Alone, Token With One Slice, New Coordinate From a Given Probe):**
   - `decompressionRestoresLostDistinction` (`@[pillar P1 construction, refines Dao.Core.Kernel.Observation.wideningRefinesSeparates]`):
     when `Viable` factors via `(C.token u, FDrift.slice d u)` for drifted `d ∈ C.dims`,
     decompression explicitly constructs an exact `Closed` certificate, and `tokenDriftDecompressionWitness`
     exhibits an end-to-end witness where bare `C.token` fails and unpacking `(C.token, FDrift.slice d)` succeeds.
   - `allOldSlicesFailOnNovelSplit` & `novelSplitOpenedByProbe` (`@[pillar P4 construction, refines Dao.Core.Kernel.Openness.openByProbe]`):
     when a split occurs inside `focusFiber F dims s₁ s₂`, unpacking **any** subset `sub ⊆ dims`
     still refutes all `focusFiber F sub`-closed certificates, while `openByProbe`
     constructs a verified `OpenDimExtension` given a separating probe.
   - `cachedInattentionSplit` & `cachedCompressionOpensDimension` (P4 construction, instance of `Dao.Core.Kernel.Openness.openByProbeOfAgreeWitness`):
     the cached-compression blindspot plus one decidable `Viable`-probe is an instance of the
     `观盲 ⇄ 开维` mother lemma on the token stage; `staleTokenGenesisWitness` is a finite witness.
7. **Permanent Epistemic Firewall (`独 ⊭`):**
   - `budgetCapacitySelectionNeutrality` (`@[pillar P1 obstruction]`): constructive witness that
     the capacity wall leaves both `rangeFrom 0 B` and `rangeFrom 1 B` admissible, so capacity
     constraints alone never entail keeping dimension `0` (generic `验 ⊭` / `独 ⊭` live in
     `Dao.Core.Kernel.Boundaries`).
-/

namespace Dao.Core.Extensions.AttentionAndCompression

open Dao.Core.Kernel.Observation
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries

universe u v w z

/-! ## 1. Attention & Focus as Orthogonal Slice Intersection -/

/-- A family of observational slices indexed by `I` over state space `S` into `Obs`. -/
structure SliceFamily (S : Type u) (I : Type v) (Obs : Type w) where
  slice : I → S → Obs

/-- Two states `s` and `t` belong to the same focal fiber under slice list `dims` iff every
slice in `dims` assigns them the same observation. -/
def focusFiber {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) (s t : S) : Prop :=
  ∀ i, i ∈ dims → F.slice i t = F.slice i s

theorem focusFiber_refl {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) (s : S) :
    focusFiber F dims s s :=
  fun _ _ => rfl

theorem focusFiber_symm {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) {s t : S}
    (h : focusFiber F dims s t) : focusFiber F dims t s :=
  fun i hi => (h i hi).symm

theorem focusFiber_trans {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) {s t u : S}
    (h1 : focusFiber F dims s t) (h2 : focusFiber F dims t u) :
    focusFiber F dims s u :=
  fun i hi => (h2 i hi).trans (h1 i hi)

/-- **Slice Intersection Monotonicity:** adjoining any new slice `d` monotonically narrows
(or preserves) the focal equivalence fiber. -/
theorem sliceIntersectionMonotone {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (d : I) (dims : List I) (s t : S) :
    focusFiber F (d :: dims) s t → focusFiber F dims s t :=
  fun h i hi => h i (List.mem_cons_of_mem d hi)

/-- **Redundant Slice Lemma:** if slice `j` factors through an already-included slice `i ∈ dims`,
adding `j` adds zero focal sharpness. -/
theorem redundantSliceAddsNoFocus {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (j i : I) (dims : List I)
    (hi : i ∈ dims)
    (hFactors : ∀ x y : S, F.slice i x = F.slice i y → F.slice j x = F.slice j y)
    (s t : S) :
    focusFiber F (j :: dims) s t ↔ focusFiber F dims s t := by
  constructor
  · exact sliceIntersectionMonotone F j dims s t
  · intro hDims k hk
    cases hk with
    | head => exact hFactors t s (hDims i hi)
    | tail _ hk' => exact hDims k hk'

/-- **Orthogonal Slice Refines Focus (`orthogonalSliceRefinesFocus`, P1 construction, `0` axioms):**
if slice `j` separates two states `(s, t)` merged by `dims`, adjoining `j` strictly narrows the
focal fiber, preserves every `focusFiber F dims`-closed predicate, and refutes every coarse
`focusFiber F dims`-closed certificate for a property splitting `(s, t)`. -/
@[pillar P1 construction]
theorem orthogonalSliceRefinesFocus {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (j : I) (dims : List I)
    {s t : S} (hMerged : focusFiber F dims s t) (hSplit : F.slice j t ≠ F.slice j s)
    (P : S → Prop) (hPs : P s) (hnPt : ¬ P t) :
    (∀ x y, focusFiber F (j :: dims) x y → focusFiber F dims x y) ∧
    (¬ focusFiber F (j :: dims) s t) ∧
    (∀ cert : S → Prop, Closed (focusFiber F dims) cert →
      ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u))) := by
  refine ⟨fun x y h => sliceIntersectionMonotone F j dims x y h, fun hJ => ?_, fun cert hClosed => ?_⟩
  · exact hSplit (hJ j (List.mem_cons_self ..))
  · exact (agreeRefutesClosedCert (Agree := focusFiber F dims) (PropU := P)
      hMerged hPs hnPt cert hClosed).2.2

/-- **Focus Emerges at Intersection (`focusEmergesAtIntersection`, P1 construction, `0` axioms):**
when a family of slices `dims` has trivial joint kernel (`∀ x y, focusFiber F dims x y → x = y`),
the focal equivalence fiber collapses to exact identity `t = s`; moreover, for any predicate `P`,
`focusFiber F dims` strictly refines any coarser single-slice fiber `i ∈ dims` that merges a
`P`-splitting pair. -/
@[pillar P1 construction, analogous_to Dao.Core.Kernel.Observation.wideningRefinesSeparates]
theorem focusEmergesAtIntersection {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I)
    (hJoint : ∀ x y : S, focusFiber F dims x y → x = y) :
    (∀ s t : S, focusFiber F dims s t ↔ t = s) ∧
    (∀ (i : I) (P : S → Prop) {s t : S},
      i ∈ dims → F.slice i t = F.slice i s → P s → ¬ P t →
      (∀ cert : S → Prop, Closed (fun x y => F.slice i y = F.slice i x) cert →
        ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u))) ∧
      (∃ cert : S → Prop, Closed (focusFiber F dims) cert ∧ ∀ u, cert u ↔ P u)) := by
  refine ⟨fun s t => ⟨fun h => hJoint t s (focusFiber_symm F dims h), fun h => h ▸ focusFiber_refl F dims s⟩,
          fun i P s t hi hSliceEq hPs hnPt => ?_⟩
  refine ⟨fun cert hClosed => (agreeRefutesClosedCert
      (Agree := fun x y => F.slice i y = F.slice i x) (PropU := P)
      hSliceEq hPs hnPt cert hClosed).2.2,
    ⟨P, ?_, fun _ => Iff.rfl⟩⟩
  intro x hx y hFib
  have hEq : y = x := hJoint y x (focusFiber_symm F dims hFib)
  exact hEq ▸ hx

/-- Coordinate indices of the 3-dimensional binary cube `Bool × Bool × Bool`. -/
inductive TriAxis where
  | axis0
  | axis1
  | axis2

/-- Canonical 3-axis coordinate slice family on `Bool × Bool × Bool`. -/
def triCubeFamily : SliceFamily (Bool × Bool × Bool) TriAxis Bool where
  slice
    | .axis0, (a, _, _) => a
    | .axis1, (_, b, _) => b
    | .axis2, (_, _, c) => c

/-- **Three-Slice Focal Emergence Witness (`triSliceFocalEmergenceWitness`, `0` axioms):**
on `Bool × Bool × Bool`:
(1) every single axis slice merges distinct states (size-4 fiber);
(2) any 2-axis slice pair still leaves a distinct ambiguity pair;
(3) the 3 orthogonal axes `[axis0, axis1, axis2]` pin down exact state identity `t = s`. -/
theorem triSliceFocalEmergenceWitness :
    (∀ a : TriAxis, ∃ x y : Bool × Bool × Bool, x ≠ y ∧ triCubeFamily.slice a x = triCubeFamily.slice a y) ∧
    (∃ x y : Bool × Bool × Bool, x ≠ y ∧ focusFiber triCubeFamily [.axis0, .axis1] x y) ∧
    (∃ x y : Bool × Bool × Bool, x ≠ y ∧ focusFiber triCubeFamily [.axis1, .axis2] x y) ∧
    (∀ s t : Bool × Bool × Bool,
      focusFiber triCubeFamily [.axis0, .axis1, .axis2] s t ↔ t = s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    cases a with
    | axis0 => exact ⟨(false, false, false), (false, true, false), (fun h => Bool.noConfusion (congrArg (fun p => p.2.1) h)), rfl⟩
    | axis1 => exact ⟨(false, false, false), (true, false, false), (fun h => Bool.noConfusion (congrArg Prod.fst h)), rfl⟩
    | axis2 => exact ⟨(false, false, false), (true, false, false), (fun h => Bool.noConfusion (congrArg Prod.fst h)), rfl⟩
  · refine ⟨(false, false, false), (false, false, true), (fun h => Bool.noConfusion (congrArg (fun p => p.2.2) h)), ?_⟩
    intro i hi
    cases hi with
    | head => rfl
    | tail _ hi2 =>
      cases hi2 with
      | head => rfl
      | tail _ hNil => cases hNil
  · refine ⟨(false, false, false), (true, false, false), (fun h => Bool.noConfusion (congrArg Prod.fst h)), ?_⟩
    intro i hi
    cases hi with
    | head => rfl
    | tail _ hi2 =>
      cases hi2 with
      | head => rfl
      | tail _ hNil => cases hNil
  · intro s t
    constructor
    · intro h
      have h0 : triCubeFamily.slice .axis0 t = triCubeFamily.slice .axis0 s :=
        h .axis0 (List.mem_cons_self ..)
      have h1 : triCubeFamily.slice .axis1 t = triCubeFamily.slice .axis1 s :=
        h .axis1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h2 : triCubeFamily.slice .axis2 t = triCubeFamily.slice .axis2 s :=
        h .axis2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rcases s with ⟨sa, sb, sc⟩
      rcases t with ⟨ta, tb, tc⟩
      simp only [triCubeFamily] at h0 h1 h2
      subst h0; subst h1; subst h2
      rfl
    · intro hEq
      exact hEq ▸ focusFiber_refl triCubeFamily [.axis0, .axis1, .axis2] s

/-! ## 2. Non-Dual Cut-Relativity of Partial Focus -/

/-- **Partial Focus Is Cut-Relative (`focusIsCutRelative`, P3 construction, `0` axioms):**
on the same substrate `Bool × Bool × Bool`, partial orthogonal cut subsets `[axis0, axis1]` versus
`[axis1, axis2]` induce mutually incomparable focal fibers (neither refines the other), proving
that coarse focal units depend on the chosen cut basis rather than pre-existing independently
of cuts (while any basis with trivial joint kernel collapses to state identity `t = s`). -/
@[pillar P3 construction]
theorem focusIsCutRelative :
    (∃ s t : Bool × Bool × Bool,
      focusFiber triCubeFamily [.axis0, .axis1] s t ∧
      ¬ focusFiber triCubeFamily [.axis1, .axis2] s t) ∧
    (∃ s t : Bool × Bool × Bool,
      focusFiber triCubeFamily [.axis1, .axis2] s t ∧
      ¬ focusFiber triCubeFamily [.axis0, .axis1] s t) := by
  refine ⟨⟨(false, false, false), (false, false, true), ?_, ?_⟩,
          ⟨(false, false, false), (true, false, false), ?_, ?_⟩⟩
  · intro i hi
    cases hi with
    | head => rfl
    | tail _ h2 => cases h2 with | head => rfl | tail _ hN => cases hN
  · intro h
    have h2 : triCubeFamily.slice .axis2 (false, false, true) =
              triCubeFamily.slice .axis2 (false, false, false) :=
      h .axis2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact Bool.noConfusion h2
  · intro i hi
    cases hi with
    | head => rfl
    | tail _ h2 => cases h2 with | head => rfl | tail _ hN => cases hN
  · intro h
    have h0 : triCubeFamily.slice .axis0 (true, false, false) =
              triCubeFamily.slice .axis0 (false, false, false) :=
      h .axis0 (List.mem_cons_self ..)
    exact Bool.noConfusion h0

/-! ## 3. Dual Modes of Attention: Zoom-In Intersection vs. Zoom-Out Polarity Spanning -/

/-- Polarity span (`P x ∨ Q x`): holding both conjugate poles simultaneously in focus. -/
def polarSpan {S : Type u} (P Q : S → Prop) (x : S) : Prop :=
  P x ∨ Q x

/-- Witness that two poles `P` and `Q` are genuinely distinct positive aspects of a contrast axis. -/
structure ConjugateAxisWitness {S : Type u} (P Q : S → Prop) where
  posPole : S
  negPole : S
  posInP : P posPole
  posNotQ : ¬ Q posPole
  negInQ : Q negPole
  negNotP : ¬ P negPole

/-- **Attention Zoom-In vs. Zoom-Out Duality (`attentionZoomInVsZoomOutDuality`, P4 construction, `0` axioms):**
zoom-in intersection (`P ∧ Q`) shrinks inside each pole and loses both poles of a
`ConjugateAxisWitness`, whereas zoom-out polar spanning (`polarSpan P Q`) strictly contains both
poles and reveals the full axis joining them. -/
@[pillar P4 construction]
theorem attentionZoomInVsZoomOutDuality {S : Type u} (P Q : S → Prop)
    (W : ConjugateAxisWitness P Q) :
    (∀ x, (P x ∧ Q x) → P x) ∧
    (∀ x, (P x ∧ Q x) → Q x) ∧
    (∀ x, P x → polarSpan P Q x) ∧
    (∀ x, Q x → polarSpan P Q x) ∧
    (¬ (P W.posPole ∧ Q W.posPole) ∧ ¬ (P W.negPole ∧ Q W.negPole)) ∧
    (polarSpan P Q W.posPole ∧ polarSpan P Q W.negPole) :=
  ⟨fun _ h => h.1, fun _ h => h.2, fun _ h => Or.inl h, fun _ h => Or.inr h,
   ⟨fun h => W.posNotQ h.2, fun h => W.negNotP h.1⟩,
   ⟨Or.inl W.posInP, Or.inr W.negInQ⟩⟩

/-! ## 4. A Cached Token That Merges Exactly What Its Slices Merge, and Its Assumed Cost -/

/-- A compiled compression token: caches the multi-slice focal equivalence of `dims` into a
single symbol map `token : S → Code` satisfying `token x = token y ↔ focusFiber family dims x y`. -/
structure CompiledToken (S : Type u) (I : Type v) (Obs : Type w) (Code : Type z) where
  family : SliceFamily S I Obs
  dims : List I
  token : S → Code
  exactFactor : ∀ x y : S, token x = token y ↔ focusFiber family dims x y

/-- Operational online evaluation cost: total step cost summed across the slices in `dims`. -/
def onlineSliceEvalCost {I : Type v} (stepCost : I → Nat) : List I → Nat
  | [] => 0
  | d :: ds => stepCost d + onlineSliceEvalCost stepCost ds

/-- Single-step lookup cost of a compiled token. -/
def compiledLookupCost (unitCost : Nat) : Nat := unitCost

private theorem onlineSliceEvalCost_ge_mul {I : Type v} (stepCost : I → Nat) (unitCost : Nat) :
    ∀ (dims : List I), (∀ d, d ∈ dims → unitCost ≤ stepCost d) →
      dims.length * unitCost ≤ onlineSliceEvalCost stepCost dims
  | [], _ => by
    show 0 * unitCost ≤ 0
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | d :: ds, hBound => by
    have hd : unitCost ≤ stepCost d := hBound d (List.mem_cons_self ..)
    have hds : ds.length * unitCost ≤ onlineSliceEvalCost stepCost ds :=
      onlineSliceEvalCost_ge_mul stepCost unitCost ds (fun x hx => hBound x (List.mem_cons_of_mem d hx))
    show (ds.length + 1) * unitCost ≤ stepCost d + onlineSliceEvalCost stepCost ds
    rw [Nat.succ_mul, Nat.add_comm (ds.length * unitCost) unitCost]
    exact Nat.add_le_add hd hds

private theorem natAddSubCancel (a : Nat) : ∀ b : Nat, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by
    change Nat.succ (a + b) - Nat.succ b = a
    rw [Nat.succ_sub_succ]
    exact natAddSubCancel a b

private theorem natSubLeOfLeAdd : ∀ {a b c : Nat}, a ≤ b + c → a - b ≤ c
  | a, 0, c, h => by
    rw [Nat.sub_zero]
    rw [Nat.zero_add] at h
    exact h
  | 0, b + 1, c, _ => by
    rw [Nat.zero_sub]
    exact Nat.zero_le c
  | a + 1, b + 1, c, h => by
    change (a + 1) - (b + 1) ≤ c
    rw [Nat.succ_sub_succ]
    have h' : a ≤ b + c := by
      rw [Nat.succ_add] at h
      exact Nat.le_of_succ_le_succ h
    exact natSubLeOfLeAdd h'

/-- **Compression Preserves Exact Focus at Unit Cost (`compressionPreservesExactFocusAtUnitCost`, P2 construction, `0` axioms):**
for any `CompiledToken` folding `k = dims.length ≥ 2` slices with per-slice step costs bounded
below by `unitCost ≥ 1`, compiled token lookup preserves `focusFiber C.family C.dims` while
strictly reducing online evaluation cost (`compiledLookupCost unitCost < onlineSliceEvalCost stepCost C.dims`). -/
@[pillar P2 construction]
theorem compressionPreservesExactFocusAtUnitCost
    {S : Type u} {I : Type v} {Obs : Type w} {Code : Type z}
    (C : CompiledToken S I Obs Code)
    (hLen : 2 ≤ C.dims.length) (stepCost : I → Nat) {unitCost : Nat} (hUnit : 1 ≤ unitCost)
    (hSliceFloor : ∀ d, d ∈ C.dims → unitCost ≤ stepCost d) :
    (∀ x y : S, C.token x = C.token y ↔ focusFiber C.family C.dims x y) ∧
    (compiledLookupCost unitCost < onlineSliceEvalCost stepCost C.dims) ∧
    (1 ≤ onlineSliceEvalCost stepCost C.dims - compiledLookupCost unitCost) := by
  have hDecomp : ∃ m : Nat, C.dims.length = m + 2 := by
    cases h0 : C.dims with
    | nil =>
      rw [h0] at hLen
      exact False.elim (Nat.not_succ_le_zero _ hLen)
    | cons _ xs =>
      cases h1 : xs with
      | nil =>
        rw [h0, h1] at hLen
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLen))
      | cons _ rest => exact ⟨rest.length, rfl⟩
  rcases hDecomp with ⟨m, hm⟩
  have hGeMul : C.dims.length * unitCost ≤ onlineSliceEvalCost stepCost C.dims :=
    onlineSliceEvalCost_ge_mul stepCost unitCost C.dims hSliceFloor
  have hMulSplit : C.dims.length * unitCost = (m + 1) * unitCost + unitCost := by
    rw [hm, Nat.succ_mul]
  have hPos : 1 ≤ (m + 1) * unitCost := by
    calc
      1 = 1 * 1 := rfl
      _ ≤ (m + 1) * 1 := Nat.mul_le_mul_right 1 (Nat.succ_le_succ (Nat.zero_le m))
      _ ≤ (m + 1) * unitCost := Nat.mul_le_mul_left (m + 1) hUnit
  have hStrictMul : unitCost < C.dims.length * unitCost := by
    rw [hMulSplit]
    exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hPos)
  have hLt : compiledLookupCost unitCost < onlineSliceEvalCost stepCost C.dims :=
    Nat.lt_of_lt_of_le hStrictMul hGeMul
  have hSave : 1 ≤ onlineSliceEvalCost stepCost C.dims - compiledLookupCost unitCost := by
    have hDiffMul : C.dims.length * unitCost - unitCost = (m + 1) * unitCost := by
      rw [hMulSplit]
      exact natAddSubCancel ((m + 1) * unitCost) unitCost
    have hSubMono : C.dims.length * unitCost - unitCost ≤ onlineSliceEvalCost stepCost C.dims - unitCost :=
      Nat.sub_le_sub_right hGeMul unitCost
    exact Nat.le_trans hPos (hDiffMul ▸ hSubMono)
  exact ⟨C.exactFactor, hLt, hSave⟩

/-- Concrete two-axis slice family on `Bool × Bool` for `compiledTwoSliceWitness`. -/
inductive TwoAxis where
  | ax0
  | ax1

def twoAxisFamily : SliceFamily (Bool × Bool) TwoAxis Bool where
  slice
    | .ax0, (a, _) => a
    | .ax1, (_, b) => b

def twoAxisCompiledToken : CompiledToken (Bool × Bool) TwoAxis Bool (Bool × Bool) where
  family := twoAxisFamily
  dims := [.ax0, .ax1]
  token p := p
  exactFactor x y := by
    constructor
    · intro hEq i hi
      rw [hEq]
    · intro hFib
      have h0 : twoAxisFamily.slice .ax0 y = twoAxisFamily.slice .ax0 x :=
        hFib .ax0 (List.mem_cons_self ..)
      have h1 : twoAxisFamily.slice .ax1 y = twoAxisFamily.slice .ax1 x :=
        hFib .ax1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rcases x with ⟨xa, xb⟩
      rcases y with ⟨ya, yb⟩
      simp only [twoAxisFamily] at h0 h1
      subst h0; subst h1
      rfl

/-- Concrete `0`-axiom witness that `CompiledToken` is non-vacuously inhabited on `Bool × Bool`,
with 2 distinct slices, `onlineSliceEvalCost = 2`, and `compiledLookupCost = 1`. -/
theorem compiledTwoSliceWitness :
    (onlineSliceEvalCost (fun _ : TwoAxis => 1) twoAxisCompiledToken.dims = 2) ∧
    (compiledLookupCost 1 = 1) ∧
    (compiledLookupCost 1 < onlineSliceEvalCost (fun _ : TwoAxis => 1) twoAxisCompiledToken.dims) ∧
    (∀ x y : Bool × Bool, twoAxisCompiledToken.token x = twoAxisCompiledToken.token y ↔
      focusFiber twoAxisCompiledToken.family twoAxisCompiledToken.dims x y) :=
  ⟨rfl, rfl, Nat.lt_succ_self 1, twoAxisCompiledToken.exactFactor⟩

/-- **Pigeonhole Forces Lossy Compression (`pigeonholeForcesLossyCompression`, P1 obstruction, `0` axioms):**
for **any** symbol capacity `C` and focal state count `M` with `C < M`, every encoding
`code : Nat → Nat` mapping `< M` into `< C` must merge two distinct focal states (`i < j < M`). -/
@[pillar P1 obstruction, refines Dao.Core.Structure.OrderAndCycles.natPigeonholeBounded]
theorem pigeonholeForcesLossyCompression (C M : Nat) (hLt : C < M) (code : Nat → Nat)
    (hBound : ∀ i : Nat, i < M → code i < C) :
    ∃ i j : Nat, i < j ∧ j < M ∧ code i = code j := by
  have hSubBound : ∀ i : Nat, i ≤ C → code i < C :=
    fun i hi => hBound i (Nat.lt_of_le_of_lt hi hLt)
  rcases natPigeonholeBounded C code hSubBound with ⟨i, j, hij, hjC, hEq⟩
  exact ⟨i, j, hij, Nat.lt_of_le_of_lt hjC hLt, hEq⟩

/-! ## 5. Fundamental Tradeoff: Automated Inattention & Bounded-Budget Necessity -/

/-- **Cached Compression Induces Automated Inattention (`cachedCompressionInducesAutomatedInattention`, P1 obstruction, `0` axioms):**
given an already-compiled token `C : CompiledToken S I Obs Code` whose compile-time family
`C.family` agreed on `(s₁, s₂)` across `C.dims` (`hPreAgree`), whenever world drift mutates a
constituent slice `d ∈ C.dims` in `FDrift` (`FDrift.slice d s₁ ≠ FDrift.slice d s₂`) and splits
`Viable` (`Viable s₁ ∧ ¬ Viable s₂`):
(1) **`C.token s₁ = C.token s₂` is derived** from `C.exactFactor` (the cache stays blind);
(2) every `C.token`-closed certificate fails soundness/completeness on `Viable`;
(3) every frozen decoder `Code → Bool` misclassifies `(s₁, s₂)`;
(4) re-opening `(C.token ·, FDrift.slice d ·)` separates `s₁` from `s₂`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem cachedCompressionInducesAutomatedInattention
    {S : Type u} {I : Type v} {Obs : Type w} {Code : Type z}
    (C : CompiledToken S I Obs Code)
    (FDrift : SliceFamily S I Obs) (d : I) (_hd : d ∈ C.dims)
    (Viable : S → Prop) {s₁ s₂ : S}
    (hPreAgree : focusFiber C.family C.dims s₁ s₂)
    (hDrift : FDrift.slice d s₁ ≠ FDrift.slice d s₂)
    (hV1 : Viable s₁) (hnV2 : ¬ Viable s₂) :
    (C.token s₁ = C.token s₂) ∧
    (∀ cert : S → Prop, Closed (fun x y => C.token x = C.token y) cert →
      ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u))) ∧
    (∀ decode : Code → Bool, ¬ ((decode (C.token s₁) = true) ∧ (decode (C.token s₂) = false))) ∧
    ((C.token s₁, FDrift.slice d s₁) ≠ (C.token s₂, FDrift.slice d s₂)) := by
  have hTokEq : C.token s₁ = C.token s₂ := (C.exactFactor s₁ s₂).mpr hPreAgree
  refine ⟨hTokEq,
    fun cert hClosed => (agreeRefutesClosedCert
      (Agree := fun x y => C.token x = C.token y) (PropU := Viable)
      hTokEq hV1 hnV2 cert hClosed).2.2,
    fun decode hBoth => ?_,
    fun hPair => hDrift (congrArg Prod.snd hPair)⟩
  have h1 : decode (C.token s₁) = true := hBoth.1
  have h2 : decode (C.token s₂) = false := hBoth.2
  have hEq : (true : Bool) = false := h1.symm.trans ((congrArg decode hTokEq).trans h2)
  exact Bool.noConfusion hEq

/-- First 0-based index of `k` in `xs`, or `xs.length` if absent. -/
private def firstPos (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    match Nat.decEq x k with
    | isTrue _ => 0
    | isFalse _ => firstPos k xs + 1

private theorem firstPos_lt_of_mem {k : Nat} :
    ∀ {xs : List Nat}, k ∈ xs → firstPos k xs < xs.length
  | [], h => nomatch h
  | x :: xs, h => by
    unfold firstPos
    cases hEq : Nat.decEq x k with
    | isTrue _ => exact Nat.zero_lt_succ xs.length
    | isFalse hNe =>
      have hTail : k ∈ xs := by
        cases h with
        | head => exact False.elim (hNe rfl)
        | tail _ hm => exact hm
      exact Nat.succ_lt_succ (firstPos_lt_of_mem hTail)

private theorem nthEq_of_firstPos {k j : Nat} :
    ∀ {xs : List Nat}, k ∈ xs → j ∈ xs → firstPos k xs = firstPos j xs → k = j
  | [], h, _, _ => nomatch h
  | x :: xs, hk, hj, hPos => by
    unfold firstPos at hPos
    cases hxk : Nat.decEq x k with
    | isTrue hkx =>
      rw [hxk] at hPos
      cases hxj : Nat.decEq x j with
      | isTrue hjx => exact hkx.symm.trans hjx
      | isFalse _ =>
        rw [hxj] at hPos
        exact False.elim (Nat.noConfusion hPos)
    | isFalse hnk =>
      rw [hxk] at hPos
      cases hxj : Nat.decEq x j with
      | isTrue _ =>
        rw [hxj] at hPos
        exact False.elim (Nat.noConfusion hPos)
      | isFalse hnj =>
        rw [hxj] at hPos
        have hk' : k ∈ xs := by
          cases hk with
          | head => exact False.elim (hnk rfl)
          | tail _ hm => exact hm
        have hj' : j ∈ xs := by
          cases hj with
          | head => exact False.elim (hnj rfl)
          | tail _ hm => exact hm
        exact nthEq_of_firstPos hk' hj' (Nat.succ.inj hPos)

/-- Decidable membership of `k : Nat` in `xs : List Nat` (`0` axioms). -/
def memNat (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs =>
    match Nat.decEq x k with
    | isTrue _ => true
    | isFalse _ => memNat k xs

private theorem memNat_cons_true {n x : Nat} (xs : List Nat) (h : x = n) :
    memNat n (x :: xs) = true := by
  conv => lhs; unfold memNat
  cases hd : Nat.decEq x n with
  | isTrue _ => rfl
  | isFalse hne => exact False.elim (hne h)

private theorem memNat_cons_false {n x : Nat} (xs : List Nat) (h : x ≠ n) :
    memNat n (x :: xs) = memNat n xs := by
  conv => lhs; unfold memNat
  cases hd : Nat.decEq x n with
  | isTrue heq => exact False.elim (h heq)
  | isFalse _ => rfl

/-- Number of dimensions `< n` covered by `dims`. -/
def countCovered : Nat → List Nat → Nat
  | 0, _ => 0
  | n + 1, dims =>
    match memNat n dims with
    | true => countCovered n dims + 1
    | false => countCovered n dims

/-- Number of dimensions `< n` omitted by `dims`. -/
def countUncovered : Nat → List Nat → Nat
  | 0, _ => 0
  | n + 1, dims =>
    match memNat n dims with
    | true => countUncovered n dims
    | false => countUncovered n dims + 1

private theorem countCovered_add_uncovered (dims : List Nat) :
    ∀ n : Nat, countCovered n dims + countUncovered n dims = n
  | 0 => rfl
  | n + 1 => by
    unfold countCovered countUncovered
    cases memNat n dims with
    | true =>
      dsimp only
      rw [Nat.add_right_comm]
      exact congrArg Nat.succ (countCovered_add_uncovered dims n)
    | false =>
      dsimp only
      rw [← Nat.add_assoc]
      exact congrArg Nat.succ (countCovered_add_uncovered dims n)

private theorem countCovered_nil : ∀ n : Nat, countCovered n [] = 0
  | 0 => rfl
  | n + 1 => by
    unfold countCovered memNat
    exact countCovered_nil n

private theorem countCovered_cons_aux (x : Nat) (xs : List Nat) :
    ∀ n : Nat,
      (n ≤ x → countCovered n (x :: xs) = countCovered n xs) ∧
      (countCovered n (x :: xs) ≤ countCovered n xs + 1)
  | 0 => ⟨fun _ => rfl, Nat.zero_le 1⟩
  | n + 1 => by
    have ih := countCovered_cons_aux x xs n
    constructor
    · intro hLe
      have hLt : n < x := Nat.lt_of_succ_le hLe
      have hNe : x ≠ n := Nat.ne_of_gt hLt
      have hRec : countCovered n (x :: xs) = countCovered n xs := ih.1 (Nat.le_of_lt hLt)
      unfold countCovered
      rw [memNat_cons_false xs hNe, hRec]
    · cases hDec : Nat.decEq x n with
      | isTrue hEq =>
        have hRec : countCovered n (x :: xs) = countCovered n xs := ih.1 (hEq ▸ Nat.le_refl n)
        unfold countCovered
        rw [memNat_cons_true xs hEq, hRec]
        cases memNat n xs with
        | true => exact Nat.le_succ (countCovered n xs + 1)
        | false => exact Nat.le_refl (countCovered n xs + 1)
      | isFalse hNe =>
        unfold countCovered
        rw [memNat_cons_false xs hNe]
        cases memNat n xs with
        | true =>
          dsimp only
          exact Nat.succ_le_succ ih.2
        | false =>
          dsimp only
          exact ih.2

private theorem countCovered_le_length : ∀ (dims : List Nat) (n : Nat), countCovered n dims ≤ dims.length
  | [], n => (countCovered_nil n) ▸ Nat.le_refl 0
  | x :: xs, n =>
    Nat.le_trans (countCovered_cons_aux x xs n).2
      (Nat.succ_le_succ (countCovered_le_length xs n))

/-- **Quantitative Missing-Dimension Lower Bound (`missingDimsCountLowerBound`, `0` axioms):**
for any online slice list `dims` of length `≤ B`, at least `N - B` of the dimensions `< N`
remain uncovered (`N - B ≤ countUncovered N dims`). -/
theorem missingDimsCountLowerBound (B N : Nat) (dims : List Nat) (hLen : dims.length ≤ B) :
    N - B ≤ countUncovered N dims := by
  have hCovLe : countCovered N dims ≤ B := Nat.le_trans (countCovered_le_length dims N) hLen
  have hSum : countCovered N dims + countUncovered N dims ≤ B + countUncovered N dims :=
    Nat.add_le_add_right hCovLe (countUncovered N dims)
  rw [countCovered_add_uncovered dims N] at hSum
  exact natSubLeOfLeAdd hSum

/-- **Compression–Attention Capacity Wall (`compressionAttentionCapacityWall`, P2 obstruction, `0` axioms):**
for any online attention slice budget `B` strictly smaller than `N` independent dimensions
(`B < N`), no online slice sequence `dims : List Nat` of length `≤ B` can cover all `N` dimensions;
combined with `missingDimsCountLowerBound`, at least `N - B ≥ 1` dimensions remain uninspected. -/
@[pillar P2 obstruction]
theorem compressionAttentionCapacityWall (B N : Nat) (hBudget : B < N) (dims : List Nat)
    (hLen : dims.length ≤ B) :
    ¬ (∀ i : Nat, i < N → i ∈ dims) := by
  intro hCov
  have hBound : ∀ i : Nat, i ≤ B → firstPos i dims < B := by
    intro i hi
    have hiN : i < N := Nat.lt_of_le_of_lt hi hBudget
    exact Nat.lt_of_lt_of_le (firstPos_lt_of_mem (hCov i hiN)) hLen
  rcases natPigeonholeBounded B (fun i => firstPos i dims) hBound with ⟨i, j, hij, hjB, hSame⟩
  have hiMem : i ∈ dims := hCov i (Nat.lt_of_le_of_lt (Nat.le_of_lt hij) (Nat.lt_of_le_of_lt hjB hBudget))
  have hjMem : j ∈ dims := hCov j (Nat.lt_of_le_of_lt hjB hBudget)
  have hEq : i = j := nthEq_of_firstPos hiMem hjMem hSame
  exact Nat.ne_of_lt hij hEq

/-! ## 6. Token Alone, Token With One Slice, New Coordinate From a Given Probe -/

/-- **Decompression Restores Lost Distinction (`decompressionRestoresLostDistinction`, P1 construction, `0` axioms):**
when a compiled token `C` suffers drift on a constituent slice `d ∈ C.dims` (`FDrift.slice d s₁ ≠ FDrift.slice d s₂`)
while `Viable` factors through the decompressed pair `(C.token ·, FDrift.slice d ·)` via a
readout predicate `dec : Code × Obs → Prop`, unpacking `(C.token ·, FDrift.slice d ·)`
constructively produces a `Closed` exact certificate for `Viable`, strictly refines `C.token`,
and refutes every `C.token`-closed certificate. -/
@[pillar P1 construction, refines Dao.Core.Kernel.Observation.wideningRefinesSeparates]
theorem decompressionRestoresLostDistinction
    {S : Type u} {I : Type v} {Obs : Type w} {Code : Type z}
    (C : CompiledToken S I Obs Code)
    (FDrift : SliceFamily S I Obs) (d : I) (_hd : d ∈ C.dims)
    (Viable : S → Prop) (dec : Code × Obs → Prop)
    (hFactors : ∀ u : S, dec (C.token u, FDrift.slice d u) ↔ Viable u)
    {s₁ s₂ : S} (hPreAgree : focusFiber C.family C.dims s₁ s₂)
    (hV1 : Viable s₁) (hnV2 : ¬ Viable s₂) :
    (∀ cert : S → Prop, Closed (fun x y => C.token x = C.token y) cert →
      ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u))) ∧
    ((C.token s₁, FDrift.slice d s₁) ≠ (C.token s₂, FDrift.slice d s₂)) ∧
    (Closed (fun x y => (C.token x, FDrift.slice d x) = (C.token y, FDrift.slice d y))
      (fun u => dec (C.token u, FDrift.slice d u))) := by
  have hTokEq : C.token s₁ = C.token s₂ := (C.exactFactor s₁ s₂).mpr hPreAgree
  have hWideClosed :
      Closed (fun x y => (C.token x, FDrift.slice d x) = (C.token y, FDrift.slice d y))
        (fun u => dec (C.token u, FDrift.slice d u)) := by
    intro x hx y hPairEq
    rw [← hPairEq]
    exact hx
  have hRef := wideningRefinesSeparates
      (AgreeCoarse := fun x y => C.token x = C.token y)
      (AgreeWide := fun x y => (C.token x, FDrift.slice d x) = (C.token y, FDrift.slice d y))
      (PropU := Viable)
      (fun _ _ h => congrArg Prod.fst h)
      hTokEq hV1 hnV2
      ⟨fun u => dec (C.token u, FDrift.slice d u), hWideClosed, hFactors⟩
  refine ⟨fun cert hC => (agreeRefutesClosedCert
      (Agree := fun x y => C.token x = C.token y) (PropU := Viable)
      hTokEq hV1 hnV2 cert hC).2.2,
    hRef.2.2.1, hWideClosed⟩

/-- Concrete `0`-axiom end-to-end witness of `CompiledToken` drift and decompression recovery on
`Bool × Bool`: pre-drift, both axes read `fst`, so `C.token` merges `(true, true)` and `(true, false)`;
post-drift, `ax1` shifts to `snd`, breaking `C.token`-closed certs while decompression
`(C.token, FDrift.slice .ax1)` constructively restores exact classification of `snd = true`. -/
def staleTwoAxisFamily : SliceFamily (Bool × Bool) TwoAxis Bool where
  slice
    | .ax0, (a, _) => a
    | .ax1, (a, _) => a

def staleCompiledToken : CompiledToken (Bool × Bool) TwoAxis Bool Bool where
  family := staleTwoAxisFamily
  dims := [.ax0, .ax1]
  token p := p.1
  exactFactor x y := by
    constructor
    · intro hEq i hi
      cases hi with
      | head => exact hEq.symm
      | tail _ h2 =>
        cases h2 with
        | head => exact hEq.symm
        | tail _ hN => cases hN
    · intro hFib
      exact (hFib .ax0 (List.mem_cons_self ..)).symm

theorem tokenDriftDecompressionWitness :
    (∀ cert : Bool × Bool → Prop,
      Closed (fun x y => staleCompiledToken.token x = staleCompiledToken.token y) cert →
      ¬ ((∀ u, u.2 = true → cert u) ∧ (∀ u, cert u → u.2 = true))) ∧
    ((staleCompiledToken.token (true, true), twoAxisFamily.slice .ax1 (true, true)) ≠
     (staleCompiledToken.token (true, false), twoAxisFamily.slice .ax1 (true, false))) ∧
    (Closed (fun x y =>
      (staleCompiledToken.token x, twoAxisFamily.slice .ax1 x) =
      (staleCompiledToken.token y, twoAxisFamily.slice .ax1 y))
      (fun u => (staleCompiledToken.token u, twoAxisFamily.slice .ax1 u).2 = true)) := by
  have hPre : focusFiber staleCompiledToken.family staleCompiledToken.dims (true, true) (true, false) := by
    intro i hi
    cases hi with
    | head => rfl
    | tail _ h2 => cases h2 with | head => rfl | tail _ hN => cases hN
  exact decompressionRestoresLostDistinction
    staleCompiledToken twoAxisFamily .ax1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun u => u.2 = true) (fun p => p.2 = true) (fun _ => Iff.rfl)
    hPre rfl (fun h => Bool.noConfusion h)

/-- **All Old Slices Fail on Novel Split (`allOldSlicesFailOnNovelSplit`, P1 obstruction, `0` axioms):**
when two states `(s₁, s₂)` agree across **every** existing slice in `dims` (`focusFiber F dims s₁ s₂`)
while splitting `Viable`, then unpacking **any** subset `sub ⊆ dims` still refutes every
`focusFiber F sub`-closed certificate. -/
theorem allOldSlicesFailOnNovelSplit
    {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I)
    (Viable : S → Prop) {s₁ s₂ : S}
    (hAllAgree : focusFiber F dims s₁ s₂)
    (hV1 : Viable s₁) (hnV2 : ¬ Viable s₂) :
    ∀ sub : List I, (∀ i, i ∈ sub → i ∈ dims) →
      ∀ cert : S → Prop, Closed (focusFiber F sub) cert →
        ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u)) := by
  intro sub hSub cert hClosed
  have hSubAgree : focusFiber F sub s₁ s₂ := fun i hi => hAllAgree i (hSub i hi)
  exact (agreeRefutesClosedCert (Agree := focusFiber F sub) (PropU := Viable)
    hSubAgree hV1 hnV2 cert hClosed).2.2

/-- **A Given Probe Opens a New Coordinate (`novelSplitOpenedByProbe`):**
`split : DynamicFiberSplit O` is given. It contains two states that `O.obs` merges, and a probe that
separates them. `Dao.Core.Kernel.Openness.openByProbe` turns it into an `OpenDimExtension` whose new
coordinate, on the flagged observation classes, is the answer of that probe. How the probe is found
is not modelled. -/
@[pillar P4 construction, refines Dao.Core.Kernel.Openness.openByProbe]
def novelSplitOpenedByProbe
    {O : OntologyStage.{u}} (split : DynamicFiberSplit O)
    (inSplitClass : O.Obs → Bool) (hFlag : inSplitClass (O.obs split.stateA) = true) :
    OpenDimExtension O (probeStage O inSplitClass) :=
  openByProbe split inSplitClass hFlag

/-- Even before spawning the new axis, every old-stage certificate closed under `O.obs` is
provably refuted by `split`. -/
theorem novelDriftRefutesOldSlices {O : OntologyStage.{u}} (split : DynamicFiberSplit O) :
    ∀ cert : O.State → Prop,
      Closed (fun x y => O.obs x = O.obs y) cert →
      ¬ ((∀ u, O.live split.splitCtx u → cert u) ∧
         (∀ u, cert u → O.live split.splitCtx u)) :=
  fun cert hClosed =>
    (agreeRefutesClosedCert (Agree := fun x y => O.obs x = O.obs y)
      (PropU := O.live split.splitCtx)
      split.obsEq split.liveA split.notLiveB cert hClosed).2.2

/-- The `DynamicFiberSplit` carried by a cached-compression blindspot on the token stage
`obsLiveStage C.token Viable`: the compile-time agreement `hPreAgree` becomes token equality via
`C.exactFactor`, and one decidable probe sound for `Viable` completes the split through
`Dao.Core.Kernel.Openness.DynamicFiberSplit.ofAgreeWitness`. The probe is a hypothesis: for an arbitrary
`Viable : S → Prop` none is constructible without classical choice (`unmapped_yet` in general). -/
def cachedInattentionSplit {S : Type u} {I : Type v} {Obs : Type w} {Code : Type u}
    (C : CompiledToken S I Obs Code) (Viable : S → Prop)
    (probe : S → Bool) (probeSound : ∀ s : S, probe s = true ↔ Viable s)
    {s₁ s₂ : S} (hPreAgree : focusFiber C.family C.dims s₁ s₂)
    (hV1 : Viable s₁) (hnV2 : ¬ Viable s₂) :
    DynamicFiberSplit (obsLiveStage C.token Viable) :=
  DynamicFiberSplit.ofAgreeWitness (O := obsLiveStage C.token Viable) PUnit.unit probe probeSound
    ((C.exactFactor s₁ s₂).mpr hPreAgree) hV1 hnV2

/-- **A Given Probe Splits What the Cached Token Merges (`cachedCompressionOpensDimension`):**
the blindspot of `cachedCompressionInducesAutomatedInattention`, given one decidable `Viable`-probe,
is an instance of `Dao.Core.Kernel.Openness.openByProbeOfAgreeWitness`:
(1) the cache is blind (`C.token s₁ = C.token s₂`);
(2) every `C.token`-closed certificate for `Viable` fails;
(3) `openByProbe` on the token stage breaks `SealingConstraint`;
(4) the opened stage separates `s₁` from `s₂` — the new coordinate *is* the probe's verdict, with no
pre-allocated drift slice. -/
theorem cachedCompressionOpensDimension
    {S : Type u} {I : Type v} {Obs : Type w} {Code : Type u}
    (C : CompiledToken S I Obs Code) (Viable : S → Prop)
    (probe : S → Bool) (probeSound : ∀ s : S, probe s = true ↔ Viable s)
    {s₁ s₂ : S} (hPreAgree : focusFiber C.family C.dims s₁ s₂)
    (hV1 : Viable s₁) (hnV2 : ¬ Viable s₂) :
    C.token s₁ = C.token s₂ ∧
    (∀ cert : S → Prop, Closed (fun x y => C.token x = C.token y) cert →
      ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u))) ∧
    ¬ SealingConstraint
      (openByProbe
        (cachedInattentionSplit C Viable probe probeSound hPreAgree hV1 hnV2)
        (fun _ => true) rfl).base ∧
    (probeStage (obsLiveStage C.token Viable) (fun _ => true)).obs
        ((openByProbe
          (cachedInattentionSplit C Viable probe probeSound hPreAgree hV1 hnV2)
          (fun _ => true) rfl).embedState s₁) ≠
      (probeStage (obsLiveStage C.token Viable) (fun _ => true)).obs
        ((openByProbe
          (cachedInattentionSplit C Viable probe probeSound hPreAgree hV1 hnV2)
          (fun _ => true) rfl).embedState s₂) :=
  let h := openByProbeOfAgreeWitness (O := obsLiveStage C.token Viable) PUnit.unit
    probe probeSound ((C.exactFactor s₁ s₂).mpr hPreAgree) hV1 hnV2 (fun _ => true) rfl
  ⟨(C.exactFactor s₁ s₂).mpr hPreAgree, h.1, h.2.1, h.2.2.1⟩

/-- Finite `0`-axiom witness: on `staleCompiledToken` (blind to `.ax1`), the split
`(true, true)` / `(true, false)` on `u.2 = true` with the constructive probe `u.2` opens a verified
dimension on the token stage. -/
theorem staleTokenGenesisWitness :
    ¬ SealingConstraint
      (openByProbe
        (cachedInattentionSplit staleCompiledToken (fun u : Bool × Bool => u.2 = true)
          (fun u => u.2) (fun _ => Iff.rfl) (s₁ := (true, true)) (s₂ := (true, false))
          (fun i hi => by
            cases hi with
            | head => rfl
            | tail _ h2 => cases h2 with
              | head => rfl
              | tail _ hN => cases hN)
          rfl (fun h => Bool.noConfusion h))
        (fun _ => true) rfl).base :=
  openByProbeBreaksSealing _ _ _

/-! ## 7. Permanent Epistemic Firewall (`独 ⊭`) -/

/-- Constructive `Init`-only range `[start, start + n)` (`0` axioms, no `List.range`). -/
def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: rangeFrom (start + 1) n

private theorem rangeFromLength (start : Nat) : ∀ n : Nat, (rangeFrom start n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (rangeFromLength (start + 1) n)

private theorem rangeFromMemIff :
    ∀ (n start d : Nat), d ∈ rangeFrom start n ↔ start ≤ d ∧ d < start + n
  | 0, start, d => by
    constructor
    · intro h; cases h
    · intro ⟨hLo, hHi⟩
      exact False.elim (Nat.not_lt_of_ge hLo (by rw [Nat.add_zero] at hHi; exact hHi))
  | n + 1, start, d => by
    constructor
    · intro h
      cases h with
      | head =>
        exact ⟨Nat.le_refl start, Nat.lt_of_lt_of_le (Nat.lt_succ_self start)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) start)⟩
      | tail _ hTail =>
        have ⟨hLo, hHi⟩ := (rangeFromMemIff n (start + 1) d).mp hTail
        have hEq : (start + 1) + n = start + (n + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 n]
        exact ⟨Nat.le_trans (Nat.le_succ start) hLo, hEq ▸ hHi⟩
    · intro ⟨hLo, hHi⟩
      cases Nat.eq_or_lt_of_le hLo with
      | inl hEq =>
        rw [← hEq]
        exact List.mem_cons_self ..
      | inr hLt =>
        have hEq : start + (n + 1) = (start + 1) + n := by
          rw [Nat.add_assoc, Nat.add_comm n 1]
        have hTail : d ∈ rangeFrom (start + 1) n :=
          (rangeFromMemIff n (start + 1) d).mpr ⟨hLt, hEq ▸ hHi⟩
        exact List.mem_cons_of_mem start hTail

/-- **Budget Capacity Selection Neutrality (`budgetCapacitySelectionNeutrality`, P1 obstruction, `0` axioms, `独 ⊭`):**
given any budget `1 ≤ B < N`, both `rangeFrom 0 B` and `rangeFrom 1 B` satisfy every capacity-wall
constraint (`length ≤ B`, all dims `< N`, `N - B ≤ countUncovered N`, and incomplete coverage), so the
capacity law is genuinely `ParamIndep` over `keepZero : Bool` and never entails keeping dim `0`. -/
@[pillar P1 obstruction]
theorem budgetCapacitySelectionNeutrality (B N : Nat) (hBPos : 1 ≤ B) (hBudget : B < N) :
    let chosen : Bool → List Nat := fun keepZero => cond keepZero (rangeFrom 0 B) (rangeFrom 1 B)
    let CapacityLaw : Unit → Bool → Prop := fun _ keepZero =>
      (chosen keepZero).length ≤ B ∧
      (∀ d, d ∈ chosen keepZero → d < N) ∧
      N - B ≤ countUncovered N (chosen keepZero) ∧
      ¬ (∀ i, i < N → i ∈ chosen keepZero)
    ParamIndep CapacityLaw ∧
    CapacityLaw () true ∧
    CapacityLaw () false ∧
    (0 ∈ chosen true) ∧
    (0 ∉ chosen false) ∧
    ¬ (∀ d v, CapacityLaw d v → 0 ∈ chosen v) := by
  intro chosen CapacityLaw
  have hLenTrue : (chosen true).length ≤ B := by
    change (rangeFrom 0 B).length ≤ B
    rw [rangeFromLength 0 B]
    exact Nat.le_refl B
  have hLenFalse : (chosen false).length ≤ B := by
    change (rangeFrom 1 B).length ≤ B
    rw [rangeFromLength 1 B]
    exact Nat.le_refl B
  have hBoundTrue : ∀ d, d ∈ chosen true → d < N := by
    intro d hd
    have h := (rangeFromMemIff B 0 d).mp hd
    rw [Nat.zero_add] at h
    exact Nat.lt_trans h.2 hBudget
  have hBoundFalse : ∀ d, d ∈ chosen false → d < N := by
    intro d hd
    have h := (rangeFromMemIff B 1 d).mp hd
    have hLe : 1 + B ≤ N := by
      rw [Nat.add_comm 1 B]
      exact hBudget
    exact Nat.lt_of_lt_of_le h.2 hLe
  have hTrue : CapacityLaw () true :=
    ⟨hLenTrue, hBoundTrue,
     missingDimsCountLowerBound B N (chosen true) hLenTrue,
     compressionAttentionCapacityWall B N hBudget (chosen true) hLenTrue⟩
  have hFalse : CapacityLaw () false :=
    ⟨hLenFalse, hBoundFalse,
     missingDimsCountLowerBound B N (chosen false) hLenFalse,
     compressionAttentionCapacityWall B N hBudget (chosen false) hLenFalse⟩
  have hInd : ParamIndep CapacityLaw := by
    intro _ v v' _
    cases v' with
    | true => exact hTrue
    | false => exact hFalse
  have hHasZero : 0 ∈ chosen true :=
    (rangeFromMemIff B 0 0).mpr ⟨Nat.le_refl 0, by rw [Nat.zero_add]; exact hBPos⟩
  have hNoZero : 0 ∉ chosen false := fun h =>
    Nat.not_succ_le_zero 0 ((rangeFromMemIff B 1 0).mp h).1
  exact ⟨hInd, hTrue, hFalse, hHasZero, hNoZero,
    hInd.cannotEntail (Target := fun v => 0 ∈ chosen v) (d := ()) hTrue hNoZero⟩

end Dao.Core.Extensions.AttentionAndCompression
