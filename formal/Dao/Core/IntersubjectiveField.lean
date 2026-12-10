import Dao.Core.Meta
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Composition
import Dao.Core.Openness
import Dao.Core.Boundaries
import Dao.Core.AttentionAndCompression

set_option genInjectivity false

/-!
# Relational Field-Images, Intersubjective Calibration & Open Fixed Point (`Dao.Core.IntersubjectiveField`)

Pure, domain-agnostic `0`-axiom (`Init`-only) formalization of 6 theorem clusters completing the
relational worldview ("lines weave emergent focal nodes into a field-image, enabling viable action
and intersubjective calibration around an open generative fixed point without coercing Being"):

1. **Relational Mutual Constitution (`点由线生，线以点驻，共织成象`):**
   - `nodeDeterminedByIncidentSlices`: two states induce the same emergent focal node iff they agree
     on every incident observational slice.
   - `emergentGraphCoheresOfFiberRespecting` (`@[pillar P1 construction]`): when dynamics transport
     across `focusFiber` and `Safe` is node-closed, every induced edge lifts cleanly from any
     representative, `Box dyn Safe` is `Closed` on emergent nodes, and `Box dyn Safe` agrees
     pointwise with `Box (inducedEdge F dims dyn) Safe`.
   - `emergentNodeSplitRefutesClosedCert` (`@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]`):
     whenever two states in the same emergent node split `Box dyn Safe`, every node-closed cert fails.
   - `mutualConstitutionWitness`: finite `0`-axiom witness on `Bool × Bool` with a genuine
     non-identity state-flip transition `(true, false) ↦ (false, true)` invoking both theorems.
   - `nodeImage`, `emergentNodeSplit` & `emergentNodeSplitOpensEndogenousDimension`
     (P4 construction, instance of `Dao.Core.Openness.endogenousGenesisOfAgreeWitness`):
     an emergent-node split plus one decidable `Box dyn Safe`-probe is an instance of the
     `观盲 ⇄ 开维` mother lemma on the node stage; `mutualNodeGenesisWitness` is a finite witness.
2. **Field vs. Field-Image (`场` vs. `场的象`):**
   - `faithfulFieldImageGuidesViableAction` (`@[pillar P2 construction, refines Dao.Core.Persistence.neutralPairGfpViability]`):
     a basin `K ⊆ Viable` closed under an image-guided step keeps `guidedIter` viable forever (`Gfp`).
   - `fieldImageNeverEqualsExhaustiveField` (`@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]`):
     any split invisible to the field-image `img` refutes every `img`-closed certificate and forces
     every image-only policy `Img → Act` to act identically across the blindspot.
3. **The Intersubjective Trilemma (`齐同` vs. `乱` vs. `和`):**
   - `coerciveUniformityBlindsDistinctSlice` (`@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]`):
     collapsing everyone to `dimsA` blinds the group to `SharedBase` splits, whereas adjoining the
     suppressed perspective `dB` strictly refines `focusFiber F dimsA` and separates `(s₁, s₂)`.
   - `isolatedSilosFailSharedBase` (`@[pillar P3 obstruction]`): disconnected silos each fail the
     shared viability predicate.
   - `intersubjectiveJointMirrorRestoresSharedBase` (`@[pillar P3 construction, refines Dao.Core.Observation.wideningRefinesSeparates]`):
     composing distinct slice families (`dimsA ++ dimsB`) without erasing either refines both
     perspectives and yields an exact `Closed` certificate for `SharedBase`.
   - `intersubjectiveTrilemmaWitness`: finite `0`-axiom contrast across all three regimes.
   - `crossContextScalarCollapseRefutesHarmony` (`@[pillar P3 obstruction, refines Dao.Core.Composition.totalRefutesCrossedRelations]`):
     crossed intersubjective demands cannot be faithfully flattened into a scalar total preorder.
4. **The Open Generative Fixed Point (`开放生成不动点 / 北极星`):**
   - `sealedMapRefutedByDiagonalOpenness` (`@[pillar P4 obstruction, refines Dao.Core.Openness.gapUnsaid]`):
     no static boolean map captures its own diagonal complement.
   - `OpenExtensionChain` & `openGenerativeRhythmInvariance` (`@[pillar P4 construction, refines Dao.Core.Openness.endogenousSigmaGenesis]`):
     across any finite chain of endogenous dimension-opening steps, universal invariants and live
     contexts are conservatively preserved while `¬ SealingConstraint` holds invariantly.
5. **"Understanding How to Understand" Across Heterogeneous Agents:**
   - `sharedMetaGrammarCalibratesDistinctAgents` (`@[pillar P1 construction]`): across distinct
     carriers `S_A, S_B` linked by a directional fiber-respecting bridge `h : S_A → S_B`, invariants
     pull back faithfully from `B` to `A` and blindspots on `A` diagnose blindspots on `B`.
6. **Permanent Firewalls Protecting the North Star (`验 ⊭` & `独 ⊭`):**
   - `finiteFieldConsensusNeverCertifiesEternity` (`@[pillar P1 obstruction, refines Dao.Core.Boundaries.soundPrefixMonitorPassesBad]`)
   - `fieldImageIlluminatesWithoutCoercingBeing` (`@[pillar P1 obstruction, refines Dao.Core.Boundaries.ParamIndep.notEntails]`)

All definitions and theorems are `Init`-only with strictly `#[]` axioms across 100% of constants.
-/

namespace Dao.Core.IntersubjectiveField

open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Composition
open Dao.Core.Openness
open Dao.Core.Boundaries
open Dao.Core.AttentionAndCompression

universe u v w z

private theorem memAppendLeft {α : Type v} {x : α} {ys : List α} :
    ∀ {xs : List α}, x ∈ xs → x ∈ xs ++ ys
  | [], h => nomatch h
  | _ :: _, .head _ => List.mem_cons_self ..
  | _ :: _, .tail _ h => List.mem_cons_of_mem _ (memAppendLeft h)

private theorem memAppendRight {α : Type v} {y : α} {ys : List α} :
    ∀ (xs : List α), y ∈ ys → y ∈ xs ++ ys
  | [], h => h
  | x :: xs, h => List.mem_cons_of_mem x (memAppendRight xs h)

/-! ## 1. Relational Mutual Constitution (`点由线生，线以点驻，共织成象`) -/

/-- Emergent edge relation induced between focal nodes of `(F, dims)` by underlying transitions `dyn`. -/
def inducedEdge {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) (dyn : S → S → Prop) (s t : S) : Prop :=
  ∃ s' t' : S, focusFiber F dims s s' ∧ focusFiber F dims t t' ∧ dyn s' t'

/-- **Nodes Determined by Incident Slices (`nodeDeterminedByIncidentSlices`, `0` axioms):**
two states induce the identical emergent focal node (`∀ u, focusFiber F dims s u ↔ focusFiber F dims t u`)
if and only if they agree across every incident observational slice (`focusFiber F dims s t`). -/
theorem nodeDeterminedByIncidentSlices {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) (s t : S) :
    (∀ u : S, focusFiber F dims s u ↔ focusFiber F dims t u) ↔ focusFiber F dims s t := by
  constructor
  · intro hEquiv
    exact (hEquiv t).mpr (focusFiber_refl F dims t)
  · intro hST u
    constructor
    · intro hSU
      exact focusFiber_trans F dims (focusFiber_symm F dims hST) hSU
    · intro hTU
      exact focusFiber_trans F dims hST hTU

/-- **Emergent Graph Coherence (`emergentGraphCoheresOfFiberRespecting`, P1 construction, `0` axioms):**
when `dyn` transports across `focusFiber F dims` and `Safe` is node-closed:
(1) every induced edge lifts cleanly from any representative;
(2) `Box dyn Safe` is `Closed` on emergent nodes;
(3) `Box dyn Safe` coincides pointwise with `Box (inducedEdge F dims dyn) Safe`. -/
@[pillar P1 construction]
theorem emergentGraphCoheresOfFiberRespecting {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) (dyn : S → S → Prop) (Safe : S → Prop)
    (hTrans : ∀ s₁ s₂ t₁ : S, focusFiber F dims s₁ s₂ → dyn s₁ t₁ →
      ∃ t₂ : S, dyn s₂ t₂ ∧ focusFiber F dims t₁ t₂)
    (hSafeClosed : Closed (focusFiber F dims) Safe) :
    (∀ s t : S, inducedEdge F dims dyn s t →
      ∃ t' : S, dyn s t' ∧ focusFiber F dims t t') ∧
    Closed (focusFiber F dims) (Box dyn Safe) ∧
    (∀ s : S, Box dyn Safe s ↔ Box (inducedEdge F dims dyn) Safe s) := by
  have hLift : ∀ s t : S, inducedEdge F dims dyn s t →
      ∃ t' : S, dyn s t' ∧ focusFiber F dims t t' := by
    intro s t ⟨s', t', hSS', hTT', hDyn⟩
    rcases hTrans s' s t' (focusFiber_symm F dims hSS') hDyn with ⟨t₂, hDynS, hT'T2⟩
    exact ⟨t₂, hDynS, focusFiber_trans F dims hTT' hT'T2⟩
  have hBoxClosed : Closed (focusFiber F dims) (Box dyn Safe) := by
    intro s₁ hBox1 s₂ hFib t₂ hDyn2
    rcases hTrans s₂ s₁ t₂ (focusFiber_symm F dims hFib) hDyn2 with ⟨t₁, hDyn1, hT2T1⟩
    exact hSafeClosed t₁ (hBox1 t₁ hDyn1) t₂ (focusFiber_symm F dims hT2T1)
  refine ⟨hLift, hBoxClosed, fun s => ⟨?_, ?_⟩⟩
  · intro hBox t hEdge
    rcases hLift s t hEdge with ⟨t', hDyn, hTT'⟩
    exact hSafeClosed t' (hBox t' hDyn) t (focusFiber_symm F dims hTT')
  · intro hIndBox t hDyn
    exact hIndBox t ⟨s, t, focusFiber_refl F dims s, focusFiber_refl F dims t, hDyn⟩

/-- **Emergent Node Split Refutes Closed Cert (`emergentNodeSplitRefutesClosedCert`, P1 obstruction, `0` axioms):**
whenever two states `(s₁, s₂)` in the same emergent node split `Box dyn Safe`, every node-closed
certificate for `Box dyn Safe` fails soundness/completeness. -/
@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
theorem emergentNodeSplitRefutesClosedCert {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) (dyn : S → S → Prop) (Safe : S → Prop)
    {s₁ s₂ : S} (hMerge : focusFiber F dims s₁ s₂)
    (hB1 : Box dyn Safe s₁) (hnB2 : ¬ Box dyn Safe s₂) :
    ∀ cert : S → Prop, Closed (focusFiber F dims) cert →
      ¬ ((∀ u, Box dyn Safe u → cert u) ∧ (∀ u, cert u → Box dyn Safe u)) :=
  fun cert hC => (agreeRefutesClosedCert (Agree := focusFiber F dims) (PropU := Box dyn Safe)
    hMerge hB1 hnB2 cert hC).2.2

/-- Genuine non-identity transition on `Bool × Bool`: `(true, true)` stays at `(true, true)`,
`(true, false)` flips out to `(false, true)`, and `false`-first states stay at themselves. -/
private def mutualDyn : Bool × Bool → Bool × Bool → Prop
  | (true, true), (a', b') => a' = true ∧ b' = true
  | (true, false), (a', b') => a' = false ∧ b' = true
  | (false, b), (a', b') => a' = false ∧ b' = b

private def mutualSafe : Bool × Bool → Prop
  | (a, b) => a = true ∧ b = true

private theorem twoAxisFiberEq {x y : Bool × Bool}
    (hFib : focusFiber twoAxisFamily [.ax0, .ax1] x y) : x = y := by
  have h0 : twoAxisFamily.slice .ax0 y = twoAxisFamily.slice .ax0 x :=
    hFib .ax0 (List.mem_cons_self ..)
  have h1 : twoAxisFamily.slice .ax1 y = twoAxisFamily.slice .ax1 x :=
    hFib .ax1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rcases x with ⟨a1, b1⟩
  rcases y with ⟨a2, b2⟩
  simp only [twoAxisFamily] at h0 h1
  subst h0; subst h1
  rfl

/-- **Mutual Constitution Witness (`mutualConstitutionWitness`, `0` axioms):**
on `Bool × Bool` (`twoAxisFamily`) with genuine flip transition `mutualDyn` (`(true, false) ↦ (false, true)`):
(1) under the single-line node set `[.ax0]`, `(true, true)` and `(true, false)` collapse to the
    same focal node while splitting `Box mutualDyn mutualSafe`, refuting every `[.ax0]`-closed cert;
(2) adding the orthogonal line `.ax1` (`[.ax0, .ax1]`) satisfies `emergentGraphCoheresOfFiberRespecting`,
    closing `Box mutualDyn mutualSafe` on emergent nodes and matching `Box (inducedEdge ...)` everywhere. -/
theorem mutualConstitutionWitness :
    (focusFiber twoAxisFamily [.ax0] (true, true) (true, false) ∧
     Box mutualDyn mutualSafe (true, true) ∧
     ¬ Box mutualDyn mutualSafe (true, false) ∧
     (∀ cert : Bool × Bool → Prop, Closed (focusFiber twoAxisFamily [.ax0]) cert →
       ¬ ((∀ u, Box mutualDyn mutualSafe u → cert u) ∧
          (∀ u, cert u → Box mutualDyn mutualSafe u)))) ∧
    (Closed (focusFiber twoAxisFamily [.ax0, .ax1]) (Box mutualDyn mutualSafe) ∧
     (∀ s : Bool × Bool,
       Box mutualDyn mutualSafe s ↔
       Box (inducedEdge twoAxisFamily [.ax0, .ax1] mutualDyn) mutualSafe s)) := by
  have hMerge : focusFiber twoAxisFamily [.ax0] (true, true) (true, false) := by
    intro i hi
    cases hi with
    | head => rfl
    | tail _ hN => cases hN
  have hB1 : Box mutualDyn mutualSafe (true, true) := by
    intro t ht
    rcases t with ⟨ta, tb⟩
    rcases ht with ⟨ha, hb⟩
    exact ⟨ha, hb⟩
  have hnB2 : ¬ Box mutualDyn mutualSafe (true, false) := by
    intro hBox
    have hs : mutualSafe (false, true) := hBox (false, true) ⟨rfl, rfl⟩
    exact Bool.noConfusion hs.1
  have hTrans : ∀ s₁ s₂ t₁ : Bool × Bool,
      focusFiber twoAxisFamily [.ax0, .ax1] s₁ s₂ → mutualDyn s₁ t₁ →
      ∃ t₂ : Bool × Bool, mutualDyn s₂ t₂ ∧ focusFiber twoAxisFamily [.ax0, .ax1] t₁ t₂ := by
    intro s₁ s₂ t₁ hFib hDyn
    have hEq := twoAxisFiberEq hFib
    subst hEq
    exact ⟨t₁, hDyn, focusFiber_refl twoAxisFamily [.ax0, .ax1] t₁⟩
  have hSafeClosed : Closed (focusFiber twoAxisFamily [.ax0, .ax1]) mutualSafe := by
    intro x hx y hFib
    have hEq := twoAxisFiberEq hFib
    subst hEq
    exact hx
  have hCoh := emergentGraphCoheresOfFiberRespecting
    twoAxisFamily [.ax0, .ax1] mutualDyn mutualSafe hTrans hSafeClosed
  exact ⟨⟨hMerge, hB1, hnB2, emergentNodeSplitRefutesClosedCert
      twoAxisFamily [.ax0] mutualDyn mutualSafe hMerge hB1 hnB2⟩,
    ⟨hCoh.2.1, hCoh.2.2⟩⟩

/-- The emergent node read as an observation: the list of incident slice values along `dims`. -/
def nodeImage {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I) (s : S) : List Obs :=
  dims.map (fun i => F.slice i s)

/-- Two states in the same emergent node (`focusFiber F dims`) have the same `nodeImage`. -/
theorem nodeImageEqOfFocusFiber {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) :
    ∀ (dims : List I) {s t : S}, focusFiber F dims s t → nodeImage F dims s = nodeImage F dims t
  | [], _, _, _ => rfl
  | i :: rest, s, t, h =>
    show F.slice i s :: nodeImage F rest s = F.slice i t :: nodeImage F rest t from
    congr (congrArg List.cons (h i (List.mem_cons_self ..)).symm)
      (nodeImageEqOfFocusFiber F rest (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- The `DynamicFiberSplit` carried by an emergent-node split on the node stage
`obsLiveStage (nodeImage F dims) (Box dyn Safe)`, once a decidable probe sound for
`Box dyn Safe` is supplied (built through `Dao.Core.Openness.DynamicFiberSplit.ofAgreeWitness`).
The probe is a hypothesis: `Box dyn Safe` quantifies over all successors, so for arbitrary `dyn`
no probe is constructible without classical choice (`unmapped_yet` in general). -/
def emergentNodeSplit {S : Type u} {I : Type v} {Obs : Type u}
    (F : SliceFamily S I Obs) (dims : List I) (dyn : S → S → Prop) (Safe : S → Prop)
    (probe : S → Bool) (probeSound : ∀ s : S, probe s = true ↔ Box dyn Safe s)
    {s₁ s₂ : S} (hMerge : focusFiber F dims s₁ s₂)
    (hB1 : Box dyn Safe s₁) (hnB2 : ¬ Box dyn Safe s₂) :
    DynamicFiberSplit (obsLiveStage (nodeImage F dims) (Box dyn Safe)) :=
  DynamicFiberSplit.ofAgreeWitness (O := obsLiveStage (nodeImage F dims) (Box dyn Safe))
    PUnit.unit probe probeSound (nodeImageEqOfFocusFiber F dims hMerge) hB1 hnB2

/-- **Emergent Node Split Opens an Endogenous Dimension (`emergentNodeSplitOpensEndogenousDimension`, P1 ⇄ P4, `0` axioms):**
the obstruction of `emergentNodeSplitRefutesClosedCert`, given one decidable probe for
`Box dyn Safe`, is an instance of `Dao.Core.Openness.endogenousGenesisOfAgreeWitness`:
(1) every node-closed certificate for `Box dyn Safe` fails;
(2) `endogenousSigmaGenesis` on the node stage breaks `SealingConstraint`;
(3) the opened stage separates `s₁` from `s₂`: the field grows a line the node did not carry. -/
theorem emergentNodeSplitOpensEndogenousDimension {S : Type u} {I : Type v} {Obs : Type u}
    (F : SliceFamily S I Obs) (dims : List I) (dyn : S → S → Prop) (Safe : S → Prop)
    (probe : S → Bool) (probeSound : ∀ s : S, probe s = true ↔ Box dyn Safe s)
    {s₁ s₂ : S} (hMerge : focusFiber F dims s₁ s₂)
    (hB1 : Box dyn Safe s₁) (hnB2 : ¬ Box dyn Safe s₂) :
    (∀ cert : S → Prop, Closed (focusFiber F dims) cert →
      ¬ ((∀ u, Box dyn Safe u → cert u) ∧ (∀ u, cert u → Box dyn Safe u))) ∧
    ¬ SealingConstraint
      (endogenousSigmaGenesis
        (emergentNodeSplit F dims dyn Safe probe probeSound hMerge hB1 hnB2)
        (fun _ => true) rfl).base ∧
    (endogenousSigmaStage (obsLiveStage (nodeImage F dims) (Box dyn Safe)) (fun _ => true)).obs
        ((endogenousSigmaGenesis
          (emergentNodeSplit F dims dyn Safe probe probeSound hMerge hB1 hnB2)
          (fun _ => true) rfl).embedState s₁) ≠
      (endogenousSigmaStage (obsLiveStage (nodeImage F dims) (Box dyn Safe)) (fun _ => true)).obs
        ((endogenousSigmaGenesis
          (emergentNodeSplit F dims dyn Safe probe probeSound hMerge hB1 hnB2)
          (fun _ => true) rfl).embedState s₂) :=
  let h := endogenousGenesisOfAgreeWitness
    (O := obsLiveStage (nodeImage F dims) (Box dyn Safe)) PUnit.unit
    probe probeSound (nodeImageEqOfFocusFiber F dims hMerge) hB1 hnB2 (fun _ => true) rfl
  ⟨emergentNodeSplitRefutesClosedCert F dims dyn Safe hMerge hB1 hnB2, h.2.1, h.2.2.1⟩

/-- Constructive probe for `Box mutualDyn mutualSafe`: only `(true, true)` stays safe. -/
private def mutualProbe (p : Bool × Bool) : Bool := p.1 && p.2

private theorem mutualProbeSound :
    ∀ s : Bool × Bool, mutualProbe s = true ↔ Box mutualDyn mutualSafe s
  | (true, true) => ⟨fun _ t ht => by
      rcases t with ⟨ta, tb⟩
      rcases ht with ⟨ha, hb⟩
      exact ⟨ha, hb⟩, fun _ => rfl⟩
  | (true, false) => ⟨fun h => Bool.noConfusion h,
      fun hBox => Bool.noConfusion (hBox (false, true) ⟨rfl, rfl⟩).1⟩
  | (false, b) => ⟨fun h => Bool.noConfusion h,
      fun hBox => Bool.noConfusion (hBox (false, b) ⟨rfl, rfl⟩).1⟩

/-- Finite `0`-axiom witness: the `mutualConstitutionWitness` blindspot under `[.ax0]` —
`(true, true)` and `(true, false)` share a node yet split `Box mutualDyn mutualSafe` — with the
constructive `mutualProbe` opens a verified dimension on the node stage. -/
theorem mutualNodeGenesisWitness :
    ∃ split : DynamicFiberSplit
        (obsLiveStage (nodeImage twoAxisFamily [.ax0]) (Box mutualDyn mutualSafe)),
      split.stateA = (true, true) ∧ split.stateB = (true, false) ∧
      ¬ SealingConstraint (endogenousSigmaGenesis split (fun _ => true) rfl).base := by
  have hMerge : focusFiber twoAxisFamily [.ax0] (true, true) (true, false) := by
    intro i hi
    cases hi with
    | head => rfl
    | tail _ hN => cases hN
  exact ⟨emergentNodeSplit twoAxisFamily [.ax0] mutualDyn mutualSafe mutualProbe mutualProbeSound
      hMerge ((mutualProbeSound (true, true)).mp rfl)
      (fun h => Bool.noConfusion ((mutualProbeSound (true, false)).mpr h)),
    rfl, rfl, endogenousGenesisBreaksSealing _ _ _⟩

/-! ## 2. Field vs. Field-Image (`场` vs. `场的象`) -/

/-- Action system guided by a compressed field-image `img : S → Img` and policy `pol : Img → Act`. -/
structure FieldImageAction (S : Type u) (Act : Type v) (Img : Type w) where
  step : S → Act → S
  img : S → Img
  pol : Img → Act

/-- Closed-loop trajectory iterating `s ↦ step s (pol (img s))`. -/
def guidedIter {S : Type u} {Act : Type v} {Img : Type w}
    (A : FieldImageAction S Act Img) : Nat → S → S
  | 0, s => s
  | n + 1, s => guidedIter A n (A.step s (A.pol (A.img s)))

/-- **Faithful Field-Image Guides Viable Action (`faithfulFieldImageGuidesViableAction`, P2 construction, `0` axioms):**
whenever an invariant basin `K` satisfies `K ⊆ Viable` and closure under the image-guided transition
`s ↦ A.step s (A.pol (A.img s))`, every `s` in `K` lies in `Gfp` and remains `Viable` along
all future steps of `guidedIter A t s` without requiring god's-eye access to the whole field. -/
@[pillar P2 construction, refines Dao.Core.Persistence.neutralPairGfpViability]
theorem faithfulFieldImageGuidesViableAction {S : Type u} {Act : Type v} {Img : Type w}
    (A : FieldImageAction S Act Img) (K Viable : S → Prop)
    (hWithin : ∀ s : S, K s → Viable s)
    (hStepClosed : ∀ s : S, K s → K (A.step s (A.pol (A.img s))))
    {s : S} (hs : K s) :
    Gfp (guardBoxOp (fun x x' => x' = A.step x (A.pol (A.img x))) Viable) s ∧
    (∀ t : Nat, Viable (guidedIter A t s)) := by
  have hClosedRel : Closed (fun x x' => x' = A.step x (A.pol (A.img x))) K := by
    intro x hx x' hEq
    exact hEq ▸ hStepClosed x hx
  have hPost : PostFixed (guardBoxOp (fun x x' => x' = A.step x (A.pol (A.img x))) Viable) K :=
    (postFixedGuardBoxOpIff (fun x x' => x' = A.step x (A.pol (A.img x))) Viable K).mpr
      ⟨hWithin, hClosedRel⟩
  have hGfp : Gfp (guardBoxOp (fun x x' => x' = A.step x (A.pol (A.img x))) Viable) s :=
    gfpGreatest hPost s hs
  have hIterK : ∀ t : Nat, ∀ x : S, K x → K (guidedIter A t x) := by
    intro t
    induction t with
    | zero => intro x hx; exact hx
    | succ n ih =>
      intro x hx
      exact ih (A.step x (A.pol (A.img x))) (hStepClosed x hx)
  exact ⟨hGfp, fun t => hWithin _ (hIterK t s hs)⟩

/-- **Field-Image Never Equals Exhaustive Field (`fieldImageNeverEqualsExhaustiveField`, P1 obstruction, `0` axioms):**
whenever the field-image `A.img` merges two states `(s₁, s₂)` that split `Viable`:
(1) every `A.img`-closed certificate fails soundness/completeness on `Viable`;
(2) every policy factoring solely through `A.img` emits the exact same action at `s₁` and `s₂`. -/
@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
theorem fieldImageNeverEqualsExhaustiveField {S : Type u} {Act : Type v} {Img : Type w}
    (A : FieldImageAction S Act Img) (Viable : S → Prop) {s₁ s₂ : S}
    (hImgEq : A.img s₁ = A.img s₂)
    (hV1 : Viable s₁) (hnV2 : ¬ Viable s₂) :
    (∀ cert : S → Prop, Closed (fun x y => A.img x = A.img y) cert →
      ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u))) ∧
    (A.pol (A.img s₁) = A.pol (A.img s₂)) :=
  ⟨fun cert hC => (agreeRefutesClosedCert (Agree := fun x y => A.img x = A.img y)
      (PropU := Viable) hImgEq hV1 hnV2 cert hC).2.2,
   congrArg A.pol hImgEq⟩

/-! ## 3. The Intersubjective Trilemma (`齐同` vs. `乱` vs. `和`) -/

/-- **Coercive Uniformity Blinds Distinct Perspective (`coerciveUniformityBlindsDistinctSlice`, P1 obstruction, `0` axioms):**
enforcing `dimsA` universally while suppressing an orthogonal perspective `dB` that splits `(s₁, s₂)`
on `SharedBase`:
(1) refutes every `focusFiber F dimsA`-closed collective certificate;
(2) proves that restoring `dB` (`dB :: dimsA`) strictly refines `focusFiber F dimsA` and separates `(s₁, s₂)`. -/
@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
theorem coerciveUniformityBlindsDistinctSlice {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dimsA : List I) (dB : I)
    (SharedBase : S → Prop) {s₁ s₂ : S}
    (hAgreeA : focusFiber F dimsA s₁ s₂)
    (hSplitB : F.slice dB s₂ ≠ F.slice dB s₁)
    (hS1 : SharedBase s₁) (hnS2 : ¬ SharedBase s₂) :
    (∀ cert : S → Prop, Closed (focusFiber F dimsA) cert →
      ¬ ((∀ u, SharedBase u → cert u) ∧ (∀ u, cert u → SharedBase u))) ∧
    (∀ x y : S, focusFiber F (dB :: dimsA) x y → focusFiber F dimsA x y) ∧
    (¬ focusFiber F (dB :: dimsA) s₁ s₂) :=
  let hRef := orthogonalSliceRefinesFocus F dB dimsA hAgreeA hSplitB SharedBase hS1 hnS2
  ⟨hRef.2.2, hRef.1, hRef.2.1⟩

/-- **Isolated Silos Fail Shared Base (`isolatedSilosFailSharedBase`, P3 obstruction, `0` axioms):**
when two disconnected agents each miss a split on `SharedBase` within their own private slice
lists `dimsA` and `dimsB`, neither agent alone admits a sound and complete `SharedBase` cert. -/
@[pillar P3 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
theorem isolatedSilosFailSharedBase {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dimsA dimsB : List I)
    (SharedBase : S → Prop) {u₁ u₂ v₁ v₂ : S}
    (hAgreeA : focusFiber F dimsA u₁ u₂) (hu1 : SharedBase u₁) (hnu2 : ¬ SharedBase u₂)
    (hAgreeB : focusFiber F dimsB v₁ v₂) (hv1 : SharedBase v₁) (hnv2 : ¬ SharedBase v₂) :
    (∀ certA : S → Prop, Closed (focusFiber F dimsA) certA →
      ¬ ((∀ w, SharedBase w → certA w) ∧ (∀ w, certA w → SharedBase w))) ∧
    (∀ certB : S → Prop, Closed (focusFiber F dimsB) certB →
      ¬ ((∀ w, SharedBase w → certB w) ∧ (∀ w, certB w → SharedBase w))) :=
  ⟨fun certA hA => (agreeRefutesClosedCert (Agree := focusFiber F dimsA) (PropU := SharedBase)
      hAgreeA hu1 hnu2 certA hA).2.2,
   fun certB hB => (agreeRefutesClosedCert (Agree := focusFiber F dimsB) (PropU := SharedBase)
      hAgreeB hv1 hnv2 certB hB).2.2⟩

/-- **Intersubjective Joint Mirror Restores Shared Base (`intersubjectiveJointMirrorRestoresSharedBase`, P3 construction, `0` axioms):**
combining distinct slice lists `dimsA` and `dimsB` into `dimsA ++ dimsB` without erasing either
perspective strictly refines both `focusFiber F dimsA` and `focusFiber F dimsB`; whenever
`SharedBase` is invariant on joint fibers `focusFiber F (dimsA ++ dimsB)` while each silo alone
merges a split `(u₁, u₂)` / `(v₁, v₂)`, the joint mirror yields an exact `Closed` certificate
and separates both blindspots. -/
@[pillar P3 construction, refines Dao.Core.Observation.wideningRefinesSeparates]
theorem intersubjectiveJointMirrorRestoresSharedBase {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dimsA dimsB : List I)
    (SharedBase : S → Prop)
    (hJointClosed : Closed (focusFiber F (dimsA ++ dimsB)) SharedBase)
    {u₁ u₂ v₁ v₂ : S}
    (hAgreeA : focusFiber F dimsA u₁ u₂) (hu1 : SharedBase u₁) (hnu2 : ¬ SharedBase u₂)
    (hAgreeB : focusFiber F dimsB v₁ v₂) (hv1 : SharedBase v₁) (hnv2 : ¬ SharedBase v₂) :
    (∀ x y : S, focusFiber F (dimsA ++ dimsB) x y → focusFiber F dimsA x y) ∧
    (∀ x y : S, focusFiber F (dimsA ++ dimsB) x y → focusFiber F dimsB x y) ∧
    (¬ focusFiber F (dimsA ++ dimsB) u₁ u₂) ∧
    (¬ focusFiber F (dimsA ++ dimsB) v₁ v₂) ∧
    Closed (focusFiber F (dimsA ++ dimsB)) SharedBase := by
  have hRefA : ∀ x y : S, focusFiber F (dimsA ++ dimsB) x y → focusFiber F dimsA x y :=
    fun _ _ h i hi => h i (memAppendLeft hi)
  have hRefB : ∀ x y : S, focusFiber F (dimsA ++ dimsB) x y → focusFiber F dimsB x y :=
    fun _ _ h i hi => h i (memAppendRight dimsA hi)
  have hSepA := wideningRefinesSeparates
    (AgreeCoarse := focusFiber F dimsA)
    (AgreeWide := focusFiber F (dimsA ++ dimsB))
    (PropU := SharedBase)
    hRefA hAgreeA hu1 hnu2 ⟨SharedBase, hJointClosed, fun _ => Iff.rfl⟩
  have hSepB := wideningRefinesSeparates
    (AgreeCoarse := focusFiber F dimsB)
    (AgreeWide := focusFiber F (dimsA ++ dimsB))
    (PropU := SharedBase)
    hRefB hAgreeB hv1 hnv2 ⟨SharedBase, hJointClosed, fun _ => Iff.rfl⟩
  exact ⟨hRefA, hRefB, hSepA.2.2.1, hSepB.2.2.1, hJointClosed⟩

/-- Concrete `0`-axiom witness separating `齐同` (coercive collapse to `dimsA = [.ax0]`), `乱`
(isolated silos `[.ax0]` and `[.ax1]`), and `和` (joint mirror `[.ax0, .ax1]`) over `Bool × Bool`. -/
theorem intersubjectiveTrilemmaWitness :
    let SharedBase : Bool × Bool → Prop := fun p => p.1 = true ∧ p.2 = true
    (∀ certA : Bool × Bool → Prop, Closed (focusFiber twoAxisFamily [.ax0]) certA →
      ¬ ((∀ w, SharedBase w → certA w) ∧ (∀ w, certA w → SharedBase w))) ∧
    (∀ certB : Bool × Bool → Prop, Closed (focusFiber twoAxisFamily [.ax1]) certB →
      ¬ ((∀ w, SharedBase w → certB w) ∧ (∀ w, certB w → SharedBase w))) ∧
    Closed (focusFiber twoAxisFamily [.ax0, .ax1]) SharedBase := by
  intro SharedBase
  have hAgreeA : focusFiber twoAxisFamily [.ax0] (true, true) (true, false) := by
    intro i hi
    cases hi with
    | head => rfl
    | tail _ hN => cases hN
  have hAgreeB : focusFiber twoAxisFamily [.ax1] (true, true) (false, true) := by
    intro i hi
    cases hi with
    | head => rfl
    | tail _ hN => cases hN
  have hSilos := isolatedSilosFailSharedBase twoAxisFamily [.ax0] [.ax1] SharedBase
    hAgreeA ⟨rfl, rfl⟩ (fun h => Bool.noConfusion h.2)
    hAgreeB ⟨rfl, rfl⟩ (fun h => Bool.noConfusion h.1)
  have hJoint : Closed (focusFiber twoAxisFamily ([.ax0] ++ [.ax1])) SharedBase := by
    intro x hx y hFib
    have hEq := twoAxisFiberEq hFib
    subst hEq
    exact hx
  exact ⟨hSilos.1, hSilos.2, hJoint⟩

/-- **Cross-Context Scalar Collapse Refutes Harmony (`crossContextScalarCollapseRefutesHarmony`, P3 obstruction, `0` axioms):**
instantiates `Dao.Core.Composition.totalRefutesCrossedRelations`: crossed viability demands
across distinct agents/contexts cannot be faithfully compressed into any scalar total preorder. -/
@[pillar P3 obstruction, refines Dao.Core.Composition.totalRefutesCrossedRelations]
theorem crossContextScalarCollapseRefutesHarmony {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) :=
  totalRefutesCrossedRelations live le hTotal hCA hCnB hDB hDnA

/-! ## 4. The Open Generative Fixed Point (`开放生成不动点 / 北极星`) -/

/-- **Static Map Diagonal Refutation (`sealedMapRefutedByDiagonalOpenness`, P4 obstruction, `0` axioms):**
any finite or static self-indexed map `vocab : S → S → Bool` fails to name its own diagonal
flip `fun s => !(vocab s s)`, refuting any closed "content-complete" fixed point. -/
@[pillar P4 obstruction, refines Dao.Core.Openness.gapUnsaid]
theorem sealedMapRefutedByDiagonalOpenness {S : Type u} (vocab : S → S → Bool) :
    ¬ Says (@Eq Bool) vocab (fun s => !(vocab s s)) :=
  gapUnsaid flipMoves vocab

/-- Finite chain of constructive endogenous dimension-opening transitions (`开维`). -/
inductive OpenExtensionChain : OntologyStage.{u} → OntologyStage.{u} → Type (u + 1) where
  | single {O₁ O₂ : OntologyStage.{u}} (e : OpenDimExtension O₁ O₂) :
      OpenExtensionChain O₁ O₂
  | step {O₁ O₂ O₃ : OntologyStage.{u}} (e : OpenDimExtension O₁ O₂)
      (rest : OpenExtensionChain O₂ O₃) : OpenExtensionChain O₁ O₃

/-- Collapse any finite `OpenExtensionChain` into its composite `OpenDimExtension`. -/
def OpenExtensionChain.collapse :
    {O₁ O₂ : OntologyStage.{u}} → OpenExtensionChain O₁ O₂ → OpenDimExtension O₁ O₂
  | _, _, .single e => e
  | _, _, .step e rest => e.comp rest.collapse

/-- **Open Generative Rhythm Invariance (`openGenerativeRhythmInvariance`, P4 construction, `0` axioms):**
across **any** finite chain `ch : OpenExtensionChain O₀ Oₙ` of endogenous dimension-opening steps,
two meta-invariants hold strictly between `O₀` and `Oₙ` (and thus at every prefix horizon along
the chain, forming the true open "North Star" fixed point):
(1) **Conservative Preservation:** every universal structural invariant `P` and live context `O₀.live c`
    lifts losslessly between `O₀` and `Oₙ`;
(2) **Persistent Non-Sealing Openness:** `¬ SealingConstraint ch.collapse.base` holds invariantly. -/
@[pillar P4 construction, refines Dao.Core.Openness.endogenousSigmaGenesis]
theorem openGenerativeRhythmInvariance {O₀ Oₙ : OntologyStage.{u}}
    (ch : OpenExtensionChain O₀ Oₙ) :
    (∀ P : O₀.State → Prop,
      (∀ s₀ : O₀.State, P s₀) ↔ (∀ sₙ : Oₙ.State, P (ch.collapse.base.projState sₙ))) ∧
    (∀ c : O₀.Ctx,
      (∀ s₀ : O₀.State, O₀.live c s₀) ↔
        (∀ sₙ : Oₙ.State, Oₙ.live (ch.collapse.base.embedCtx c) sₙ)) ∧
    (¬ SealingConstraint ch.collapse.base) :=
  ⟨fun P => ch.collapse.conservativeTheoremLift P,
   fun c => ch.collapse.conservativeLiveLift c,
   ch.collapse.breaksSealing⟩

/-! ## 5. "Understanding How to Understand" Across Heterogeneous Agents -/

/-- **Shared Meta-Grammar Calibrates Distinct Agents (`sharedMetaGrammarCalibratesDistinctAgents`, P1 construction, `0` axioms):**
for two heterogeneous agents on distinct state carriers `S_A` and `S_B` with distinct slice
families `(F_A, dimsA)` and `(F_B, dimsB)` linked by a directional fiber-respecting bridge `h : S_A → S_B`:
(1) every `focusFiber F_B dimsB`-closed structural invariant `SafeB` pulls back cleanly to a
    `focusFiber F_A dimsA`-closed invariant `fun x => SafeB (h x)`;
(2) whenever `A` witnesses a split `(x, y)` inside `focusFiber F_A dimsA` on `fun u => SafeB (h u)`,
    `B`'s image `(h x, h y)` is provably trapped in a `focusFiber F_B dimsB` blindspot refuting
    every `B`-closed certificate for `SafeB`. -/
@[pillar P1 construction]
theorem sharedMetaGrammarCalibratesDistinctAgents
    {S_A S_B : Type u} {I_A I_B : Type v} {Obs_A Obs_B : Type w}
    (F_A : SliceFamily S_A I_A Obs_A) (dimsA : List I_A)
    (F_B : SliceFamily S_B I_B Obs_B) (dimsB : List I_B)
    (h : S_A → S_B)
    (hBridge : ∀ x y : S_A, focusFiber F_A dimsA x y → focusFiber F_B dimsB (h x) (h y))
    (SafeB : S_B → Prop) :
    (Closed (focusFiber F_B dimsB) SafeB →
      Closed (focusFiber F_A dimsA) (fun x => SafeB (h x))) ∧
    (∀ {x y : S_A}, focusFiber F_A dimsA x y → SafeB (h x) → ¬ SafeB (h y) →
      focusFiber F_B dimsB (h x) (h y) ∧
      ∀ certB : S_B → Prop, Closed (focusFiber F_B dimsB) certB →
        ¬ ((∀ u, SafeB u → certB u) ∧ (∀ u, certB u → SafeB u))) := by
  refine ⟨fun hClosedB x hx y hFibA => hClosedB (h x) hx (h y) (hBridge x y hFibA),
          fun hFibA hSx hnSy => ⟨hBridge _ _ hFibA, fun certB hClosedB => ?_⟩⟩
  exact (agreeRefutesClosedCert (Agree := focusFiber F_B dimsB) (PropU := SafeB)
    (hBridge _ _ hFibA) hSx hnSy certB hClosedB).2.2

/-! ## 6. Permanent Firewalls Protecting the North Star (`验 ⊭` & `独 ⊭`) -/

/-- **Finite Field Consensus Never Certifies Eternity (`finiteFieldConsensusNeverCertifiesEternity`, P1 obstruction, `0` axioms, `验 ⊭`):**
instantiates `Dao.Core.Boundaries.soundPrefixMonitorPassesBad`: any sound intersubjective monitor
reading only finite history `T` passes a trajectory that tears at `T + 1`. -/
@[pillar P1 obstruction, refines Dao.Core.Boundaries.soundPrefixMonitorPassesBad]
theorem finiteFieldConsensusNeverCertifiesEternity {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {HealthyField : Tr → Prop}
    {tGood tTearLater : Tr}
    (hSamePrefix : prefixOf T tGood = prefixOf T tTearLater)
    (hGood : HealthyField tGood)
    (monitorFlags : Q → Bool)
    (hSound : ∀ t, HealthyField t → monitorFlags (prefixOf T t) = false) :
    monitorFlags (prefixOf T tTearLater) = false :=
  soundPrefixMonitorPassesBad prefixOf T hSamePrefix hGood monitorFlags hSound

/-- **Field-Image Illuminates Without Coercing Being (`fieldImageIlluminatesWithoutCoercingBeing`, P1 obstruction, `0` axioms, `独 ⊭`):**
instantiates `Dao.Core.Boundaries.ParamIndep.notEntails`: any stance-invariant (`ParamIndep`)
descriptive meta-law of the field-image never entails a normative way-of-being `WayTarget : V → Prop`
whenever an alternative stance violates `WayTarget` (protecting the freedom of `THEWAY.md`). -/
@[pillar P1 obstruction, refines Dao.Core.Boundaries.ParamIndep.notEntails]
theorem fieldImageIlluminatesWithoutCoercingBeing {D : Type u} {V : Type v}
    {metaLaw : D → V → Prop} (ind : ParamIndep metaLaw)
    {WayTarget : V → Prop}
    (hEntails : ∀ d v, metaLaw d v → WayTarget v)
    {v₀ : V} (hFails : ¬ WayTarget v₀) {d : D} {v : V} :
    ¬ metaLaw d v :=
  ind.notEntails hEntails hFails

end Dao.Core.IntersubjectiveField
