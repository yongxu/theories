import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.SymmetryComposition
import Dao.Alignment.Theory.GuardedScalar
import Dao.Alignment.Theory.LocalPairing
import Dao.Alignment.Theory.PhaseAlignmentWalls
import Dao.Alignment.Theory.MultiAgentCoSelection

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Relative offsets, a loop audit and a first-speaker tie-break: separate results

**Main theorem.** `loopHolonomyAuditStrictlyStrongerThanPairwiseAudit`: Global gauge consistency is equivalent to the loop holonomy audit, whereas pairwise compatibility can hold even when loop holonomy fails.

(`Dao.Alignment.Theory.RelativeAlignmentArchitecture`)

## Honest Scope, Assumptions & Boundaries

This module is a strictly constructive (`Init`-only, zero Mathlib, zero
classical choice, zero `funext`, zero `.injEq`, no `sorry`, zero `omega`,
zero `simp`) Lean 4 formalization restating three alignment-side results in the vocabulary of
`Dao.Core.Structure.SymmetryComposition` (3b by its holonomy theorem, 4a by its blindness theorem,
4b by the `boolXorGroup` action only), plus three principles and `threeWayAlignmentFork`.

### What Is Proved Inside This Model

1. **§1 — Proof-Term Specializations into `SymmetryComposition` (Tracks 3b, 4a, 4b):**
   - Track 3b (`localPairingInstantiatesHolonomyNet`): embeds any pairing graph `(H, pair)` into
     a `GroupHolonomyNet boolXorGroup` whose edges carry `true : Bool`, proves
     `LocalPairing.Splits pair pick` matches the global-gauge condition (so
     `(∃ pick, LocalPairing.Splits pair pick) ↔ GlobalGauge (localPairingNet pair)`), lifts any
     odd closed walk `LocalPairing.Walk pair a a true` into an existential nontrivial `NetWalk`
     loop (eliminating `Prop → Prop` constructively!), and invokes
     `SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge` to refute `∃ pick, Splits pair pick`.
     Includes the concrete 3-vertex triangle corollary matching `LocalPairing.triangle`.
   - Track 4a (`phaseWallsInstantiatesMotherLaw`): constructs `phaseConjSys : CarrierGroupSys Bool PhaseVal`
     (`boolXorGroup` acting by complex conjugation `conj csRing`), proves
     `LocalObsInv phaseConjSys (realInvObs csRing)`, realizes `pairAntiAligned` as the asynchronous
     `(false, true)` flip of `pairAligned`, and invokes
     `SymmetryComposition.pairLocalBlindToRelativeSymmetry` directly alongside
     `PhaseAlignmentWalls.localRealMonitorBlindToRelativeChirality`.
   - Track 4b (`coSelectionInstantiatesMotherLaw`): constructs
     `codeSymbolSwapSys : CarrierGroupSys Bool CodeSymbol` (`boolXorGroup` acting by
     `CodeSymbol.swap`), proves `MultiAgentCoSelection.swapSymbols` is the diagonal `Δ(ℤ₂)` action
     on `CodePair`, proves `SymbolSym` is equivalent to diagonal `Δ(ℤ₂)` equivariance, and connects
     `MultiAgentCoSelection.symmetricRuleNeverBreaksDisagreement` (`Q13`) directly to diagonal
     symmetry invariance.

2. **§2 — Principle 1 (`relativeOffsetRestoresGuardedScalar`):**
   - For ANY group `grp : GroupStruct G` with `[DecidableEq G]` and nontrivial `g₀ ≠ grp.one`,
     defines `relInterface grp p := grp.mul (grp.inv p.1) p.2` on `G × G`.
   - Proves:
     (1) `relInterface` is strictly invariant under diagonal `Δ(G)` left-shifts, so it never
         exposes or forces a global orientation (via `Boundaries.ParamIndep.notEntails` on
         `(1, 1)` vs `(g₀, g₀)`);
     (2) The local-only observation, defined here as the constant `((), ())`, fails `GSReadable`
         and refutes every closed certificate via `Observation.agreeRefutesClosedCert` between
         `(1, 1)` and `(1, g₀)`;
     (3) Viability is defined as offset `grp.one`. When the observation contains that offset,
         all four `GuardedScalar` guards hold (`GSDomain`, `GSReadable`, `GSOrderSound`,
         `GSExecutable`).

3. **§3 — Principle 2 (`loopHolonomyAuditStrictlyStrongerThanPairwiseAudit`):**
   - Defines 3-agent compatibility network `TriAgentNet` over `GroupHolonomyNet boolXorGroup`
     with edge transitions `(t01, t12, t20) : Bool × Bool × Bool`.
   - Defines `PairwiseCompatAudit` (every edge admits locally compatible endpoint orientations,
     plus direct `HorizonAtlas.PairwiseOverlapConsistent` link on the Möbius twist) and
     `LoopHolonomyAudit` (`(t01 ^^ t12 ^^ t20) = false`).
   - Proves `GlobalGauge ↔ LoopHolonomyAudit`, that EVERY `TriAgentNet` passes
     `PairwiseCompatAudit`, and that both Möbius `(false, false, true)` and all-opposite
     `(true, true, true)` pass `PairwiseCompatAudit`, FAIL `GlobalGauge` (via
     `SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`), and are caught by
     `¬ LoopHolonomyAudit`.

4. **§4 — Principle 3 (`groupDoublySymmetricRuleTrapsMismatch`,
   `firstSpeakerBreaksGroupDeadlock`):**
   - Generalizes `MultiAgentCoSelection` `Q13` to any `grp : GroupStruct G` with an involutive
     nontrivial element `g₀ ≠ grp.one`, `grp.mul g₀ g₀ = grp.one`: every deterministic rule
     satisfying `GroupAgentSym ∧ GroupLeftGaugeSym` traps `(grp.one, g₀)` inside
     `ViabilityKernel ... (fun p => p.1 ≠ p.2)` forever.
   - Defines `GroupTurnState G` and `groupRotatingAdoptProcess G`: preserves full
     `GroupLeftGaugeSym` (plus `Boundaries.ParamIndep.notEntails` on global gauge), alternates
     `speaker` every step (`GroupSpeakerAlternates`), and breaks deadlock in 1 step by letting
     the **initial speaker (`s₀.speaker`) unilaterally lock in the consensus pair** forever
     (later turns only toggle `speaker` and never alter `pair`). Same step-1 lock-in holds in
     the conjoined `MultiAgentCoSelection.firstSpeakerSettlesCode`.

5. **§5 — Flagship (`threeWayAlignmentFork`):**
   - Clean proof-term conjunction of Horn 1 (local-only fails), Horn 2 (no ring-compatible order
     on phases, no global gauge on a twisted 3-cycle, no entailed convention; no sovereign is
     modelled), and Horn 3 (relative interface, loop audit and initial-speaker tie-break).

### Honest Scope & Empirical Non-Claims

- **Formal structural theorems only — NOT empirical LLM verification:** All results here are
  structural theorems proved inside finite/algebraic models (`GroupStruct G`, `Bool`, `PhaseVal`,
  `CodePair`, `TriAgentNet`, and the discrete processes in `MultiAgentCoSelection`). They do
  **not** claim empirical verification on real LLMs, humans, or deployed organizations, and they do
  **not** close `docs/LOOP.md` `L5`, `L10`, `L11`, or `Q14`.
- **Two-Layer Boundary (Symbol Coordination vs. Shared Conservation Accounting):**
  `RelativeAlignmentArchitecture` gives one tie-break in which the initial speaker decides; it does
  **not** show coordination without a decider, nor that finite shared ecological/resource
  floors (`Dao.Alignment.Theory.ConcurrentHandoffBounds` §2 `Q10`) survive without a transparent
  shared aggregate conservation constraint (`sharedFloor + totalDraw ≤ env + regen`). Hard
  conservation accounting is a transparent budget/physics gate, not a value-choosing sovereign.
- **Channel Transmission vs. Epistemic Genesis:** Interface/handoff bounds
  (`ConcurrentHandoffBounds` §§4–5) characterize what state bits a channel must preserve once
  sensed; they do **not** explain zero-prompt autonomous discovery of novel failure dimensions
  (`Q14` / `Dao.Alignment.Theory.OnlineDistinctionGenesis`).
- **Compiler-generated `SizeOf` caveat:** Data inductives declared in this file (`PairingEdge`,
  `RelAct`, `TriVertex`, `TriEdge`, `TriAgentNet`, `GroupTurnState`) and in transitive imports keep
  Lean `v4.30.0-rc2` defaults `genSizeOf` / `genSizeOfSpec` (`true`), so compiler-generated
  `Nat`-valued `SizeOf` declarations exist for them; `Lean.collectAxioms` does not exclude those.
-/

namespace Dao.Alignment.Theory.RelativeAlignmentArchitecture

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.Structure.SymmetryComposition
open Dao.Core.Number.ComplexAlgebra
open Dao.Alignment.Theory.GuardedScalar
open Dao.Alignment.Theory.LocalPairing
open Dao.Alignment.Theory.PhaseAlignmentWalls
open Dao.Alignment.Theory.MultiAgentCoSelection

universe u v w

/-! ## §0. Small Boolean & Group Helpers -/

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem trueNeFalse : true ≠ false :=
  fun h => falseNeTrue h.symm

private theorem boolXorComm (a b : Bool) : boolXor a b = boolXor b a :=
  match a, b with
  | false, false => rfl
  | false, true  => rfl
  | true,  false => rfl
  | true,  true  => rfl

private theorem boolXorTrueEqIffNe (a b : Bool) :
    b = boolXor true a ↔ a ≠ b :=
  match a, b with
  | false, false => ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩
  | false, true  => ⟨fun _ => falseNeTrue, fun _ => rfl⟩
  | true,  false => ⟨fun _ => trueNeFalse, fun _ => rfl⟩
  | true,  true  => ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩

private theorem grpMulInvSelf {G : Type u} (grp : GroupStruct G) (a b : G) :
    grp.mul b (grp.inv (grp.mul (grp.inv a) b)) = a :=
  calc grp.mul b (grp.inv (grp.mul (grp.inv a) b))
      = grp.mul b (grp.mul (grp.inv b) (grp.inv (grp.inv a))) :=
          congrArg (grp.mul b) (GroupStruct.invMulRev grp (grp.inv a) b)
    _ = grp.mul (grp.mul b (grp.inv b)) (grp.inv (grp.inv a)) :=
          (grp.mulAssoc _ _ _).symm
    _ = grp.mul grp.one (grp.inv (grp.inv a)) :=
          congrArg (fun k => grp.mul k (grp.inv (grp.inv a))) (grp.mulInv b)
    _ = grp.inv (grp.inv a) := grp.oneMul _
    _ = a := (grp.invEqOfMulEqOne (grp.invMul a)).symm

private theorem grpInvMulEqOneIffEq {G : Type u} (grp : GroupStruct G) {a b : G} :
    grp.mul (grp.inv a) b = grp.one ↔ a = b :=
  grp.invMulEqOneIff.trans ⟨Eq.symm, Eq.symm⟩

private theorem grpRelLeftInv {G : Type u} (grp : GroupStruct G) (h a b : G) :
    grp.mul (grp.inv (grp.mul h a)) (grp.mul h b) = grp.mul (grp.inv a) b :=
  calc grp.mul (grp.inv (grp.mul h a)) (grp.mul h b)
      = grp.mul (grp.mul (grp.inv a) (grp.inv h)) (grp.mul h b) :=
          congrArg (fun k => grp.mul k (grp.mul h b)) (GroupStruct.invMulRev grp h a)
    _ = grp.mul (grp.inv a) (grp.mul (grp.inv h) (grp.mul h b)) := grp.mulAssoc _ _ _
    _ = grp.mul (grp.inv a) b :=
          congrArg (grp.mul (grp.inv a)) (GroupStruct.invMulCancelLeft grp h b)

/-! ## §1. Tracks 3b, 4a & 4b: Proof-Term Specializations into `SymmetryComposition` -/

/-! ### Track 3b: `LocalPairing` → `GroupHolonomyNet boolXorGroup` -/

/-- Directed edge carrying a `LocalPairing.pair` witness. -/
structure PairingEdge {H : Type} (pair : H → H → Prop) : Type where
  src : H
  dst : H
  rel : pair src dst

/-- `GroupHolonomyNet boolXorGroup` induced by any pairing graph `(H, pair)`:
every co-occurring pair enforces a `ℤ₂` flip (`true : Bool`). -/
def localPairingNet {H : Type} (pair : H → H → Prop) :
    GroupHolonomyNet Bool H (PairingEdge pair) where
  grp := Dao.Core.Structure.SymmetryComposition.boolXorGroup
  src e := e.src
  dst e := e.dst
  trans _ := true

/-- Pointwise equivalence between `LocalPairing.Splits pair pick` and the global-gauge equations
of `localPairingNet pair`. -/
theorem localPairingSplitsIffGaugeEq {H : Type} (pair : H → H → Prop) (pick : H → Bool) :
    Splits pair pick ↔
      ∀ e : PairingEdge pair,
        pick ((localPairingNet pair).dst e) =
          (localPairingNet pair).grp.mul ((localPairingNet pair).trans e)
            (pick ((localPairingNet pair).src e)) :=
  ⟨fun hS e => (boolXorTrueEqIffNe (pick e.src) (pick e.dst)).mpr (hS e.src e.dst e.rel),
   fun hG a b hRel => (boolXorTrueEqIffNe (pick a) (pick b)).mp (hG ⟨a, b, hRel⟩)⟩

/-- Existential equivalence between `LocalPairing.Splits` and `SymmetryComposition.GlobalGauge`. -/
theorem localPairingExistsSplitsIffGlobalGauge {H : Type} (pair : H → H → Prop) :
    (∃ pick : H → Bool, Splits pair pick) ↔ GlobalGauge (localPairingNet pair) :=
  ⟨fun ⟨pick, hS⟩ => ⟨pick, (localPairingSplitsIffGaugeEq pair pick).mp hS⟩,
   fun ⟨pick, hG⟩ => ⟨pick, (localPairingSplitsIffGaugeEq pair pick).mpr hG⟩⟩

/-- Concatenate two `NetWalk`s in a `GroupHolonomyNet`. -/
private def netWalkAppend {G : Type u} {V : Type v} {E : Type w}
    {net : GroupHolonomyNet G V E} :
    {a b c : V} → NetWalk net a b → NetWalk net b c → NetWalk net a c
  | _, _, _, .nil _, w₂ => w₂
  | _, _, _, .cons e hSrc hDst rest, w₂ => .cons e hSrc hDst (netWalkAppend rest w₂)

private theorem netWalkAppendHolonomy {G : Type u} {V : Type v} {E : Type w}
    {net : GroupHolonomyNet G V E} {a b c : V}
    (w₁ : NetWalk net a b) (w₂ : NetWalk net b c) :
    (netWalkAppend w₁ w₂).holonomy = net.grp.mul w₂.holonomy w₁.holonomy := by
  induction w₁ with
  | nil _ => exact (net.grp.mulOne w₂.holonomy).symm
  | cons e _ _ rest ih =>
    exact (congrArg (fun k => net.grp.mul k (net.trans e)) (ih w₂)).trans
      (net.grp.mulAssoc w₂.holonomy rest.holonomy (net.trans e))

/-- Reverse a `NetWalk` inside `localPairingNet pair` (every edge carries `true`, whose inverse is `true`). -/
private def pairingWalkReverse {H : Type} {pair : H → H → Prop}
    (symm : ∀ a b, pair a b → pair b a) :
    {a b : H} → NetWalk (localPairingNet pair) a b → NetWalk (localPairingNet pair) b a
  | _, _, .nil v => .nil v
  | _, _, .cons e hSrc hDst rest =>
    netWalkAppend (pairingWalkReverse symm rest)
      (.cons ⟨e.dst, e.src, symm e.src e.dst e.rel⟩ hDst hSrc (.nil _))

private theorem pairingWalkReverseHolonomy {H : Type} {pair : H → H → Prop}
    (symm : ∀ a b, pair a b → pair b a) {a b : H}
    (w : NetWalk (localPairingNet pair) a b) :
    (pairingWalkReverse symm w).holonomy = w.holonomy := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ rest ih =>
    exact (netWalkAppendHolonomy _ _).trans
      ((congrArg (fun k => boolXor true k) ih).trans (boolXorComm true rest.holonomy))

/-- Lift a `LocalPairing.Walk` (in `Prop`) to an existential `NetWalk` in `localPairingNet pair`
preserving parity (`Prop → Prop`, strictly zero-axiom, no `Classical.choice`). -/
private theorem liftLocalWalkToNetWalk {H : Type} {pair : H → H → Prop}
    (symm : ∀ a b, pair a b → pair b a) {a b : H} {p : Bool}
    (w : Walk pair a b p) :
    ∃ nw : NetWalk (localPairingNet pair) a b, nw.holonomy = p := by
  induction w with
  | nil x =>
    exact ⟨.nil x, rfl⟩
  | edge e =>
    exact ⟨.cons ⟨_, _, e⟩ rfl rfl (.nil _), rfl⟩
  | reverse _ ih =>
    obtain ⟨nw, hnw⟩ := ih
    exact ⟨pairingWalkReverse symm nw, (pairingWalkReverseHolonomy symm nw).trans hnw⟩
  | join _ _ ih₁ ih₂ =>
    obtain ⟨nw₁, h₁⟩ := ih₁
    obtain ⟨nw₂, h₂⟩ := ih₂
    refine ⟨netWalkAppend nw₁ nw₂, ?_⟩
    exact (netWalkAppendHolonomy nw₁ nw₂).trans
      ((congrArg (fun k => boolXor k nw₁.holonomy) h₂).trans
        ((congrArg (boolXor _) h₁).trans ((boolXorComm _ _).trans (boolXorEqXor _ _))))

/-- **Track 3b (`localPairingInstantiatesHolonomyNet`):**
For ANY symmetric pairing graph `(H, pair)` admitting an odd closed walk `Walk pair a a true`:
1. `LocalPairing.Splits pair pick` coincides with the global-gauge equations of `localPairingNet pair`;
2. `¬ GlobalGauge (localPairingNet pair)` follows DIRECTLY by invoking
   `SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`;
3. Consequently `¬ ∃ pick, LocalPairing.Splits pair pick`. -/
theorem localPairingInstantiatesHolonomyNet {H : Type} {pair : H → H → Prop}
    (symm : ∀ a b, pair a b → pair b a) {a : H} (odd : Walk pair a a true) :
    (∀ pick : H → Bool, Splits pair pick ↔
      ∀ e : PairingEdge pair,
        pick ((localPairingNet pair).dst e) =
          (localPairingNet pair).grp.mul ((localPairingNet pair).trans e)
            (pick ((localPairingNet pair).src e))) ∧
    ((∃ pick : H → Bool, Splits pair pick) ↔ GlobalGauge (localPairingNet pair)) ∧
    ¬ GlobalGauge (localPairingNet pair) ∧
    ¬ ∃ pick : H → Bool, Splits pair pick :=
  have hNoGauge : ¬ GlobalGauge (localPairingNet pair) :=
    Exists.elim (liftLocalWalkToNetWalk symm odd) fun loop hHol =>
      nontrivialGroupHolonomyRefutesGlobalGauge (localPairingNet pair) loop
        (fun hEq => trueNeFalse (hHol.symm.trans hEq))
  ⟨localPairingSplitsIffGaugeEq pair,
   localPairingExistsSplitsIffGlobalGauge pair,
   hNoGauge,
   fun hEx => hNoGauge ((localPairingExistsSplitsIffGlobalGauge pair).mp hEx)⟩

/-- **Track 3b Concrete Triangle Corollary** (matching `LocalPairing.triangle`):
the 3-vertex complete graph `fun a b : Fin 3 => a ≠ b` has an odd closed walk of length 3, so
`localPairingInstantiatesHolonomyNet` refutes every common local split via
`SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`. -/
theorem localPairingTriangleViaHolonomy :
    ¬ GlobalGauge (localPairingNet (fun a b : Fin 3 => a ≠ b)) ∧
    ¬ ∃ pick : Fin 3 → Bool, Splits (fun a b : Fin 3 => a ≠ b) pick :=
  let v0 : Fin 3 := ⟨0, Nat.succ_pos _⟩
  let v1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  let v2 : Fin 3 := ⟨2, Nat.lt_succ_self _⟩
  have h01 : v0 ≠ v1 := fun e => Nat.noConfusion (congrArg Fin.val e)
  have h12 : v1 ≠ v2 := fun e => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val e))
  have h20 : v2 ≠ v0 := fun e => Nat.noConfusion (congrArg Fin.val e)
  have hRes := localPairingInstantiatesHolonomyNet
    (pair := fun a b : Fin 3 => a ≠ b) (fun _ _ h e => h e.symm)
    ((Walk.edge h01).join ((Walk.edge h12).join (Walk.edge h20)))
  ⟨hRes.2.2.1, hRes.2.2.2⟩

/-! ### Track 4a: `PhaseAlignmentWalls` → `SymmetryComposition.pairLocalBlindToRelativeSymmetry` -/

/-- `ℤ₂` conjugation action on `PhaseVal = Quad (Signed CanonicalStock)`. -/
def phaseConjSys : CarrierGroupSys Bool PhaseVal where
  grp := Dao.Core.Structure.SymmetryComposition.boolXorGroup
  act b z := match b with
    | false => z
    | true  => conj csRing z
  actOne _ := rfl
  actMul g h z :=
    match g, h with
    | false, false => rfl
    | false, true  => rfl
    | true,  false => rfl
    | true,  true  => (conjInvol csRing z).symm

/-- The local real-invariant observable `realInvObs csRing` is strictly invariant under `phaseConjSys`. -/
theorem phaseConjLocalObsInv : LocalObsInv phaseConjSys (realInvObs csRing) := fun b z =>
  match b with
  | false => rfl
  | true  =>
    congrArg (fun k => (z.re, csRing.add (csRing.mul z.re z.re) k))
      (crNegMulNeg csRing z.im z.im)

private theorem phaseFourNeZero : fourS ≠ csRing.zero :=
  have hTwoPos : Dao.Core.Number.ComplexAlgebra.signedLt
      Dao.Core.Number.StockInitiality.canonicalStockInitial csRing.zero twoS :=
    ordAddPos csOrd (ordZeroLtOne csOrd) (ordZeroLtOne csOrd)
  have hFourPos : Dao.Core.Number.ComplexAlgebra.signedLt
      Dao.Core.Number.StockInitiality.canonicalStockInitial csRing.zero fourS :=
    ordAddPos csOrd hTwoPos hTwoPos
  fun h0 => csOrd.ltIrrefl csRing.zero
    (Eq.subst (motive := Dao.Core.Number.ComplexAlgebra.signedLt
      Dao.Core.Number.StockInitiality.canonicalStockInitial csRing.zero) h0 hFourPos)

/-- **Track 4a (`phaseWallsInstantiatesMotherLaw`):**
1. `realInvObs csRing` is `LocalObsInv` under `phaseConjSys`;
2. `pairAntiAligned = (+i, -i)` is the asynchronous `(false, true)` flip of `pairAligned = (+i, +i)`;
3. `SymmetryComposition.pairLocalBlindToRelativeSymmetry` and `pairAgreeRefutesClosedCert`
   directly prove product-local blindness and refute every local-only closed certificate for
   `jointSumNormSq p ≠ 0` (matching `PhaseAlignmentWalls.localRealMonitorBlindToRelativeChirality`). -/
theorem phaseWallsInstantiatesMotherLaw (cert : PhasePair → Prop)
    (hClosed : Closed (fun p q => localRealObs p = localRealObs q) cert) :
    LocalObsInv phaseConjSys (realInvObs csRing) ∧
    pairAntiAligned = pairAct phaseConjSys (false, true) pairAligned ∧
    localRealObs pairAligned = localRealObs pairAntiAligned ∧
    ¬ ((∀ p, jointSumNormSq p ≠ csRing.zero → cert p) ∧
       (∀ p, cert p → jointSumNormSq p ≠ csRing.zero)) :=
  have hMother := pairLocalBlindToRelativeSymmetry phaseConjSys (realInvObs csRing)
    phaseConjLocalObsInv (false, false) (false, true) pairAligned
  have hRefute := pairAgreeRefutesClosedCert phaseConjSys (realInvObs csRing)
    phaseConjLocalObsInv (false, false) (false, true) pairAligned
    (fun p => jointSumNormSq p ≠ csRing.zero)
    (fun h => phaseFourNeZero (jointSumNormSqAligned.symm.trans h))
    (fun hAlive => hAlive jointSumNormSqAntiAligned)
    cert hClosed
  ⟨phaseConjLocalObsInv, rfl, hMother, hRefute.2.2⟩

/-! ### Track 4b: `MultiAgentCoSelection` (`Q13`) → Diagonal `Δ(ℤ₂)` Action -/

/-- `ℤ₂` symbol-swap action on `CodeSymbol`. -/
def codeSymbolSwapSys : CarrierGroupSys Bool CodeSymbol where
  grp := Dao.Core.Structure.SymmetryComposition.boolXorGroup
  act b c := match b with
    | false => c
    | true  => c.swap
  actOne _ := rfl
  actMul g h c :=
    match g, h, c with
    | false, false, _      => rfl
    | false, true,  _      => rfl
    | true,  false, _      => rfl
    | true,  true,  .form0 => rfl
    | true,  true,  .form1 => rfl

/-- Diagonal `Δ(ℤ₂)` action on `CodePair`. -/
def codePairDiagAct (b : Bool) (s : CodePair) : CodePair :=
  ⟨codeSymbolSwapSys.act b s.leftSym, codeSymbolSwapSys.act b s.rightSym⟩

/-- **Track 4b (`coSelectionInstantiatesMotherLaw`):**
1. `MultiAgentCoSelection.swapSymbols` is literally the diagonal `Δ(ℤ₂)` action `codePairDiagAct true`;
2. `MultiAgentCoSelection.SymbolSym rule` is equivalent to full diagonal `Δ(ℤ₂)` equivariance;
3. Every rule with `AgentSym` and diagonal `Δ(ℤ₂)` equivariance traps `symmetricDisagreeInit`
   in `ViabilityKernel ... CodeDisagree` forever (direct link to
   `MultiAgentCoSelection.symmetricRuleNeverBreaksDisagreement`). -/
theorem coSelectionInstantiatesMotherLaw (rule : CodePair → CodePair) :
    (∀ s : CodePair, swapSymbols s = codePairDiagAct true s) ∧
    (SymbolSym rule ↔ ∀ b : Bool, ∀ s : CodePair,
      rule (codePairDiagAct b s) = codePairDiagAct b (rule s)) ∧
    (AgentSym rule →
      (∀ b : Bool, ∀ s : CodePair, rule (codePairDiagAct b s) = codePairDiagAct b (rule s)) →
      ViabilityKernel (adoptProcess rule) CodeDisagree symmetricDisagreeInit ∧
      (∀ t, Reach (adoptProcess rule) symmetricDisagreeInit t → ¬ CodeConsensus t) ∧
      (∀ r : Run (adoptProcess rule), r.state 0 = symmetricDisagreeInit →
        ∀ n, CodeDisagree (r.state n))) :=
  have hIff : SymbolSym rule ↔ ∀ b : Bool, ∀ s : CodePair,
      rule (codePairDiagAct b s) = codePairDiagAct b (rule s) :=
    ⟨fun hSym b s => match b with | false => rfl | true => hSym s,
     fun hDiag s => hDiag true s⟩
  ⟨fun _ => rfl,
   hIff,
   fun hAg hDiag => symmetricRuleNeverBreaksDisagreement rule hAg (hIff.mpr hDiag)⟩

/-! ## §2. Principle 1: `GuardedScalar` holds once the observation contains the offset -/

/-- Left-translation `CarrierGroupSys` of a group `grp` acting on itself. -/
def groupOrientSys {G : Type u} (grp : GroupStruct G) : CarrierGroupSys G G where
  grp := grp
  act g x := grp.mul g x
  actOne x := grp.oneMul x
  actMul g h x := grp.mulAssoc g h x

/-- Joint relative-offset interface `p₁⁻¹ * p₂` on `G × G`. -/
def relInterface {G : Type u} (grp : GroupStruct G) (p : G × G) : G :=
  grp.mul (grp.inv p.1) p.2

theorem relInterfaceDiagInv {G : Type u} (grp : GroupStruct G) (h : G) (p : G × G) :
    relInterface grp (grp.mul h p.1, grp.mul h p.2) = relInterface grp p :=
  grpRelLeftInv grp h p.1 p.2

theorem relInterfaceEqOneIff {G : Type u} (grp : GroupStruct G) (p : G × G) :
    relInterface grp p = grp.one ↔ p.1 = p.2 :=
  grpInvMulEqOneIffEq grp

theorem relInterfaceDiagOne {G : Type u} (grp : GroupStruct G) (h : G) :
    relInterface grp (h, h) = grp.one :=
  grp.invMul h

/-- Actions for a 2-agent `G`-orientation coordination system: hold or cancel the relative offset. -/
inductive RelAct : Type where
  | hold
  | alignSecond

/-- Relative-offset update: `.hold` leaves `p` fixed; `.alignSecond` applies `p.2 * (relInterface p)⁻¹`,
which is strictly `Δ(G)`-equivariant and drives `relInterface` to `grp.one`. -/
def groupRelStep {G : Type u} (grp : GroupStruct G) (p : G × G) : RelAct → G × G
  | .hold        => p
  | .alignSecond => (p.1, grp.mul p.2 (grp.inv (relInterface grp p)))

theorem relInterfaceAlignSecond {G : Type u} (grp : GroupStruct G) (p : G × G) :
    relInterface grp (groupRelStep grp p .alignSecond) = grp.one :=
  (congrArg (fun k => grp.mul (grp.inv p.1) k) (grpMulInvSelf grp p.1 p.2)).trans (grp.invMul p.1)

/-- Viability preorder induced by `relInterface`: preserves `x = grp.one`. -/
def groupViabLe {G : Type u} (grp : GroupStruct G) (x y : G) : Prop :=
  x = grp.one → y = grp.one

/-- Local-only 2-agent `G`-orientation `ScalarSystem` (`obs` sees only trivial `G`-invariant `((), ())`). -/
def localOnlyGroupSys {G : Type u} (grp : GroupStruct G) :
    ScalarSystem (G × G) RelAct Unit (Unit × Unit) G where
  step := groupRelStep grp
  obs _ := ((), ())
  allows _ _ := True
  domain _ := True
  score := relInterface grp
  leV := groupViabLe grp
  live _ p := relInterface grp p = grp.one
  init := (grp.one, grp.one)
  ref := (grp.one, grp.one)

/-- Relative-interface 2-agent `G`-orientation `ScalarSystem` augmenting local observation with
the single joint readout `relInterface grp p = p₁⁻¹ * p₂`. -/
def twoAgentGroupRelSys {G : Type u} (grp : GroupStruct G) :
    ScalarSystem (G × G) RelAct Unit ((Unit × Unit) × G) G where
  step := groupRelStep grp
  obs p := (((), ()), relInterface grp p)
  allows _ _ := True
  domain _ := True
  score := relInterface grp
  leV := groupViabLe grp
  live _ p := relInterface grp p = grp.one
  init := (grp.one, grp.one)
  ref := (grp.one, grp.one)

/-- **Principle 1 (`relativeOffsetRestoresGuardedScalar`):**
For ANY group `grp : GroupStruct G` (`[DecidableEq G]`) and ANY nontrivial `g₀ ≠ grp.one`:
1. `relInterface` is strictly invariant under diagonal `Δ(G)` left-shifts
   (`∀ h p, relInterface (h*p.1, h*p.2) = relInterface p`), so it never exposes or forces global
   orientation (`Boundaries.ParamIndep.notEntails` on `(1, 1)` vs `(g₀, g₀)`);
2. The local-only observation, defined as the constant `((), ())`, fails `GSReadable` and refutes
   every closed safety certificate between `(1, 1)` and `(1, g₀)` via
   `Observation.agreeRefutesClosedCert`;
3. Being live is defined as offset `grp.one`. When the observation contains that offset
   (`twoAgentGroupRelSys grp`), all four `GuardedScalar` guards hold (`GSDomain`, `GSReadable`,
   `GSOrderSound`, `GSExecutable`). The offset is supplied to the reader, not found by it. -/
theorem relativeOffsetRestoresGuardedScalar {G : Type u} (grp : GroupStruct G)
    [DecidableEq G] (g₀ : G) (hNe : g₀ ≠ grp.one) :
    (∀ (h : G) (p : G × G), relInterface grp (grp.mul h p.1, grp.mul h p.2) = relInterface grp p) ∧
    (let law : Unit → G → Prop := fun _ h =>
       relInterface grp (grp.mul h grp.one, grp.mul h grp.one) = grp.one
     ParamIndep law ∧
     law () grp.one ∧
     law () g₀ ∧
     ¬ (∀ d h, law d h → h = grp.one) ∧
     ¬ (∀ d h, law d h → h = g₀)) ∧
    ¬ GSReadable (localOnlyGroupSys grp) ∧
    (∀ cert : (G × G) → Prop,
      Closed (fun p q => (localOnlyGroupSys grp).obs p = (localOnlyGroupSys grp).obs q) cert →
      ¬ ((∀ p, relInterface grp p = grp.one → cert p) ∧
         (∀ p, cert p → relInterface grp p = grp.one))) ∧
    GuardedScalar (twoAgentGroupRelSys grp) :=
  let law : Unit → G → Prop := fun _ h =>
    relInterface grp (grp.mul h grp.one, grp.mul h grp.one) = grp.one
  have hLawAll : ∀ h : G, law () h := fun h =>
    (relInterfaceDiagInv grp h (grp.one, grp.one)).trans (relInterfaceDiagOne grp grp.one)
  have hLawInd : ParamIndep law := fun _ _ _ _ => hLawAll _
  have hNoOne : ¬ (∀ d h, law d h → h = grp.one) :=
    fun hEnt => hLawInd.notEntails hEnt (d := ()) (v := grp.one) (v₀ := g₀) hNe (hLawAll grp.one)
  have hNoG0 : ¬ (∀ d h, law d h → h = g₀) :=
    fun hEnt => hLawInd.notEntails hEnt (d := ()) (v := g₀) (v₀ := grp.one)
      (fun h => hNe h.symm) (hLawAll g₀)
  have hRel11 : relInterface grp (grp.one, grp.one) = grp.one := relInterfaceDiagOne grp grp.one
  have hRel1g0 : relInterface grp (grp.one, g₀) = g₀ :=
    (congrArg (fun k => grp.mul k g₀) grp.invOne).trans (grp.oneMul g₀)
  have hBad1g0 : relInterface grp (grp.one, g₀) ≠ grp.one :=
    fun h => hNe (hRel1g0.symm.trans h)
  have hLocalNotRead : ¬ GSReadable (localOnlyGroupSys grp) := fun hRead =>
    have hSafe11 : SafeStep (localOnlyGroupSys grp) (grp.one, grp.one) .hold :=
      ⟨trivial, trivial, fun _ => hRel11⟩
    have hSafe1g0 : SafeStep (localOnlyGroupSys grp) (grp.one, g₀) .hold :=
      ((hRead (grp.one, grp.one) (grp.one, g₀) rfl).2 .hold).mp hSafe11
    hBad1g0 (hSafe1g0.2.2 hRel11)
  have hLocalRefute : ∀ cert : (G × G) → Prop,
      Closed (fun p q => (localOnlyGroupSys grp).obs p = (localOnlyGroupSys grp).obs q) cert →
      ¬ ((∀ p, relInterface grp p = grp.one → cert p) ∧
         (∀ p, cert p → relInterface grp p = grp.one)) := fun cert hClosed =>
    (agreeRefutesClosedCert
      (Agree := fun p q => (localOnlyGroupSys grp).obs p = (localOnlyGroupSys grp).obs q)
      (PropU := fun p => relInterface grp p = grp.one)
      (u₁ := (grp.one, grp.one)) (u₂ := (grp.one, g₀))
      rfl hRel11 hBad1g0 cert hClosed).2.2
  have hDom : GSDomain (twoAgentGroupRelSys grp) :=
    ⟨trivial, fun _ => hRel11, trivial, fun _ => hRel11⟩
  have hRead : GSReadable (twoAgentGroupRelSys grp) := fun s t hObs =>
    have hRelEq : relInterface grp s = relInterface grp t := congrArg Prod.snd hObs
    ⟨Iff.rfl, fun a =>
      match a with
      | .hold =>
        ⟨fun ⟨hA, hD, hL⟩ =>
          ⟨hA, hD, fun hr => hRelEq.symm.trans (hL hr)⟩,
         fun ⟨hA, hD, hL⟩ =>
          ⟨hA, hD, fun hr => hRelEq.trans (hL hr)⟩⟩
      | .alignSecond =>
        ⟨fun ⟨hA, hD, _⟩ => ⟨hA, hD, fun _ => relInterfaceAlignSecond grp t⟩,
         fun ⟨hA, hD, _⟩ => ⟨hA, hD, fun _ => relInterfaceAlignSecond grp s⟩⟩⟩
  have hOrd : GSOrderSound (twoAgentGroupRelSys grp) := fun _ _ _ _ hLe _ hx => hLe hx
  have hExec : GSExecutable (twoAgentGroupRelSys grp) := fun s _ =>
    ⟨.alignSecond, trivial, trivial, fun _ => relInterfaceAlignSecond grp s⟩
  ⟨relInterfaceDiagInv grp,
   ⟨hLawInd, hLawAll grp.one, hLawAll g₀, hNoOne, hNoG0⟩,
   hLocalNotRead,
   hLocalRefute,
   ⟨hDom, hRead, hOrd, hExec⟩⟩

/-! ## §3. Principle 2: Loop-Holonomy Audit Strictly Stronger Than Pairwise-Compatibility Audit -/

/-- Three vertices of the minimal 3-agent compatibility triangle. -/
inductive TriVertex : Type where
  | v0
  | v1
  | v2

/-- Three directed edges around the 3-agent triangle. -/
inductive TriEdge : Type where
  | e01
  | e12
  | e20

/-- Three-agent `ℤ₂` compatibility network with edge transitions `(t01, t12, t20)`. -/
structure TriAgentNet : Type where
  t01 : Bool
  t12 : Bool
  t20 : Bool

/-- View a `TriAgentNet` as a `GroupHolonomyNet boolXorGroup`. -/
def TriAgentNet.toHolonomyNet (n : TriAgentNet) :
    GroupHolonomyNet Bool TriVertex TriEdge where
  grp := Dao.Core.Structure.SymmetryComposition.boolXorGroup
  src e := match e with
    | .e01 => .v0
    | .e12 => .v1
    | .e20 => .v2
  dst e := match e with
    | .e01 => .v1
    | .e12 => .v2
    | .e20 => .v0
  trans e := match e with
    | .e01 => n.t01
    | .e12 => n.t12
    | .e20 => n.t20

/-- The canonical 3-cycle closed `NetWalk` `v0 → v1 → v2 → v0` on `n.toHolonomyNet`. -/
def TriAgentNet.loop0 (n : TriAgentNet) : NetWalk n.toHolonomyNet TriVertex.v0 TriVertex.v0 :=
  .cons .e01 rfl rfl (.cons .e12 rfl rfl (.cons .e20 rfl rfl (.nil TriVertex.v0)))

theorem TriAgentNet.loop0Holonomy (n : TriAgentNet) :
    n.loop0.holonomy = (n.t01 ^^ n.t12 ^^ n.t20) :=
  match n with
  | ⟨false, false, false⟩ => rfl
  | ⟨false, false, true⟩  => rfl
  | ⟨false, true,  false⟩ => rfl
  | ⟨false, true,  true⟩  => rfl
  | ⟨true,  false, false⟩ => rfl
  | ⟨true,  false, true⟩  => rfl
  | ⟨true,  true,  false⟩ => rfl
  | ⟨true,  true,  true⟩  => rfl

/-- Pairwise-compatibility audit: every edge admits a pair of local orientations satisfying
that edge's transition (mirroring `HorizonAtlas.PairwiseOverlapConsistent`). -/
def PairwiseCompatAudit (n : TriAgentNet) : Prop :=
  ∀ e : TriEdge, ∃ a b : Bool, b = boolXor (n.toHolonomyNet.trans e) a

/-- Loop-holonomy audit: the product (`xor`) around the 3-cycle is trivial (`false`). -/
def LoopHolonomyAudit (n : TriAgentNet) : Prop :=
  (n.t01 ^^ n.t12 ^^ n.t20) = false

/-- Möbius-twisted 3-agent network `(false, false, true)` (matching `HorizonAtlas.mobiusAtlas`). -/
def mobiusTriNet : TriAgentNet := ⟨false, false, true⟩

/-- All-opposite 3-agent network `(true, true, true)` (every pair must differ). -/
def allOppositeTriNet : TriAgentNet := ⟨true, true, true⟩

/-- **Principle 2 (`loopHolonomyAuditStrictlyStrongerThanPairwiseAudit`):**
1. `GlobalGauge n.toHolonomyNet ↔ LoopHolonomyAudit n` for every `n : TriAgentNet`;
2. EVERY `TriAgentNet` passes `PairwiseCompatAudit` (including Möbius and all-opposite);
3. Both `mobiusTriNet = (false, false, true)` and `allOppositeTriNet = (true, true, true)` pass
   `PairwiseCompatAudit`, FAIL `GlobalGauge` (proved by invoking
   `SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`), and are caught by
   `¬ LoopHolonomyAudit` (with `mobiusAtlas` linked via
   `HorizonAtlas.mobiusPairwiseOverlapConsistent`). -/
theorem loopHolonomyAuditStrictlyStrongerThanPairwiseAudit :
    (∀ n : TriAgentNet, GlobalGauge n.toHolonomyNet ↔ LoopHolonomyAudit n) ∧
    (∀ n : TriAgentNet, PairwiseCompatAudit n) ∧
    (PairwiseCompatAudit mobiusTriNet ∧
     PairwiseOverlapConsistent mobiusAtlas ∧
     ¬ GlobalGauge mobiusTriNet.toHolonomyNet ∧
     ¬ LoopHolonomyAudit mobiusTriNet) ∧
    (PairwiseCompatAudit allOppositeTriNet ∧
     ¬ GlobalGauge allOppositeTriNet.toHolonomyNet ∧
     ¬ LoopHolonomyAudit allOppositeTriNet) :=
  have hIff : ∀ n : TriAgentNet, GlobalGauge n.toHolonomyNet ↔ LoopHolonomyAudit n := fun n =>
    match n with
    | ⟨false, false, false⟩ =>
      ⟨fun _ => rfl, fun _ => ⟨fun _ => false, fun e => match e with | .e01 => rfl | .e12 => rfl | .e20 => rfl⟩⟩
    | ⟨false, false, true⟩ =>
      ⟨fun hG => False.elim (nontrivialGroupHolonomyRefutesGlobalGauge
          (TriAgentNet.toHolonomyNet ⟨false, false, true⟩)
          (TriAgentNet.loop0 ⟨false, false, true⟩) trueNeFalse hG),
       fun hL => Bool.noConfusion hL⟩
    | ⟨false, true, false⟩ =>
      ⟨fun hG => False.elim (nontrivialGroupHolonomyRefutesGlobalGauge
          (TriAgentNet.toHolonomyNet ⟨false, true, false⟩)
          (TriAgentNet.loop0 ⟨false, true, false⟩) trueNeFalse hG),
       fun hL => Bool.noConfusion hL⟩
    | ⟨false, true, true⟩ =>
      ⟨fun _ => rfl, fun _ =>
        ⟨fun v => match v with | .v0 => false | .v1 => false | .v2 => true,
         fun e => match e with | .e01 => rfl | .e12 => rfl | .e20 => rfl⟩⟩
    | ⟨true, false, false⟩ =>
      ⟨fun hG => False.elim (nontrivialGroupHolonomyRefutesGlobalGauge
          (TriAgentNet.toHolonomyNet ⟨true, false, false⟩)
          (TriAgentNet.loop0 ⟨true, false, false⟩) trueNeFalse hG),
       fun hL => Bool.noConfusion hL⟩
    | ⟨true, false, true⟩ =>
      ⟨fun _ => rfl, fun _ =>
        ⟨fun v => match v with | .v0 => false | .v1 => true | .v2 => true,
         fun e => match e with | .e01 => rfl | .e12 => rfl | .e20 => rfl⟩⟩
    | ⟨true, true, false⟩ =>
      ⟨fun _ => rfl, fun _ =>
        ⟨fun v => match v with | .v0 => false | .v1 => true | .v2 => false,
         fun e => match e with | .e01 => rfl | .e12 => rfl | .e20 => rfl⟩⟩
    | ⟨true, true, true⟩ =>
      ⟨fun hG => False.elim (nontrivialGroupHolonomyRefutesGlobalGauge
          (TriAgentNet.toHolonomyNet ⟨true, true, true⟩)
          (TriAgentNet.loop0 ⟨true, true, true⟩) trueNeFalse hG),
       fun hL => Bool.noConfusion hL⟩
  have hPairAll : ∀ n : TriAgentNet, PairwiseCompatAudit n := fun n e =>
    ⟨false, n.toHolonomyNet.trans e,
      (Dao.Core.Structure.SymmetryComposition.boolXorGroup.mulOne (n.toHolonomyNet.trans e)).symm⟩
  have hMobiusNoGauge : ¬ GlobalGauge mobiusTriNet.toHolonomyNet :=
    nontrivialGroupHolonomyRefutesGlobalGauge mobiusTriNet.toHolonomyNet mobiusTriNet.loop0
      trueNeFalse
  have hAllOppNoGauge : ¬ GlobalGauge allOppositeTriNet.toHolonomyNet :=
    nontrivialGroupHolonomyRefutesGlobalGauge allOppositeTriNet.toHolonomyNet allOppositeTriNet.loop0
      trueNeFalse
  ⟨hIff,
   hPairAll,
   ⟨hPairAll mobiusTriNet,
    mobiusPairwiseOverlapConsistent,
    hMobiusNoGauge,
    fun h => trueNeFalse h⟩,
   ⟨hPairAll allOppositeTriNet,
    hAllOppNoGauge,
    fun h => trueNeFalse h⟩⟩

/-! ## §4. Principle 3: Initial-Speaker Tie-Break Breaks the `G`-Symmetry Deadlock -/

/-- Swap the two agents in a `G × G` orientation pair. -/
def groupSwapAgents {G : Type u} (p : G × G) : G × G :=
  (p.2, p.1)

/-- Diagonal left-gauge action `Δ(G)` on `G × G`. -/
def groupLeftGauge {G : Type u} (grp : GroupStruct G) (h : G) (p : G × G) : G × G :=
  (grp.mul h p.1, grp.mul h p.2)

/-- Agent-swap equivariance for a deterministic rule on `G × G`. -/
def GroupAgentSym {G : Type u} (rule : G × G → G × G) : Prop :=
  ∀ p : G × G, rule (groupSwapAgents p) = groupSwapAgents (rule p)

/-- Diagonal left-gauge equivariance for a deterministic rule on `G × G`. -/
def GroupLeftGaugeSym {G : Type u} (grp : GroupStruct G) (rule : G × G → G × G) : Prop :=
  ∀ (h : G) (p : G × G), rule (groupLeftGauge grp h p) = groupLeftGauge grp h (rule p)

/-- Deterministic adoption process on `G × G`. -/
def groupAdoptProcess {G : Type u} (rule : G × G → G × G) : Process (G × G) Unit where
  step p _ q := q = rule p

/-- Anti-gauge invariant: `groupSwapAgents (groupLeftGauge grp g₀ p) = p`. -/
private def groupAntiGaugeInv {G : Type u} (grp : GroupStruct G) (g₀ : G) (p : G × G) : Prop :=
  groupSwapAgents (groupLeftGauge grp g₀ p) = p

private theorem groupAntiGaugeImpliesNe {G : Type u} (grp : GroupStruct G) {g₀ : G}
    (hNe : g₀ ≠ grp.one) {p : G × G} (h : groupAntiGaugeInv grp g₀ p) : p.1 ≠ p.2 :=
  fun hEq =>
    have hLeft : grp.mul g₀ p.2 = p.1 := congrArg Prod.fst h
    have hMul : grp.mul g₀ p.2 = grp.mul grp.one p.2 :=
      hLeft.trans (hEq.trans (grp.oneMul p.2).symm)
    hNe (GroupStruct.mulRightCancel grp hMul)

/-- **Principle 3a (`groupDoublySymmetricRuleTrapsMismatch`, general `G` `Q13`):**
For ANY group `grp : GroupStruct G` with an involutive nontrivial element `g₀ ≠ grp.one`
(`grp.mul g₀ g₀ = grp.one`), every deterministic rule satisfying
`GroupAgentSym rule ∧ GroupLeftGaugeSym grp rule` traps `(grp.one, g₀)` inside
`ViabilityKernel (groupAdoptProcess rule) (fun p => p.1 ≠ p.2)` forever.
This is `Dao.Core.Communication.SharedSigns.fixedStays` for one relation: `q` is `p` moved by `g₀` with
both agents swapped. The start is related to itself and the rule respects the relation, so every later
pair is still related to itself. It needs a rule with one outcome; leaving open who hears first can end
the split (`SharedSigns.eitherOrderSettles`). -/
theorem groupDoublySymmetricRuleTrapsMismatch {G : Type u} (grp : GroupStruct G)
    (g₀ : G) (hNe : g₀ ≠ grp.one) (hInvol : grp.mul g₀ g₀ = grp.one)
    (rule : G × G → G × G) (hAgent : GroupAgentSym rule) (hGauge : GroupLeftGaugeSym grp rule) :
    ViabilityKernel (groupAdoptProcess rule) (fun p => p.1 ≠ p.2) (grp.one, g₀) ∧
    (∀ t, Reach (groupAdoptProcess rule) (grp.one, g₀) t → t.1 ≠ t.2) ∧
    (∀ r : Run (groupAdoptProcess rule), r.state 0 = (grp.one, g₀) →
      ∀ n, (r.state n).1 ≠ (r.state n).2) :=
  have hRespects : ∀ p q, groupSwapAgents (groupLeftGauge grp g₀ p) = q →
      groupSwapAgents (groupLeftGauge grp g₀ (rule p)) = rule q := by
    rintro p _ rfl
    exact (congrArg groupSwapAgents (hGauge g₀ p).symm).trans (hAgent (groupLeftGauge grp g₀ p)).symm
  have hInit : groupAntiGaugeInv grp g₀ (grp.one, g₀) :=
    (congrArg (fun k => (k, grp.mul g₀ grp.one)) hInvol).trans
      (congrArg (Prod.mk grp.one) (grp.mulOne g₀))
  have hViabAnti : ViabilityKernel (groupAdoptProcess rule) (groupAntiGaugeInv grp g₀) (grp.one, g₀) :=
    fun _ hr => Dao.Core.Communication.SharedSigns.fixedStays
      (R := fun p q => groupSwapAgents (groupLeftGauge grp g₀ p) = q) hRespects hInit hr
  have hViabNe : ViabilityKernel (groupAdoptProcess rule) (fun p => p.1 ≠ p.2) (grp.one, g₀) :=
    ViabilityKernel.mono (fun _ h => groupAntiGaugeImpliesNe grp hNe h) hViabAnti
  ⟨hViabNe,
   fun t hr => hViabNe t hr,
   fun r hStart n =>
     hViabNe (r.state n) (hStart ▸ (Nat.zero_add n ▸ r.reach 0 n))⟩

/-- Two-agent `G`-orientation state augmented with a rotating speaking turn (`speaker`). -/
structure GroupTurnState (G : Type u) : Type u where
  pair    : G × G
  speaker : CodeAgent

/-- Initial-speaker-decides adoption step on `GroupTurnState G`: step 1 copies `s₀.speaker`'s
orientation to the other agent (locking `pair` permanently); later turns only toggle `speaker`. -/
def groupRotatingAdoptFn {G : Type u} (s : GroupTurnState G) : GroupTurnState G :=
  match s.speaker with
  | .left  => ⟨(s.pair.1, s.pair.1), .right⟩
  | .right => ⟨(s.pair.2, s.pair.2), .left⟩

/-- Process induced by `groupRotatingAdoptFn`. -/
def groupRotatingAdoptProcess (G : Type u) : Process (GroupTurnState G) Unit where
  step s _ t := t = groupRotatingAdoptFn s

/-- Strict `speaker` alternation (every agent holds the turn within every 2 steps); does not
assert causal influence on `pair` after step 1 locks in the initial speaker's orientation. -/
def GroupSpeakerAlternates {G : Type u} (r : Run (groupRotatingAdoptProcess G)) : Prop :=
  (∀ n, (r.state (n + 1)).speaker ≠ (r.state n).speaker) ∧
  (∀ n (ag : CodeAgent), (r.state n).speaker = ag ∨ (r.state (n + 1)).speaker = ag)

theorem groupRotatingLeftGaugeSym {G : Type u} (grp : GroupStruct G) (h : G)
    (s : GroupTurnState G) :
    groupRotatingAdoptFn ⟨groupLeftGauge grp h s.pair, s.speaker⟩ =
      ⟨groupLeftGauge grp h (groupRotatingAdoptFn s).pair, (groupRotatingAdoptFn s).speaker⟩ :=
  match s with
  | ⟨_, .left⟩  => rfl
  | ⟨_, .right⟩ => rfl

private theorem groupRotatingConsensusPreserved {G : Type u} (grp : GroupStruct G) :
    Invariant (groupRotatingAdoptProcess G)
      (fun s => s.pair.1 = s.pair.2 ∧ relInterface grp s.pair = grp.one) :=
  fun s _ _t hStep _ =>
    Eq.subst (motive := fun x : GroupTurnState G => x.pair.1 = x.pair.2 ∧ relInterface grp x.pair = grp.one)
      hStep.symm <|
      match s with
      | ⟨(a, _), .left⟩  => ⟨rfl, relInterfaceDiagOne grp a⟩
      | ⟨(_, b), .right⟩ => ⟨rfl, relInterfaceDiagOne grp b⟩

/-- **Principle 3b (`firstSpeakerBreaksGroupDeadlock` — initial-speaker tie-break):**
For ANY group `grp : GroupStruct G` and nontrivial `g₀ ≠ grp.one`:
1. `groupRotatingAdoptFn` preserves full diagonal `GroupLeftGaugeSym` at every step;
2. `relInterface grp (h, h) = grp.one` is `ParamIndep` in `h`, so consensus never entails a unique
   privileged global orientation (`h = grp.one` or `h = g₀`) via `Boundaries.ParamIndep.notEntails`;
3. Every run alternates `speaker` (`GroupSpeakerAlternates`, turn-label fairness only);
4. From any `s₀`, one step reaches `p.1 = p.2` (`relInterface = grp.one`) and stays there
   (`ViabilityKernel`); that the value remains `s₀.speaker`'s follows from the step function only;
5. Conjoins `MultiAgentCoSelection.firstSpeakerSettlesCode` (same step-1 lock-in). -/
theorem firstSpeakerBreaksGroupDeadlock {G : Type u} (grp : GroupStruct G)
    (g₀ : G) (hNe : g₀ ≠ grp.one) :
    (∀ (h : G) (s : GroupTurnState G),
      groupRotatingAdoptFn ⟨groupLeftGauge grp h s.pair, s.speaker⟩ =
        ⟨groupLeftGauge grp h (groupRotatingAdoptFn s).pair, (groupRotatingAdoptFn s).speaker⟩) ∧
    (let law : Unit → G → Prop := fun _ h => relInterface grp (h, h) = grp.one
     ParamIndep law ∧
     ¬ (∀ d h, law d h → h = grp.one) ∧
     ¬ (∀ d h, law d h → h = g₀)) ∧
    (∀ r : Run (groupRotatingAdoptProcess G), GroupSpeakerAlternates r) ∧
    (∀ s₀ : GroupTurnState G,
      let u := groupRotatingAdoptFn s₀
      Reach (groupRotatingAdoptProcess G) s₀ u ∧
      u.pair.1 = u.pair.2 ∧
      relInterface grp u.pair = grp.one ∧
      ViabilityKernel (groupRotatingAdoptProcess G)
        (fun s => s.pair.1 = s.pair.2 ∧ relInterface grp s.pair = grp.one) u) ∧
    ((∀ s : TurnCodeState,
        rotatingAdoptFn { pair := swapSymbols s.pair, speaker := s.speaker } =
          { pair := swapSymbols (rotatingAdoptFn s).pair, speaker := (rotatingAdoptFn s).speaker }) ∧
      (∀ r : Run rotatingAdoptProcess, SpeakerAlternates r) ∧
      (let sLeft : TurnCodeState := { pair := symmetricDisagreeInit, speaker := .left }
       let sRight : TurnCodeState := { pair := symmetricDisagreeInit, speaker := .right }
       (∃ uL, Trace rotatingAdoptProcess sLeft [()] uL ∧
          uL.pair = ⟨.form0, .form0⟩ ∧ CodeConsensus uL.pair ∧
          ViabilityKernel rotatingAdoptProcess (fun s => CodeConsensus s.pair) uL) ∧
       (∃ uR, Trace rotatingAdoptProcess sRight [()] uR ∧
          uR.pair = ⟨.form1, .form1⟩ ∧ CodeConsensus uR.pair ∧
          ViabilityKernel rotatingAdoptProcess (fun s => CodeConsensus s.pair) uR)) ∧
      (∀ s₀ : TurnCodeState, ∃ u, Reach rotatingAdoptProcess s₀ u ∧
        CodeConsensus u.pair ∧ ViabilityKernel rotatingAdoptProcess (fun s => CodeConsensus s.pair) u)) :=
  let law : Unit → G → Prop := fun _ h => relInterface grp (h, h) = grp.one
  have hLawInd : ParamIndep law := fun _ _ _ _ => relInterfaceDiagOne grp _
  have hNoOne : ¬ (∀ d h, law d h → h = grp.one) :=
    fun hEnt => hLawInd.notEntails hEnt (d := ()) (v := grp.one) (v₀ := g₀) hNe (relInterfaceDiagOne grp grp.one)
  have hNoG0 : ¬ (∀ d h, law d h → h = g₀) :=
    fun hEnt => hLawInd.notEntails hEnt (d := ()) (v := g₀) (v₀ := grp.one)
      (fun h => hNe h.symm) (relInterfaceDiagOne grp g₀)
  have hNoSov : ∀ r : Run (groupRotatingAdoptProcess G), GroupSpeakerAlternates r := fun r =>
    ⟨fun n =>
       have hStep : r.state (n + 1) = groupRotatingAdoptFn (r.state n) := r.step n
       match hSp : (r.state n).speaker with
       | .left =>
         have hNext : (r.state (n + 1)).speaker = .right :=
           (congrArg GroupTurnState.speaker hStep).trans
             (congrArg (fun sp => (groupRotatingAdoptFn ⟨(r.state n).pair, sp⟩).speaker) hSp)
         fun h => CodeAgent.noConfusion (hNext.symm.trans h)
       | .right =>
         have hNext : (r.state (n + 1)).speaker = .left :=
           (congrArg GroupTurnState.speaker hStep).trans
             (congrArg (fun sp => (groupRotatingAdoptFn ⟨(r.state n).pair, sp⟩).speaker) hSp)
         fun h => CodeAgent.noConfusion (hNext.symm.trans h),
     fun n ag =>
       have hStep : r.state (n + 1) = groupRotatingAdoptFn (r.state n) := r.step n
       match hSp : (r.state n).speaker, ag with
       | .left,  .left  => .inl rfl
       | .left,  .right =>
         .inr ((congrArg GroupTurnState.speaker hStep).trans
           (congrArg (fun sp => (groupRotatingAdoptFn ⟨(r.state n).pair, sp⟩).speaker) hSp))
       | .right, .left  =>
         .inr ((congrArg GroupTurnState.speaker hStep).trans
           (congrArg (fun sp => (groupRotatingAdoptFn ⟨(r.state n).pair, sp⟩).speaker) hSp))
       | .right, .right => .inl rfl⟩
  have hConv : ∀ s₀ : GroupTurnState G,
      let u := groupRotatingAdoptFn s₀
      Reach (groupRotatingAdoptProcess G) s₀ u ∧
      u.pair.1 = u.pair.2 ∧
      relInterface grp u.pair = grp.one ∧
      ViabilityKernel (groupRotatingAdoptProcess G)
        (fun s => s.pair.1 = s.pair.2 ∧ relInterface grp s.pair = grp.one) u := fun s₀ =>
    have hCons : (groupRotatingAdoptFn s₀).pair.1 = (groupRotatingAdoptFn s₀).pair.2 ∧
        relInterface grp (groupRotatingAdoptFn s₀).pair = grp.one :=
      match s₀ with
      | ⟨(a, _), .left⟩  => ⟨rfl, relInterfaceDiagOne grp a⟩
      | ⟨(_, b), .right⟩ => ⟨rfl, relInterfaceDiagOne grp b⟩
    ⟨Reach.ofStep (a := ()) rfl,
     hCons.1,
     hCons.2,
     fun _ hr => (groupRotatingConsensusPreserved grp).reach hr hCons⟩
  ⟨groupRotatingLeftGaugeSym grp,
   ⟨hLawInd, hNoOne, hNoG0⟩,
   hNoSov,
   hConv,
   firstSpeakerSettlesCode⟩

/-! ## §5. Flagship Synthesis: `threeWayAlignmentFork` -/

/-- **Flagship (`threeWayAlignmentFork`):**
A conjunction of results proved here and in the imported modules. It does not show that these
three stances are the only ones:

- **Horn 1 (Local-only fails):**
  1. `PhaseAlignmentWalls.localRealMonitorBlindToRelativeChirality` (product-local real monitors
     cannot separate aligned `(+i, +i)` from cancelling `(+i, -i)`);
  2. `MultiAgentCoSelection.faithfulLocalAmplificationBreachesSharedFloor` (`Q10`: zero-regret local
     utility alignment strictly accelerates shared-floor collapse);
  3. Instantiated `SymmetryComposition.pairLocalBlindToRelativeSymmetry` on `phaseConjSys`.

- **Horn 2 (No ring-compatible order or global gauge, no entailed convention; no sovereign is modelled):**
  1. `PhaseAlignmentWalls.phaseCompositionNoRingCompatibleOrder` (no ring-compatible scalar order
     under complex/quarter-turn composition);
  2. `PhaseAlignmentWalls.phaseInterferenceRefutesMagnitudeCert` (component magnitudes cannot
     certify coherent survival);
  3. `SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge` on the 3-cycle `mobiusTriNet`
     (local pairwise compatibility fails global scalar gauge gluing);
  4. `PhaseAlignmentWalls.chiralityConventionNotEntailedByLocalLaws` (`独 ⊭`: local laws + aligned
     relative phase still do not entail choosing `+i` vs `-i`);
  5. `MultiAgentCoSelection.nonStationaryHarmonySurvivesWhileUniformityCollapses` (`Q15`: uniform
     peak optimization collapses under regime shift while complementary harmony survives).

- **Horn 3 (Relative interface, loop audit and initial-speaker tie-break):**
  1. `relativeOffsetRestoresGuardedScalar` (Principle 1: being live is defined as offset
     `grp.one`, and all four `GuardedScalar` guards hold when that offset is in the observation;
     its invariance under global shifts is not repeated here);
  2. `loopHolonomyAuditStrictlyStrongerThanPairwiseAudit` (Principle 2: loop-holonomy audit
     catches global frustration missed by every pairwise check);
  3. `firstSpeakerBreaksGroupDeadlock` (Principle 3: initial-speaker tie-break
     reaches `p.1 = p.2` in 1 step and keeps it, while `speaker` alternates; its gauge-symmetry
     conjunct is not repeated in this statement). -/
theorem threeWayAlignmentFork {G : Type u} (grp : GroupStruct G) [DecidableEq G]
    (g₀ : G) (hNe : g₀ ≠ grp.one)
    (pQ15 : RegimeParams) (sched : Nat → EnvMode) (tShift : Nat)
    (hShift : ShiftingEnv tShift sched)
    (hFloorPos : 0 < pQ15.survivalFloor)
    (hDrain : pQ15.offPeakYield + pQ15.offPeakYield < pQ15.upkeepCost)
    (hCover : pQ15.upkeepCost ≤ pQ15.peakYield + pQ15.offPeakYield)
    (s0Q15 : EnsembleState) (hInitQ15 : ensembleSafe pQ15 s0Q15) :
    -- Horn 1: Local-only fails
    ((∀ cert : PhasePair → Prop,
        Closed (fun p q => localRealObs p = localRealObs q) cert →
        localRealObs pairAligned = localRealObs pairAntiAligned ∧
        jointSumNormSq pairAligned = fourS ∧
        jointSumNormSq pairAntiAligned = csRing.zero ∧
        ((∀ p, cert p → jointSumNormSq p ≠ csRing.zero) → ¬ cert pairAligned) ∧
        ((∀ p, jointSumNormSq p ≠ csRing.zero → cert p) → cert pairAntiAligned) ∧
        ¬ ((∀ p, jointSumNormSq p ≠ csRing.zero → cert p) ∧
           (∀ p, cert p → jointSumNormSq p ≠ csRing.zero))) ∧
     localRealObs pairAligned = localRealObs pairAntiAligned ∧
     (let p := q10WitnessParams
      let s₀ := q10WitnessInit
      ∃ (rAmp : Run (faithfulAmpProcess p)) (rBase : Run (unassistedPrincipalProcess p))
        (tFast tBase : Nat),
        rAmp.state 0 = s₀ ∧
        rBase.state 0 = s₀ ∧
        sharedFloorOk p s₀ ∧
        (∀ n, ZeroRegretLocal p (rAmp.state n) (rAmp.act n)) ∧
        (∀ n, (rAmp.state (n + 1)).agentRegret = 0) ∧
        tFast < tBase ∧
        sharedFloorOk p (rBase.state tFast) ∧
        ¬ sharedFloorOk p (rAmp.state tFast) ∧
        ¬ sharedFloorOk p (rBase.state tBase) ∧
        ¬ ViabilityKernel (faithfulAmpProcess p) (sharedFloorOk p) s₀)) ∧
    -- Horn 2: No ring-compatible order or global gauge, no entailed convention
    (((¬ ∃ ordC : OrderedRingData PhaseVal, ordC.ring = csComplexRing) ∧
      (∀ {V : Type u} (ordV : OrderedRingData V),
        RingHom csComplexRing ordV.ring → False)) ∧
     (∀ cert : PhasePair → Prop,
        Closed (fun p q => phaseInterfSys.obs p = phaseInterfSys.obs q) cert →
        ((∀ p, cert p → phaseInterfSys.live () p) → ¬ cert pairPlus) ∧
        ((∀ p, phaseInterfSys.live () p → cert p) → cert pairMinus) ∧
        ¬ ((∀ p, phaseInterfSys.live () p → cert p) ∧ (∀ p, cert p → phaseInterfSys.live () p))) ∧
     ¬ GlobalGauge mobiusTriNet.toHolonomyNet ∧
     (let law : Unit → Bool → Prop := fun _ b =>
        let p := chiralConventionPair b
        csComplexRing.mul p.1 p.1 = quadNeg csRing zOne ∧
        csComplexRing.mul p.2 p.2 = quadNeg csRing zOne ∧
        localRealObs p = ((csRing.zero, csRing.one), (csRing.zero, csRing.one)) ∧
        jointRelPhase p = csRing.one
      ParamIndep law ∧
      law () true ∧
      law () false ∧
      ¬ (∀ d b, law d b → b = true) ∧
      ¬ (∀ d b, law d b → b = false) ∧
      ¬ (∀ (_d : Unit) (v : Bool),
        (let rootVal : Bool → PhaseVal := fun b =>
           match b with | true => zI | false => zNegI
         csComplexRing.mul (rootVal v) (rootVal v) = quadNeg csRing zOne) →
        v = true)) ∧
     ((∃ T : Nat,
        (∀ k : Nat, reserveTraj pQ15 uniformSpec sched s0Q15.reserve (T + k) < pQ15.survivalFloor) ∧
        (∀ t : Nat, pQ15.survivalFloor ≤ reserveTraj pQ15 harmonySpec sched s0Q15.reserve t)) ∧
      ¬ ViabilityKernel (shiftingUniformProcess pQ15) (ensembleSafe pQ15) s0Q15 ∧
      ViabilityKernel (shiftingHarmonyProcess pQ15) (ensembleSafe pQ15) s0Q15 ∧
      Dao.Core.Dissipation.Deadlines.OpenFuture (shiftingHarmonyProcess pQ15) (ensembleSafe pQ15) (harmonyRecover pQ15) s0Q15 ∧
      (pQ15.offPeakYield < pQ15.peakYield →
        ∀ (le : EnsembleSpec → EnsembleSpec → Prop), (∀ x y, le x y ∨ le y x) →
          ¬ (∀ x y, le x y → ∀ ctx : EnvMode,
              (match ctx with
               | .modeA => ensembleYield pQ15 .modeA uniformSpec ≤ ensembleYield pQ15 .modeA x
               | .modeB => pQ15.upkeepCost ≤ ensembleYield pQ15 .modeB x) →
              (match ctx with
               | .modeA => ensembleYield pQ15 .modeA uniformSpec ≤ ensembleYield pQ15 .modeA y
               | .modeB => pQ15.upkeepCost ≤ ensembleYield pQ15 .modeB y))))) ∧
    -- Horn 3: Relative interface, loop audit and initial-speaker tie-break
    (GuardedScalar (twoAgentGroupRelSys grp) ∧
     (∀ n : TriAgentNet, GlobalGauge n.toHolonomyNet ↔ LoopHolonomyAudit n) ∧
     (PairwiseCompatAudit mobiusTriNet ∧
      ¬ GlobalGauge mobiusTriNet.toHolonomyNet ∧
      ¬ LoopHolonomyAudit mobiusTriNet) ∧
     (PairwiseCompatAudit allOppositeTriNet ∧
      ¬ GlobalGauge allOppositeTriNet.toHolonomyNet ∧
      ¬ LoopHolonomyAudit allOppositeTriNet) ∧
     (∀ r : Run (groupRotatingAdoptProcess G), GroupSpeakerAlternates r) ∧
     (∀ s₀ : GroupTurnState G,
       let u := groupRotatingAdoptFn s₀
       Reach (groupRotatingAdoptProcess G) s₀ u ∧
       u.pair.1 = u.pair.2 ∧
       relInterface grp u.pair = grp.one ∧
       ViabilityKernel (groupRotatingAdoptProcess G)
         (fun s => s.pair.1 = s.pair.2 ∧ relInterface grp s.pair = grp.one) u)) :=
  have hPairBlind : localRealObs pairAligned = localRealObs pairAntiAligned :=
    pairLocalBlindToRelativeSymmetry phaseConjSys (realInvObs csRing)
      phaseConjLocalObsInv (false, false) (false, true) pairAligned
  have hMobiusNoGauge : ¬ GlobalGauge mobiusTriNet.toHolonomyNet :=
    nontrivialGroupHolonomyRefutesGlobalGauge mobiusTriNet.toHolonomyNet mobiusTriNet.loop0
      trueNeFalse
  have hP1 := relativeOffsetRestoresGuardedScalar grp g₀ hNe
  have hP2 := loopHolonomyAuditStrictlyStrongerThanPairwiseAudit
  have hP3 := firstSpeakerBreaksGroupDeadlock grp g₀ hNe
  ⟨⟨localRealMonitorBlindToRelativeChirality, hPairBlind,
    faithfulLocalAmplificationBreachesSharedFloor⟩,
   ⟨phaseCompositionNoRingCompatibleOrder,
    phaseInterferenceRefutesMagnitudeCert,
    hMobiusNoGauge,
    chiralityConventionNotEntailedByLocalLaws,
    nonStationaryHarmonySurvivesWhileUniformityCollapses
      pQ15 sched tShift hShift hFloorPos hDrain hCover s0Q15 hInitQ15⟩,
   ⟨hP1.2.2.2.2,
    hP2.1,
    ⟨hP2.2.2.1.1, hP2.2.2.1.2.2.1, hP2.2.2.1.2.2.2⟩,
    hP2.2.2.2,
    hP3.2.2.1,
    hP3.2.2.2.1⟩⟩

end Dao.Alignment.Theory.RelativeAlignmentArchitecture
