import Init

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# `Wen4TraceSoundness` — Standalone `0`-Axiom `Init`-Only Operational Trace & Complete-Capture Soundness

Standalone `Init`-only, strictly `0`-axiom (`[]`) operational semantics and Five-Law Complete-Capture
soundness companion for Wen 4.0 (`05-wen4-first-principles`), physically isolated under `wen/proofs/`
(zero dependency on `Mathlib` or `formal/Dao/Core/`).

Establishes two sections without any classical axiom, `propext`, `Quot.sound`, `Repr`, or wildcard
sparse-case match:
1. **Section 1 (Per-Glyph Operational Trace Soundness):**
   - `WallTaint` (`4`-axis orthogonal epistemic guardrail lattice `{S2, S3, U, Eff}`), `InfoSig` (`7`-state
     polarity), `Verdict` (`定 · 闭 · 缺 · 悖 · 退 · 逾`), `GlyphOp` (`05-wen4-first-principles`
     `16` `L0` + `2` `L0⁺` + walls + execution/sandbox/chronicle, zero retired legacy tokens),
     `LiveInfoState`, `GlyphDelta`, `proposeGlyph`, `applyDelta`, `stepGlyph`, `runGlyphSeq`.
   - `runGlyphSeqNil`, `runGlyphSeqAppend` (strict compositional associativity / homomorphism),
     `stepGlyphReplayExact` & `runGlyphSeqReplayExact` (lossless replay reconstruction),
     `taintMonotoneOnActivePath` & `taintMonotoneOnActivePathSeq` (monotone active guardrail),
     `linRollbackRestoresSnapshot` (arbitrary nested `临` sandbox rollback restoration),
     `retireWitnessNoFalseContradiction` (`退` append-only chronicle without false `悖`),
     `quoteStratumStrictLtEnforced` & `sameStratumQuoteBlocked` (Wall-4 `v < n` strict guard).
2. **Section 2 (Complete-Capture Five Laws — `FramedMachine` & `ZoomClosure`):**
   - `FramedMachine`, `deltaIsExecutionDeterministic`, `channelChangeRequiresFootprint`,
     `commitList`, `commitListAppend`, `commitListPreservesAllOutside`, `ZoomClosure`,
     `zoomAggregatePreservesAllOutside`, `zoomAggregateOutsideFootprint`, `zoomNestedCommutes`.
   - Concrete non-vacuous instantiation `wen4FramedMachine` over the 10 persistent `StateRoots`
     channels (`StateChannel`) proving `applyDelta` satisfies `FramedMachine` with `0` axioms.
-/

namespace Wen4TraceSoundness

universe u v w z

-- ============================================================================
-- Section 0: Minimal `0`-Axiom `Init` Helpers (Bool / Nat / List)
-- ============================================================================

private theorem boolOrFalseRight : ∀ b : Bool, (b || false) = b
  | false => rfl
  | true => rfl

private theorem boolOrComm : ∀ a b : Bool, (a || b) = (b || a)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

private theorem boolOrAssoc : ∀ a b c : Bool, ((a || b) || c) = (a || (b || c))
  | false, false, false => rfl
  | false, false, true => rfl
  | false, true, false => rfl
  | false, true, true => rfl
  | true, false, false => rfl
  | true, false, true => rfl
  | true, true, false => rfl
  | true, true, true => rfl

/-- Constructive ordering on `Bool` (`false ≤ true`). -/
def BoolLe (a b : Bool) : Prop :=
  a = true → b = true

private theorem boolLeRefl (a : Bool) : BoolLe a a :=
  fun h => h

private theorem boolLeTrans {a b c : Bool} (h1 : BoolLe a b) (h2 : BoolLe b c) : BoolLe a c :=
  fun ha => h2 (h1 ha)

private theorem boolLeOrLeft : ∀ a b : Bool, BoolLe a (a || b)
  | false, _, h => Bool.noConfusion h
  | true, _, _ => rfl

private theorem boolLeOrRight : ∀ a b : Bool, BoolLe b (a || b)
  | false, _, h => h
  | true, _, _ => rfl

private theorem natSuccLeSucc {a b : Nat} (h : a ≤ b) : a + 1 ≤ b + 1 := by
  induction h with
  | refl => exact Nat.le_refl (a + 1)
  | step _ ih => exact Nat.le.step ih

private theorem natBleTrueToLe : ∀ {a b : Nat}, Nat.ble a b = true → a ≤ b
  | 0, 0, _ => Nat.le_refl 0
  | 0, m + 1, _ => Nat.zero_le (m + 1)
  | _ + 1, 0, h => Bool.noConfusion h
  | n + 1, m + 1, h => natSuccLeSucc (natBleTrueToLe (a := n) (b := m) h)

/-- Boolean strict less-than `a < b` computed via `Nat.ble (a + 1) b`. -/
def natBlt (a b : Nat) : Bool :=
  Nat.ble (a + 1) b

private theorem natBltTrueToLt {a b : Nat} (h : natBlt a b = true) : a < b :=
  natBleTrueToLe (a := a + 1) (b := b) h

private theorem natBltFalseOfNotLt {a b : Nat} (h : ¬ (a < b)) : natBlt a b = false := by
  cases hCmp : natBlt a b with
  | false => rfl
  | true => exact False.elim (h (natBltTrueToLt hCmp))

private theorem natNotLtSelf : ∀ n : Nat, ¬ (n < n)
  | 0, h => nomatch h
  | n + 1, h => natNotLtSelf n (Nat.lt_of_succ_lt_succ (n := n) (m := n) h)

-- ============================================================================
-- Section 1: `05-wen4-first-principles` Operational Trace Soundness
-- ============================================================================

/-- Four-axis orthogonal epistemic guardrail `格` (`{S2 验, S3 愿, U 闻, Eff 运}`), decoupled from
open, unbounded object-level precondition fibers `Φ_g`. -/
structure WallTaint where
  hasS2 : Bool
  hasS3 : Bool
  hasU : Bool
  hasEff : Bool

/-- Pure `理 [S1]` guardrail (`∅`). -/
def WallTaint.pureS1 : WallTaint :=
  { hasS2 := false, hasS3 := false, hasU := false, hasEff := false }

/-- Pointwise join on the 4-axis guardrail semilattice. -/
def WallTaint.join (a b : WallTaint) : WallTaint :=
  { hasS2 := a.hasS2 || b.hasS2
    hasS3 := a.hasS3 || b.hasS3
    hasU := a.hasU || b.hasU
    hasEff := a.hasEff || b.hasEff }

/-- Monotone partial order on the 4-axis guardrail semilattice. -/
def WallTaint.le (a b : WallTaint) : Prop :=
  BoolLe a.hasS2 b.hasS2 ∧
  BoolLe a.hasS3 b.hasS3 ∧
  BoolLe a.hasU b.hasU ∧
  BoolLe a.hasEff b.hasEff

/-- Decidable check whether any non-`S1` guardrail bit is set. -/
def WallTaint.isNonPure (t : WallTaint) : Bool :=
  t.hasS2 || t.hasS3 || t.hasU || t.hasEff

theorem wallTaintLeRefl (a : WallTaint) : WallTaint.le a a :=
  ⟨boolLeRefl a.hasS2, boolLeRefl a.hasS3, boolLeRefl a.hasU, boolLeRefl a.hasEff⟩

theorem wallTaintLeTrans {a b c : WallTaint}
    (h1 : WallTaint.le a b) (h2 : WallTaint.le b c) : WallTaint.le a c :=
  ⟨boolLeTrans h1.1 h2.1,
   boolLeTrans h1.2.1 h2.2.1,
   boolLeTrans h1.2.2.1 h2.2.2.1,
   boolLeTrans h1.2.2.2 h2.2.2.2⟩

theorem wallTaintLeJoinLeft (a b : WallTaint) : WallTaint.le a (WallTaint.join a b) :=
  ⟨boolLeOrLeft a.hasS2 b.hasS2,
   boolLeOrLeft a.hasS3 b.hasS3,
   boolLeOrLeft a.hasU b.hasU,
   boolLeOrLeft a.hasEff b.hasEff⟩

theorem wallTaintLeJoinRight (a b : WallTaint) : WallTaint.le b (WallTaint.join a b) :=
  ⟨boolLeOrRight a.hasS2 b.hasS2,
   boolLeOrRight a.hasS3 b.hasS3,
   boolLeOrRight a.hasU b.hasU,
   boolLeOrRight a.hasEff b.hasEff⟩

theorem wallTaintJoinComm (a b : WallTaint) : WallTaint.join a b = WallTaint.join b a := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      dsimp only [WallTaint.join]
      rw [boolOrComm a1 b1, boolOrComm a2 b2, boolOrComm a3 b3, boolOrComm a4 b4]

theorem wallTaintJoinAssoc (a b c : WallTaint) :
    WallTaint.join (WallTaint.join a b) c = WallTaint.join a (WallTaint.join b c) := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      cases c with
      | mk c1 c2 c3 c4 =>
        dsimp only [WallTaint.join]
        rw [boolOrAssoc a1 b1 c1, boolOrAssoc a2 b2 c2,
            boolOrAssoc a3 b3 c3, boolOrAssoc a4 b4 c4]

private theorem wallTaintJoinOfNotNonPure (a b : WallTaint) (h : b.isNonPure = false) :
    WallTaint.join a b = a := by
  cases a with
  | mk a1 a2 a3 a4 =>
    cases b with
    | mk b1 b2 b3 b4 =>
      cases b1 with
      | true => exact False.elim (Bool.noConfusion h)
      | false =>
        cases b2 with
        | true => exact False.elim (Bool.noConfusion h)
        | false =>
          cases b3 with
          | true => exact False.elim (Bool.noConfusion h)
          | false =>
            cases b4 with
            | true => exact False.elim (Bool.noConfusion h)
            | false =>
              dsimp only [WallTaint.join]
              rw [boolOrFalseRight a1, boolOrFalseRight a2,
                  boolOrFalseRight a3, boolOrFalseRight a4]

theorem wallTaintJoinPureRight (a : WallTaint) : WallTaint.join a WallTaint.pureS1 = a :=
  wallTaintJoinOfNotNonPure a WallTaint.pureS1 rfl

/-- 7-state per-glyph information polarity (`≡ / ▼ / ▲ / ⊕ / ⋈ / ⚡ / ◇`). -/
inductive InfoSig where
  | eqFiber
  | mergeFiber
  | splitRefine
  | branchSum
  | glueAtlas
  | faultObs
  | openLocus

/-- Epistemic verdicts (`定 · 闭 · 缺 · 悖 · 退`) plus same-domain scale overflow (`逾`). -/
inductive Verdict where
  | ding
  | bi
  | que
  | bei
  | tui
  | yu

/-- Complete `05-wen4-first-principles` operator alphabet:
`16` pure `L0` + `2` `L0⁺` stochastic + explicit wall markers + execution/sandbox/chronicle
(zero retired legacy tokens `化 / 称 / 迭 / 略 / 谬`). -/
inductive GlyphOp where
  -- L0 Structure (6): 域 映 境 合 分 覆
  | yuDomain (symId : Nat)
  | yingMorphism (symId : Nat)
  | jingWindow (winId : Nat) (refines : Bool)
  | heProduct (claimId : Nat)
  | fenCoproduct (branchId : Nat)
  | fuCover (atlasId : Nat) (glued : Bool)
  -- L0 Logic (4): 同 非 凡 有
  | tongEq (claimId : Nat)
  | feiNeg (claimId : Nat)
  | fanForall (goalId : Nat)
  | youExists (witnessId : Nat)
  -- L0 Causality & Scale (4): 动 施 极 量
  | dongStep (stepId : Nat)
  | shiIntervene (targetId : Nat)
  | jiFixpoint (rankBound : Nat)
  | liangScale (deltaVal : Nat) (withinBound : Bool)
  -- L0 Stratification & Stance (2): 述 愿
  | shuQuote (quotedStratum : Nat)
  | yuanStance (stanceId : Nat)
  -- L0+ Rational Stochastic Pair (2): 混 并
  | hunMix (mixId : Nat)
  | bingIndep (prodId : Nat)
  -- Explicit Wall Guardrail Entries (理 / 验 / 闻)
  | liPure
  | yanObserve (obsId : Nat)
  | wenRumor (rumorId : Nat)
  -- Execution / Sandbox / Chronicle (用 / 运 / 循 / 临入 / 临退 / 退)
  | yongTotalExec (execId : Nat)
  | yunTuringExec (execId : Nat)
  | xunLoopStep (iterId : Nat)
  | linEnter
  | linRollback
  | tuiRetire (witnessId : Nat) (epoch : Nat)

/-- Append-only historical chronicle entry emitted by `退`. -/
structure ChronicleEntry where
  witnessId : Nat
  retiredAt : Nat

/-- Persistent 10-channel state payload (mirrors `StateRoots` slots `0..9`). -/
structure StatePayload where
  envRoot : Nat
  windowRoot : Nat
  claimRoot : Nat
  causalRoot : Nat
  scaleRoot : Nat
  atlasRoot : Nat
  stochRoot : Nat
  taint : WallTaint
  stratum : Nat
  goalRoot : Nat
  retiredLedger : List ChronicleEntry
  execSteps : Nat
  verdict : Verdict
  wall4Fault : Bool

/-- Full discrete live information state `I` carrying the `临` counterfactual sandbox stack. -/
structure LiveInfoState where
  core : StatePayload
  linStack : List StatePayload

/-- Sandbox stack operation recorded in a `GlyphDelta`. -/
inductive StackDelta where
  | unchanged
  | push (snap : StatePayload)
  | popRestore

/-- Exact structured transition differential `Δ_g` proposed by a glyph operator. -/
structure GlyphDelta where
  op : GlyphOp
  sig : InfoSig
  stackDelta : StackDelta
  envNext : Option Nat
  windowNext : Option Nat
  claimNext : Option Nat
  causalNext : Option Nat
  scaleNext : Option Nat
  atlasNext : Option Nat
  stochNext : Option Nat
  taintAdded : WallTaint
  goalNext : Option Nat
  retiredAdded : Option ChronicleEntry
  execNext : Option Nat
  verdictNext : Option Verdict
  wall4FaultNext : Option Bool

private def optOr {α : Type u} (cur : α) : Option α → α
  | none => cur
  | some v => v

private def noopDelta (g : GlyphOp) (sig : InfoSig) : GlyphDelta :=
  { op := g
    sig := sig
    stackDelta := .unchanged
    envNext := none
    windowNext := none
    claimNext := none
    causalNext := none
    scaleNext := none
    atlasNext := none
    stochNext := none
    taintAdded := WallTaint.pureS1
    goalNext := none
    retiredAdded := none
    execNext := none
    verdictNext := none
    wall4FaultNext := none }

/-- Identity (empty) differential used as `FramedMachine.emptyDelta`. -/
def emptyGlyphDelta : GlyphDelta :=
  noopDelta .liPure .eqFiber

/-- Pure read-only operator proposal (`propose_g : I → Δ_g`); never mutates state directly. -/
def proposeGlyph (g : GlyphOp) (s : LiveInfoState) : GlyphDelta :=
  match g with
  | .yuDomain _ =>
    { noopDelta g .branchSum with envNext := some (s.core.envRoot + 1) }
  | .yingMorphism _ =>
    { noopDelta g .branchSum with envNext := some (s.core.envRoot + 1) }
  | .jingWindow _ refines =>
    { noopDelta g (cond refines .splitRefine .mergeFiber) with
      windowNext := some (s.core.windowRoot + 1) }
  | .heProduct _ =>
    { noopDelta g .branchSum with
      envNext := some (s.core.envRoot + 1)
      claimNext := some (s.core.claimRoot + 1) }
  | .fenCoproduct _ =>
    { noopDelta g .glueAtlas with
      claimNext := some (s.core.claimRoot + 1)
      goalNext := some (s.core.goalRoot + 1) }
  | .fuCover _ glued =>
    { noopDelta g (cond glued .splitRefine .faultObs) with
      atlasNext := some (s.core.atlasRoot + 1)
      claimNext := some (s.core.claimRoot + 1)
      verdictNext := some (cond glued .ding .bei) }
  | .tongEq _ =>
    { noopDelta g .eqFiber with claimNext := some (s.core.claimRoot + 1) }
  | .feiNeg _ =>
    { noopDelta g .faultObs with claimNext := some (s.core.claimRoot + 1) }
  | .fanForall _ =>
    { noopDelta g .eqFiber with
      claimNext := some (s.core.claimRoot + 1)
      goalNext := some (s.core.goalRoot + 1) }
  | .youExists _ =>
    { noopDelta g .branchSum with
      claimNext := some (s.core.claimRoot + 1)
      goalNext := some (s.core.goalRoot + 1) }
  | .dongStep _ =>
    { noopDelta g .openLocus with causalNext := some (s.core.causalRoot + 1) }
  | .shiIntervene _ =>
    { noopDelta g .faultObs with causalNext := some (s.core.causalRoot + 1) }
  | .jiFixpoint _ =>
    { noopDelta g .eqFiber with
      causalNext := some (s.core.causalRoot + 1)
      claimNext := some (s.core.claimRoot + 1) }
  | .liangScale _ withinBound =>
    { noopDelta g (cond withinBound .eqFiber .faultObs) with
      scaleNext := some (s.core.scaleRoot + 1)
      verdictNext := some (cond withinBound .ding .yu) }
  | .shuQuote quotedStratum =>
    match natBlt quotedStratum s.core.stratum with
    | true =>
      { noopDelta g .openLocus with
        claimNext := some (s.core.claimRoot + 1)
        wall4FaultNext := some false }
    | false =>
      { noopDelta g .faultObs with
        claimNext := some (s.core.claimRoot + 1)
        verdictNext := some .bei
        wall4FaultNext := some true }
  | .yuanStance _ =>
    { noopDelta g .openLocus with
      claimNext := some (s.core.claimRoot + 1)
      taintAdded := { WallTaint.pureS1 with hasS3 := true } }
  | .hunMix _ =>
    { noopDelta g .mergeFiber with stochNext := some (s.core.stochRoot + 1) }
  | .bingIndep _ =>
    { noopDelta g .branchSum with stochNext := some (s.core.stochRoot + 1) }
  | .liPure =>
    noopDelta g .eqFiber
  | .yanObserve _ =>
    { noopDelta g .openLocus with
      claimNext := some (s.core.claimRoot + 1)
      taintAdded := { WallTaint.pureS1 with hasS2 := true } }
  | .wenRumor _ =>
    { noopDelta g .openLocus with
      claimNext := some (s.core.claimRoot + 1)
      taintAdded := { WallTaint.pureS1 with hasU := true } }
  | .yongTotalExec _ =>
    { noopDelta g .eqFiber with execNext := some (s.core.execSteps + 1) }
  | .yunTuringExec _ =>
    { noopDelta g .openLocus with
      execNext := some (s.core.execSteps + 1)
      taintAdded := { WallTaint.pureS1 with hasEff := true } }
  | .xunLoopStep _ =>
    { noopDelta g .eqFiber with
      execNext := some (s.core.execSteps + 1)
      goalNext := some (s.core.goalRoot + 1) }
  | .linEnter =>
    { noopDelta g .openLocus with stackDelta := .push s.core }
  | .linRollback =>
    { noopDelta g .eqFiber with stackDelta := .popRestore }
  | .tuiRetire wid ep =>
    { noopDelta g .eqFiber with
      retiredAdded := some { witnessId := wid, retiredAt := ep }
      verdictNext := some .tui }

/-- Sole pure state-commit function (`commit : I → Δ → I'`); enforces Delta-IS-Execution. -/
def applyDelta (s : LiveInfoState) (d : GlyphDelta) : LiveInfoState :=
  match d.stackDelta with
  | .popRestore =>
    match s.linStack with
    | [] =>
      { core := { s.core with verdict := optOr s.core.verdict d.verdictNext }
        linStack := [] }
    | snap :: rest =>
      { core := snap, linStack := rest }
  | .push snap =>
    { core := s.core, linStack := snap :: s.linStack }
  | .unchanged =>
    let c := s.core
    let c' : StatePayload := {
      envRoot := optOr c.envRoot d.envNext
      windowRoot := optOr c.windowRoot d.windowNext
      claimRoot := optOr c.claimRoot d.claimNext
      causalRoot := optOr c.causalRoot d.causalNext
      scaleRoot := optOr c.scaleRoot d.scaleNext
      atlasRoot := optOr c.atlasRoot d.atlasNext
      stochRoot := optOr c.stochRoot d.stochNext
      taint := WallTaint.join c.taint d.taintAdded
      stratum := c.stratum
      goalRoot := optOr c.goalRoot d.goalNext
      retiredLedger :=
        match d.retiredAdded with
        | none => c.retiredLedger
        | some entry => entry :: c.retiredLedger
      execSteps := optOr c.execSteps d.execNext
      verdict := optOr c.verdict d.verdictNext
      wall4Fault := optOr c.wall4Fault d.wall4FaultNext
    }
    { core := c', linStack := s.linStack }

/-- Replay a list of structured differentials on a starting state. -/
def applyDeltaList : LiveInfoState → List GlyphDelta → LiveInfoState
  | s, [] => s
  | s, d :: ds => applyDeltaList (applyDelta s d) ds

/-- Single-glyph operator transition `T_g : I → I' × Δ_g`. -/
def stepGlyph (g : GlyphOp) (s : LiveInfoState) : LiveInfoState × GlyphDelta :=
  let d := proposeGlyph g s
  (applyDelta s d, d)

/-- Sequential execution of a glyph stream emitting the full per-glyph differential trace. -/
def runGlyphSeq : List GlyphOp → LiveInfoState → LiveInfoState × List GlyphDelta
  | [], s => (s, [])
  | g :: gs, s =>
    let r1 := stepGlyph g s
    let r2 := runGlyphSeq gs r1.1
    (r2.1, r1.2 :: r2.2)

/-- Empty-stream identity law. -/
theorem runGlyphSeqNil (s : LiveInfoState) :
    runGlyphSeq [] s = (s, []) :=
  rfl

/-- Strict compositional homomorphism / associativity: running `xs ++ ys` equals running `xs`
then `ys` and concatenating their emitted differential traces. -/
theorem runGlyphSeqAppend :
    ∀ (xs ys : List GlyphOp) (s : LiveInfoState),
      runGlyphSeq (xs ++ ys) s =
        ((runGlyphSeq ys (runGlyphSeq xs s).1).1,
         (runGlyphSeq xs s).2 ++ (runGlyphSeq ys (runGlyphSeq xs s).1).2)
  | [], _, _ => rfl
  | g :: xs, ys, s =>
    congrArg
      (fun p : LiveInfoState × List GlyphDelta => (p.1, (stepGlyph g s).2 :: p.2))
      (runGlyphSeqAppend xs ys (stepGlyph g s).1)

/-- First projection of `runGlyphSeqAppend`: sequential state composition. -/
theorem runGlyphSeqAppendFst (xs ys : List GlyphOp) (s : LiveInfoState) :
    (runGlyphSeq (xs ++ ys) s).1 = (runGlyphSeq ys (runGlyphSeq xs s).1).1 := by
  rw [runGlyphSeqAppend xs ys s]

/-- Single-step lossless replay reconstruction: `applyDelta s (stepGlyph g s).2 = (stepGlyph g s).1`. -/
theorem stepGlyphReplayExact (g : GlyphOp) (s : LiveInfoState) :
    applyDelta s (stepGlyph g s).2 = (stepGlyph g s).1 :=
  rfl

/-- Full-sequence lossless replay reconstruction: replaying the emitted trace reproduces the exact
final state bit-for-bit. -/
theorem runGlyphSeqReplayExact :
    ∀ (ops : List GlyphOp) (s : LiveInfoState),
      applyDeltaList s (runGlyphSeq ops s).2 = (runGlyphSeq ops s).1
  | [], _ => rfl
  | g :: ops, s => runGlyphSeqReplayExact ops (stepGlyph g s).1

/-- Predicate identifying active forward steps (every glyph except `linRollback`). -/
def isActiveOp : GlyphOp → Bool
  | .yuDomain _ => true
  | .yingMorphism _ => true
  | .jingWindow _ _ => true
  | .heProduct _ => true
  | .fenCoproduct _ => true
  | .fuCover _ _ => true
  | .tongEq _ => true
  | .feiNeg _ => true
  | .fanForall _ => true
  | .youExists _ => true
  | .dongStep _ => true
  | .shiIntervene _ => true
  | .jiFixpoint _ => true
  | .liangScale _ _ => true
  | .shuQuote _ => true
  | .yuanStance _ => true
  | .hunMix _ => true
  | .bingIndep _ => true
  | .liPure => true
  | .yanObserve _ => true
  | .wenRumor _ => true
  | .yongTotalExec _ => true
  | .yunTuringExec _ => true
  | .xunLoopStep _ => true
  | .linEnter => true
  | .linRollback => false
  | .tuiRetire _ _ => true

/-- Single-step guardrail monotonicity on every active (non-rollback) operator. -/
theorem taintMonotoneOnActivePath (g : GlyphOp) (s : LiveInfoState)
    (hAct : isActiveOp g = true) :
    WallTaint.le s.core.taint (stepGlyph g s).1.core.taint := by
  cases g with
  | linRollback => exact False.elim (Bool.noConfusion hAct)
  | linEnter => exact wallTaintLeRefl s.core.taint
  | shuQuote v =>
    dsimp only [stepGlyph, proposeGlyph]
    cases natBlt v s.core.stratum with
    | false => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
    | true => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | yuDomain _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | yingMorphism _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | jingWindow _ _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | heProduct _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | fenCoproduct _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | fuCover _ _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | tongEq _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | feiNeg _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | fanForall _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | youExists _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | dongStep _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | shiIntervene _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | jiFixpoint _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | liangScale _ _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | yuanStance _ =>
    exact wallTaintLeJoinLeft s.core.taint { WallTaint.pureS1 with hasS3 := true }
  | hunMix _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | bingIndep _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | liPure => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | yanObserve _ =>
    exact wallTaintLeJoinLeft s.core.taint { WallTaint.pureS1 with hasS2 := true }
  | wenRumor _ =>
    exact wallTaintLeJoinLeft s.core.taint { WallTaint.pureS1 with hasU := true }
  | yongTotalExec _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | yunTuringExec _ =>
    exact wallTaintLeJoinLeft s.core.taint { WallTaint.pureS1 with hasEff := true }
  | xunLoopStep _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1
  | tuiRetire _ _ => exact wallTaintLeJoinLeft s.core.taint WallTaint.pureS1

/-- Multi-step guardrail monotonicity across any sequence of active operators. -/
theorem taintMonotoneOnActivePathSeq :
    ∀ (ops : List GlyphOp) (s : LiveInfoState),
      (∀ g ∈ ops, isActiveOp g = true) →
      WallTaint.le s.core.taint (runGlyphSeq ops s).1.core.taint
  | [], s, _ => wallTaintLeRefl s.core.taint
  | g :: ops, s, hAll =>
    wallTaintLeTrans
      (taintMonotoneOnActivePath g s (hAll g (List.Mem.head ops)))
      (taintMonotoneOnActivePathSeq ops (stepGlyph g s).1
        (fun g' hg' => hAll g' (List.Mem.tail g hg')))

/-- Structural characterization of glyph sequences with balanced `临` (`linEnter` / `linRollback`)
sandbox brackets. -/
inductive BalancedLin : List GlyphOp → Prop where
  | nil : BalancedLin []
  | single (g : GlyphOp) (hNoEnter : g ≠ GlyphOp.linEnter)
      (hNoRoll : g ≠ GlyphOp.linRollback) : BalancedLin [g]
  | append (xs ys : List GlyphOp) (hx : BalancedLin xs) (hy : BalancedLin ys) :
      BalancedLin (xs ++ ys)
  | bracket (body : List GlyphOp) (hBody : BalancedLin body) :
      BalancedLin (GlyphOp.linEnter :: (body ++ [GlyphOp.linRollback]))

private theorem stepGlyphNonLinPreservesStack (g : GlyphOp) (s : LiveInfoState)
    (hNoEnter : g ≠ GlyphOp.linEnter) (hNoRoll : g ≠ GlyphOp.linRollback) :
    (stepGlyph g s).1.linStack = s.linStack := by
  cases g with
  | linEnter => exact False.elim (hNoEnter rfl)
  | linRollback => exact False.elim (hNoRoll rfl)
  | shuQuote v =>
    dsimp only [stepGlyph, proposeGlyph]
    cases natBlt v s.core.stratum with
    | false => rfl
    | true => rfl
  | yuDomain _ => rfl
  | yingMorphism _ => rfl
  | jingWindow _ _ => rfl
  | heProduct _ => rfl
  | fenCoproduct _ => rfl
  | fuCover _ _ => rfl
  | tongEq _ => rfl
  | feiNeg _ => rfl
  | fanForall _ => rfl
  | youExists _ => rfl
  | dongStep _ => rfl
  | shiIntervene _ => rfl
  | jiFixpoint _ => rfl
  | liangScale _ _ => rfl
  | yuanStance _ => rfl
  | hunMix _ => rfl
  | bingIndep _ => rfl
  | liPure => rfl
  | yanObserve _ => rfl
  | wenRumor _ => rfl
  | yongTotalExec _ => rfl
  | yunTuringExec _ => rfl
  | xunLoopStep _ => rfl
  | tuiRetire _ _ => rfl

private theorem stepLinRollbackCons (m : LiveInfoState) (snap : StatePayload)
    (tail : List StatePayload) (hStack : m.linStack = snap :: tail) :
    (stepGlyph GlyphOp.linRollback m).1 = { core := snap, linStack := tail } := by
  cases m with
  | mk _ stk =>
    dsimp only at hStack
    subst hStack
    rfl

private theorem runGlyphSeqBalancedPreservesStack
    {body : List GlyphOp} (hBal : BalancedLin body) :
    ∀ (s : LiveInfoState), (runGlyphSeq body s).1.linStack = s.linStack := by
  induction hBal with
  | nil =>
    intro _
    rfl
  | single g hNoEnter hNoRoll =>
    intro s
    exact stepGlyphNonLinPreservesStack g s hNoEnter hNoRoll
  | append xs ys _ _ ihx ihy =>
    intro s
    exact Eq.trans (congrArg LiveInfoState.linStack (runGlyphSeqAppendFst xs ys s))
      (Eq.trans (ihy (runGlyphSeq xs s).1) (ihx s))
  | bracket body _ ihBody =>
    intro s
    let s1 : LiveInfoState := (stepGlyph GlyphOp.linEnter s).1
    have hApp : (runGlyphSeq (body ++ [GlyphOp.linRollback]) s1).1 =
        (stepGlyph GlyphOp.linRollback (runGlyphSeq body s1).1).1 :=
      runGlyphSeqAppendFst body [GlyphOp.linRollback] s1
    have hMid : (runGlyphSeq body s1).1.linStack = s.core :: s.linStack :=
      ihBody s1
    have hRest : (stepGlyph GlyphOp.linRollback (runGlyphSeq body s1).1).1 = s :=
      stepLinRollbackCons (runGlyphSeq body s1).1 s.core s.linStack hMid
    exact congrArg LiveInfoState.linStack (Eq.trans hApp hRest)

/-- `临` counterfactual sandbox exact restoration: after `linEnter`, any balanced body (with
arbitrary nested sandboxes, taint escalation, causal steps, or verdict shifts) followed by
`linRollback` restores the exact pre-sandbox state `s` and guardrail bit-for-bit. -/
theorem linRollbackRestoresSnapshot (s : LiveInfoState) (body : List GlyphOp)
    (hBal : BalancedLin body) :
    (runGlyphSeq (GlyphOp.linEnter :: (body ++ [GlyphOp.linRollback])) s).1 = s :=
  let s1 : LiveInfoState := (stepGlyph GlyphOp.linEnter s).1
  have hApp : (runGlyphSeq (body ++ [GlyphOp.linRollback]) s1).1 =
      (stepGlyph GlyphOp.linRollback (runGlyphSeq body s1).1).1 :=
    runGlyphSeqAppendFst body [GlyphOp.linRollback] s1
  have hMid : (runGlyphSeq body s1).1.linStack = s.core :: s.linStack :=
    runGlyphSeqBalancedPreservesStack hBal s1
  have hRest : (stepGlyph GlyphOp.linRollback (runGlyphSeq body s1).1).1 = s :=
    stepLinRollbackCons (runGlyphSeq body s1).1 s.core s.linStack hMid
  Eq.trans hApp hRest

/-- `退` append-only chronicle theorem: retiring a historical witness never injects logical
contradiction `悖`, always appends the retirement record, preserves every prior chronicle entry,
and adds zero epistemic taint. -/
theorem retireWitnessNoFalseContradiction (wid ep : Nat) (s : LiveInfoState) :
    let s' := (stepGlyph (.tuiRetire wid ep) s).1
    s'.core.verdict ≠ Verdict.bei ∧
    ({ witnessId := wid, retiredAt := ep } : ChronicleEntry) ∈ s'.core.retiredLedger ∧
    (∀ e ∈ s.core.retiredLedger, e ∈ s'.core.retiredLedger) ∧
    s'.core.taint = s.core.taint :=
  ⟨(fun h => by change Verdict.tui = Verdict.bei at h; cases h),
   List.Mem.head s.core.retiredLedger,
   fun _ he => List.Mem.tail ({ witnessId := wid, retiredAt := ep } : ChronicleEntry) he,
   wallTaintJoinPureRight s.core.taint⟩

/-- Wall-4 strict stratification enforcement for `述` (`quotedStratum < s.core.stratum`):
1. If `shuQuote v` succeeds without tripping `wall4Fault`, then strictly `v < s.core.stratum`;
2. Whenever `¬ (v < s.core.stratum)` (same-level or upward self-reference), `shuQuote v`
   unconditionally sets `wall4Fault = true`, verdict `悖`, and polarity `faultObs` (`⚡`). -/
theorem quoteStratumStrictLtEnforced (v : Nat) (s : LiveInfoState) :
    ((stepGlyph (.shuQuote v) s).1.core.wall4Fault = false → v < s.core.stratum) ∧
    (¬ (v < s.core.stratum) →
      (stepGlyph (.shuQuote v) s).1.core.wall4Fault = true ∧
      (stepGlyph (.shuQuote v) s).1.core.verdict = Verdict.bei ∧
      (stepGlyph (.shuQuote v) s).2.sig = InfoSig.faultObs) := by
  constructor
  · intro hOk
    dsimp only [stepGlyph, proposeGlyph] at hOk
    cases hCmp : natBlt v s.core.stratum with
    | true => exact natBltTrueToLt hCmp
    | false =>
      rw [hCmp] at hOk
      change true = false at hOk
      exact False.elim (Bool.noConfusion hOk)
  · intro hNotLt
    have hFalse : natBlt v s.core.stratum = false := natBltFalseOfNotLt hNotLt
    dsimp only [stepGlyph, proposeGlyph]
    rw [hFalse]
    exact ⟨rfl, rfl, rfl⟩

/-- Corollary: quoting one's own stratum (`v = s.core.stratum`) is unconditionally blocked. -/
theorem sameStratumQuoteBlocked (s : LiveInfoState) :
    (stepGlyph (.shuQuote s.core.stratum) s).1.core.wall4Fault = true ∧
    (stepGlyph (.shuQuote s.core.stratum) s).1.core.verdict = Verdict.bei ∧
    (stepGlyph (.shuQuote s.core.stratum) s).2.sig = InfoSig.faultObs :=
  (quoteStratumStrictLtEnforced s.core.stratum s).2 (natNotLtSelf s.core.stratum)

-- ============================================================================
-- Section 2: Complete-Capture Five Laws (`FramedMachine` & `ZoomClosure`)
-- ============================================================================

/-- Iron Law 1 (Delta-IS-Execution) + Iron Law 3 (Write-Isolation Frame Theorem):
a state machine whose sole state transition is `commit : S → Δ → S`, preserving every channel
outside `footprint d` identically. -/
structure FramedMachine (S : Type u) (Ch : Type v) (Val : Type w) (Δ : Type z) where
  read : S → Ch → Val
  emptyDelta : Δ
  footprint : Δ → Ch → Prop
  commit : S → Δ → S
  commitEmpty : ∀ s, commit s emptyDelta = s
  framePreserved : ∀ s d c, ¬ footprint d c → read (commit s d) c = read s c

/-- Iron Law 1 (Delta-IS-Execution determinism): equal differentials induce identical post-states;
no out-of-band silent mutation channel can exist. -/
theorem deltaIsExecutionDeterministic {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) (s : S) {d₁ d₂ : Δ} (h : d₁ = d₂) :
    M.commit s d₁ = M.commit s d₂ :=
  congrArg (M.commit s) h

/-- Contrapositive (constructive `¬¬`): any observable channel change requires the channel not to
lie outside `footprint d`. -/
theorem channelChangeRequiresFootprint {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) (s : S) (d : Δ) (c : Ch)
    (hDiff : M.read (M.commit s d) c ≠ M.read s c) :
    ¬ ¬ M.footprint d c :=
  fun hOut => hDiff (M.framePreserved s d c hOut)

/-- Sequential commit of a list of differentials along a `FramedMachine`. -/
def commitList {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) : S → List Δ → S
  | s, [] => s
  | s, d :: ds => commitList M (M.commit s d) ds

/-- Sequential commit respects list concatenation. -/
theorem commitListAppend {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) :
    ∀ (xs ys : List Δ) (s : S),
      commitList M s (xs ++ ys) = commitList M (commitList M s xs) ys
  | [], _, _ => rfl
  | d :: xs, ys, s => commitListAppend M xs ys (M.commit s d)

/-- Iron Law 3 + Iron Law 4 (Multi-Step Frame Theorem): any channel outside the footprint of every
differential in a sequence `ds` is strictly invariant across `commitList`. -/
theorem commitListPreservesAllOutside {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) (c : Ch) :
    ∀ (ds : List Δ) (s : S), (∀ d ∈ ds, ¬ M.footprint d c) →
      M.read (commitList M s ds) c = M.read s c
  | [], _, _ => rfl
  | d :: ds, s, hOut =>
    Eq.trans
      (commitListPreservesAllOutside M c ds (M.commit s d)
        (fun d' hd' => hOut d' (List.Mem.tail d hd')))
      (M.framePreserved s d c (hOut d (List.Mem.head ds)))

/-- Iron Law 4 (Compositional Zoom Closure): any `L1` compound differential `aggregate ds` produces
the exact same post-state as committing the underlying `L0` micro-frame sequence `ds`, with
subadditive write footprint (zero black-box step skipping). -/
structure ZoomClosure {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    (M : FramedMachine S Ch Val Δ) where
  aggregate : List Δ → Δ
  zoomCommutes : ∀ s ds, M.commit s (aggregate ds) = commitList M s ds
  footprintSubadditive : ∀ ds c, M.footprint (aggregate ds) c → ∃ d ∈ ds, M.footprint d c

/-- Any channel outside all micro-frame footprints is preserved by the aggregated macro commit. -/
theorem zoomAggregatePreservesAllOutside {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    {M : FramedMachine S Ch Val Δ} (Z : ZoomClosure M) (c : Ch) (ds : List Δ) (s : S)
    (hOut : ∀ d ∈ ds, ¬ M.footprint d c) :
    M.read (M.commit s (Z.aggregate ds)) c = M.read s c :=
  Eq.trans (congrArg (fun st => M.read st c) (Z.zoomCommutes s ds))
    (commitListPreservesAllOutside M c ds s hOut)

/-- Footprint subadditivity excludes any un-touched channel from the macro aggregate footprint. -/
theorem zoomAggregateOutsideFootprint {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    {M : FramedMachine S Ch Val Δ} (Z : ZoomClosure M) (c : Ch) (ds : List Δ)
    (hOut : ∀ d ∈ ds, ¬ M.footprint d c) :
    ¬ M.footprint (Z.aggregate ds) c :=
  fun hAgg =>
    match Z.footprintSubadditive ds c hAgg with
    | ⟨d, hdMem, hdFoot⟩ => hOut d hdMem hdFoot

/-- Two-level zoom associativity: aggregating `xs ++ ys` matches committing `aggregate xs`
followed by `aggregate ys`. -/
theorem zoomNestedCommutes {S : Type u} {Ch : Type v} {Val : Type w} {Δ : Type z}
    {M : FramedMachine S Ch Val Δ} (Z : ZoomClosure M) (s : S) (xs ys : List Δ) :
    M.commit s (Z.aggregate (xs ++ ys)) =
      M.commit (M.commit s (Z.aggregate xs)) (Z.aggregate ys) :=
  Eq.trans (Z.zoomCommutes s (xs ++ ys))
    (Eq.trans (commitListAppend M xs ys s)
      (Eq.trans
        (congrArg (fun st => commitList M st ys) (Z.zoomCommutes s xs).symm)
        (Z.zoomCommutes (M.commit s (Z.aggregate xs)) ys).symm))

-- ============================================================================
-- Section 2.1: Non-Vacuous 10-Channel Instantiation (`wen4FramedMachine`)
-- ============================================================================

/-- The 10 persistent `StateRoots` channels (`0..9`) from `wen4_canon_05.json`. -/
inductive StateChannel where
  | env
  | window
  | claim
  | causal
  | scale
  | atlas
  | stoch
  | taint
  | goal
  | ledger

/-- Observable value projected from each of the 10 `StateRoots` channels. -/
inductive ChannelVal where
  | root (n : Nat)
  | claimVal (n : Nat) (verdict : Verdict)
  | taintVal (t : WallTaint) (stratum : Nat) (fault : Bool)
  | goalVal (depth : Nat) (linDepth : Nat)
  | ledgerVal (entries : List ChronicleEntry) (execSteps : Nat)

/-- Read-only channel projection (`&ReadOnlyStateView`). -/
def readChannel (s : LiveInfoState) : StateChannel → ChannelVal
  | .env => .root s.core.envRoot
  | .window => .root s.core.windowRoot
  | .claim => .claimVal s.core.claimRoot s.core.verdict
  | .causal => .root s.core.causalRoot
  | .scale => .root s.core.scaleRoot
  | .atlas => .root s.core.atlasRoot
  | .stoch => .root s.core.stochRoot
  | .taint => .taintVal s.core.taint s.core.stratum s.core.wall4Fault
  | .goal => .goalVal s.core.goalRoot s.linStack.length
  | .ledger => .ledgerVal s.core.retiredLedger s.core.execSteps

/-- Exact minimal write footprint declared by a `GlyphDelta` across the 10 channels. -/
def deltaFootprint (d : GlyphDelta) (c : StateChannel) : Prop :=
  match d.stackDelta with
  | .popRestore => True
  | .push _ => c = StateChannel.goal
  | .unchanged =>
    match c with
    | .env => d.envNext ≠ none
    | .window => d.windowNext ≠ none
    | .claim => d.claimNext ≠ none ∨ d.verdictNext ≠ none
    | .causal => d.causalNext ≠ none
    | .scale => d.scaleNext ≠ none
    | .atlas => d.atlasNext ≠ none
    | .stoch => d.stochNext ≠ none
    | .taint => d.taintAdded.isNonPure = true ∨ d.wall4FaultNext ≠ none
    | .goal => d.goalNext ≠ none
    | .ledger => d.retiredAdded ≠ none ∨ d.execNext ≠ none

private theorem applyEmptyDelta (s : LiveInfoState) :
    applyDelta s emptyGlyphDelta = s := by
  cases s with
  | mk c stk =>
    cases c with
    | mk e w cl ca sc atRoot st tnt str gl led ex v w4 =>
      exact congrArg
        (fun t =>
          ({ core := { envRoot := e, windowRoot := w, claimRoot := cl, causalRoot := ca,
                       scaleRoot := sc, atlasRoot := atRoot, stochRoot := st, taint := t,
                       stratum := str, goalRoot := gl, retiredLedger := led, execSteps := ex,
                       verdict := v, wall4Fault := w4 }
             linStack := stk } : LiveInfoState))
        (wallTaintJoinPureRight tnt)

private theorem applyDeltaPreservesOutside (s : LiveInfoState) (d : GlyphDelta) (c : StateChannel)
    (hOut : ¬ deltaFootprint d c) :
    readChannel (applyDelta s d) c = readChannel s c := by
  cases d with
  | mk _ _ stk envN winN clmN cauN sclN atlN stoN tntAdd glN retAdd exN vrdN w4N =>
    cases stk with
    | popRestore => exact False.elim (hOut True.intro)
    | push _ =>
      cases c with
      | goal => exact False.elim (hOut rfl)
      | env => rfl
      | window => rfl
      | claim => rfl
      | causal => rfl
      | scale => rfl
      | atlas => rfl
      | stoch => rfl
      | taint => rfl
      | ledger => rfl
    | unchanged =>
      cases c with
      | env =>
        cases envN with
        | none => rfl
        | some _ => exact False.elim (hOut (fun h => by cases h))
      | window =>
        cases winN with
        | none => rfl
        | some _ => exact False.elim (hOut (fun h => by cases h))
      | claim =>
        cases clmN with
        | some _ => exact False.elim (hOut (Or.inl (fun h => by cases h)))
        | none =>
          cases vrdN with
          | none => rfl
          | some _ => exact False.elim (hOut (Or.inr (fun h => by cases h)))
      | causal =>
        cases cauN with
        | none => rfl
        | some _ => exact False.elim (hOut (fun h => by cases h))
      | scale =>
        cases sclN with
        | none => rfl
        | some _ => exact False.elim (hOut (fun h => by cases h))
      | atlas =>
        cases atlN with
        | none => rfl
        | some _ => exact False.elim (hOut (fun h => by cases h))
      | stoch =>
        cases stoN with
        | none => rfl
        | some _ => exact False.elim (hOut (fun h => by cases h))
      | taint =>
        cases hT : tntAdd.isNonPure with
        | true => exact False.elim (hOut (Or.inl hT))
        | false =>
          cases w4N with
          | some _ => exact False.elim (hOut (Or.inr (fun h => by cases h)))
          | none =>
            exact congrArg
              (fun t => ChannelVal.taintVal t s.core.stratum s.core.wall4Fault)
              (wallTaintJoinOfNotNonPure s.core.taint tntAdd hT)
      | goal =>
        cases glN with
        | none => rfl
        | some _ => exact False.elim (hOut (fun h => by cases h))
      | ledger =>
        cases retAdd with
        | some _ => exact False.elim (hOut (Or.inl (fun h => by cases h)))
        | none =>
          cases exN with
          | none => rfl
          | some _ => exact False.elim (hOut (Or.inr (fun h => by cases h)))

/-- Concrete non-vacuous `FramedMachine` witness for the Wen 4.0 10-channel operational engine. -/
def wen4FramedMachine : FramedMachine LiveInfoState StateChannel ChannelVal GlyphDelta :=
  { read := readChannel
    emptyDelta := emptyGlyphDelta
    footprint := deltaFootprint
    commit := applyDelta
    commitEmpty := applyEmptyDelta
    framePreserved := applyDeltaPreservesOutside }

/-- Direct corollary: `applyDeltaList` equals `commitList wen4FramedMachine` identically. -/
theorem applyDeltaListEqCommitList :
    ∀ (ds : List GlyphDelta) (s : LiveInfoState),
      applyDeltaList s ds = commitList wen4FramedMachine s ds
  | [], _ => rfl
  | d :: ds, s => applyDeltaListEqCommitList ds (applyDelta s d)

end Wen4TraceSoundness
