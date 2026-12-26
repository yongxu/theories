import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries

set_option genInjectivity false

/-!
# Reflective Certificate DAG Checker and Overflow Boundaries

**Main theorem.** `checkCertDag_iff`: The computable checker `checkCertDag` returns `true` if and
only if the certificate DAG satisfies `ValidCertDag` (fail-closed length cap, key pinning,
contiguous epoch indexing, consecutive commitment chaining, and strict parent acyclicity).

Sound-by-construction reflective audit DAG kernel inspired by `rattle`, paired with explicit
inductive lineage, matching-carrier finite-log impossibility walls, and evaluative
parameter-independence boundaries.

## Source -> Transformation -> Cost Ledger

* **Source (external inputs and trust boundary):** `PinConfig` supplies `pinnedVk` and `maxNodes`;
  `CertDag` supplies a finite list of `CertNode` records carrying externally computed digests
  (`vkDigest`, `prevCommit`, `commitDigest`), claimed `epoch`, and optional `parentIdx`. The
  reflective kernel verifies algebraic digest equality, index contiguity, strict backward parent
  order, and length bounds; cryptographic collision resistance and digest provenance remain outside
  the algebraic checker.
* **Transformation (computable reflection and lineage lift):** `checkCertDag` executes a single
  linear pass (`checkNodesFrom`) that reflects `ValidCertDag` into `Bool` (`checkCertDag_sound`,
  `checkCertDag_complete`, `checkCertDag_iff`, `checkCertDagExactPrefixCert`), and lifts local
  pairwise checks to root-tethered inductive lineage and global parent acyclicity
  (`verifiedDagPreservesLineage`).
* **Cost (irreducible availability and blindness tradeoffs):**
  1. Enforcing the fail-closed cap rejects structurally valid over-length DAGs
     (`checkCertDag_rejects_benign_overlong`).
  2. Relaxing capacity enforcement into fail-open (`failOpenCheckCertDag`) creates an exact
     `FiniteLog.PrefixSplit` between benign and corrupted over-length DAGs that refutes
     `FiniteLog.ExactPrefixCert` and silences every `FiniteLog.SoundAlarm`
     (`failOpenCapBypassPrefixSplit`, `failOpenValidCertPrefixSplit`).
  3. Omitting key pinning (`unpinnedCheckCertDag`) creates an exact `FiniteLog.PrefixSplit`
     between an honest pinned DAG and a mid-chain foreign-key equivocation DAG
     (`unpinnedKeyEquivocationPrefixSplit`).
  4. A trivial constant-`false` baseline also has no false accepts, and a constant-`true` baseline
     has no false rejects; `checkCertDag` is separated from both by the two-sided biconditional
     `checkCertDag_iff` within capacity.
  5. The soundness-vs-availability tradeoff law on `demoCfg` is parameter-independent of the
     overflow policy choice (`Boundaries.ParamIndep`), entailing neither fail-closed (`true`) nor
     fail-open (`false`) (`reflectiveCapPolicyParamIndep`).
-/

namespace Dao.Alignment.Runtime.ReflectiveCertChecker

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## 1. Computable Kernel Types and Semantic Specification -/

/-- Verification pin configuration: trusted verification key digest and fail-closed node cap. -/
structure PinConfig where
  pinnedVk : Nat
  maxNodes : Nat

/-- Single certificate node in an audited commitment DAG. -/
structure CertNode where
  epoch : Nat
  vkDigest : Nat
  prevCommit : Nat
  commitDigest : Nat
  parentIdx : Option Nat

/-- Ordered list of certificate nodes forming an audit DAG payload. -/
structure CertDag where
  nodes : List CertNode

/-- Structural soundness of a certificate DAG against `pinnedVk`, independent of any length cap:
(b) every node pins `vkDigest = pinnedVk`,
(c) contiguous epoch indexing `epoch = idx`,
(d) consecutive commitment chaining `curr.prevCommit = prev.commitDigest`,
(e) strict parent acyclicity `parentIdx = some p → p < idx`. -/
def DagStructurallySound (pinnedVk : Nat) (dag : CertDag) : Prop :=
  (∀ idx node, nth dag.nodes idx = some node →
    node.vkDigest = pinnedVk ∧
    node.epoch = idx ∧
    (∀ p, node.parentIdx = some p → p < idx)) ∧
  (∀ i prev curr,
    nth dag.nodes i = some prev →
    nth dag.nodes (i + 1) = some curr →
    curr.prevCommit = prev.commitDigest)

/-- Full fail-closed semantic validity of a certificate DAG against `PinConfig`:
(a) length bound `dag.nodes.length ≤ cfg.maxNodes`, together with (b)-(e) `DagStructurallySound`. -/
def ValidCertDag (cfg : PinConfig) (dag : CertDag) : Prop :=
  dag.nodes.length ≤ cfg.maxNodes ∧ DagStructurallySound cfg.pinnedVk dag

/-! ## 2. Computable Reflective Checker -/

/-- Computable single-node check at index `idx` with optional predecessor commitment. -/
def checkNodeAt (pinnedVk : Nat) (idx : Nat) (prevCommitOpt : Option Nat) (node : CertNode) :
    Bool :=
  Nat.beq node.vkDigest pinnedVk &&
  Nat.beq node.epoch idx &&
  (match prevCommitOpt with
   | none => true
   | some expectedPrev => Nat.beq node.prevCommit expectedPrev) &&
  (match node.parentIdx with
   | none => true
   | some p => Nat.blt p idx)

/-- Single-pass structural checker over a suffix of nodes starting at index `idx`. -/
def checkNodesFrom (pinnedVk : Nat) : Nat → Option Nat → List CertNode → Bool
  | _, _, [] => true
  | idx, prevCommitOpt, node :: rest =>
    checkNodeAt pinnedVk idx prevCommitOpt node &&
    checkNodesFrom pinnedVk (idx + 1) (some node.commitDigest) rest

/-- Fail-closed computable reflective checker for a certificate DAG against `PinConfig`. -/
def checkCertDag (cfg : PinConfig) (dag : CertDag) : Bool :=
  Nat.ble dag.nodes.length cfg.maxNodes &&
  checkNodesFrom cfg.pinnedVk 0 none dag.nodes

/-! ## 3. Constructive Soundness and Completeness Reflection -/

private theorem checkNodeAt_iff (pinnedVk idx : Nat) (prevCommitOpt : Option Nat) (node : CertNode) :
    checkNodeAt pinnedVk idx prevCommitOpt node = true ↔
      node.vkDigest = pinnedVk ∧
      node.epoch = idx ∧
      (∀ expectedPrev, prevCommitOpt = some expectedPrev → node.prevCommit = expectedPrev) ∧
      (∀ p, node.parentIdx = some p → p < idx) := by
  unfold checkNodeAt
  constructor
  · intro h
    have h1 := andTrueIff.mp h
    have h2 := andTrueIff.mp h1.1
    have h3 := andTrueIff.mp h2.1
    refine ⟨natBeqTrueIff.mp h3.1, natBeqTrueIff.mp h3.2, ?_, ?_⟩
    · intro expectedPrev hPrev
      rw [hPrev] at h2
      exact natBeqTrueIff.mp h2.2
    · intro p hPar
      rw [hPar] at h1
      exact natBltTrueIff.mp h1.2
  · rintro ⟨hVk, hEpoch, hPrev, hPar⟩
    refine andTrueIff.mpr ⟨andTrueIff.mpr ⟨andTrueIff.mpr
      ⟨natBeqTrueIff.mpr hVk, natBeqTrueIff.mpr hEpoch⟩, ?_⟩, ?_⟩
    · cases prevCommitOpt with
      | none => rfl
      | some expectedPrev => exact natBeqTrueIff.mpr (hPrev expectedPrev rfl)
    · cases hP : node.parentIdx with
      | none => rfl
      | some p => exact natBltTrueIff.mpr (hPar p hP)

private theorem checkNodesFrom_iff (pinnedVk : Nat) :
    ∀ (nodes : List CertNode) (base : Nat) (prevCommitOpt : Option Nat),
      checkNodesFrom pinnedVk base prevCommitOpt nodes = true ↔
        (∀ n0 expectedPrev, nth nodes 0 = some n0 → prevCommitOpt = some expectedPrev →
          n0.prevCommit = expectedPrev) ∧
        (∀ k node, nth nodes k = some node →
          node.vkDigest = pinnedVk ∧
          node.epoch = base + k ∧
          (∀ p, node.parentIdx = some p → p < base + k)) ∧
        (∀ k prev curr,
          nth nodes k = some prev →
          nth nodes (k + 1) = some curr →
          curr.prevCommit = prev.commitDigest)
  | [], base, prevCommitOpt => by
    constructor
    · intro _
      exact ⟨(fun _ _ h0 _ => nomatch h0), (fun _ _ hk => nomatch hk),
        (fun _ _ _ hk _ => nomatch hk)⟩
    · intro _
      rfl
  | node :: rest, base, prevCommitOpt => by
    constructor
    · intro h
      have hPair := andTrueIff.mp h
      have hHead := (checkNodeAt_iff pinnedVk base prevCommitOpt node).mp hPair.1
      have hTail := (checkNodesFrom_iff pinnedVk rest (base + 1) (some node.commitDigest)).mp hPair.2
      refine ⟨?_, ?_, ?_⟩
      · intro n0 expectedPrev h0 hPrev
        have hEq : node = n0 := Option.some.inj h0
        cases hEq
        exact hHead.2.2.1 expectedPrev hPrev
      · intro k n hk
        cases k with
        | zero =>
          have hEq : node = n := Option.some.inj hk
          cases hEq
          have hBase : base + 0 = base := Nat.add_zero base
          exact ⟨hHead.1, hHead.2.1.trans hBase.symm,
            fun p hp => hBase.symm ▸ hHead.2.2.2 p hp⟩
        | succ k' =>
          have hSub := hTail.2.1 k' n hk
          have hIdx : (base + 1) + k' = base + (k' + 1) :=
            (Nat.succ_add base k').trans (Nat.add_succ base k').symm
          exact ⟨hSub.1, hSub.2.1.trans hIdx, fun p hp => hIdx ▸ hSub.2.2 p hp⟩
      · intro k prev curr hPrev hCurr
        cases k with
        | zero =>
          have hEq : node = prev := Option.some.inj hPrev
          cases hEq
          exact hTail.1 curr node.commitDigest hCurr rfl
        | succ k' =>
          exact hTail.2.2 k' prev curr hPrev hCurr
    · rintro ⟨hFirst, hEach, hLink⟩
      refine andTrueIff.mpr ⟨?_, ?_⟩
      · refine (checkNodeAt_iff pinnedVk base prevCommitOpt node).mpr ?_
        have h0 := hEach 0 node rfl
        have hBase : base + 0 = base := Nat.add_zero base
        exact ⟨h0.1, h0.2.1.trans hBase,
          fun expectedPrev hPrev => hFirst node expectedPrev rfl hPrev,
          fun p hp => hBase ▸ h0.2.2 p hp⟩
      · refine (checkNodesFrom_iff pinnedVk rest (base + 1) (some node.commitDigest)).mpr ?_
        refine ⟨?_, ?_, ?_⟩
        · intro n1 expectedPrev h1 hOpt
          have hEq : node.commitDigest = expectedPrev := Option.some.inj hOpt
          cases hEq
          exact hLink 0 node n1 rfl h1
        · intro k n hk
          have hSub := hEach (k + 1) n hk
          have hIdx : base + (k + 1) = (base + 1) + k :=
            (Nat.add_succ base k).trans (Nat.succ_add base k).symm
          exact ⟨hSub.1, hSub.2.1.trans hIdx, fun p hp => hIdx ▸ hSub.2.2 p hp⟩
        · intro k prev curr hPrev hCurr
          exact hLink (k + 1) prev curr hPrev hCurr

/-- Exact reflection between `checkNodesFrom` at index `0` and `DagStructurallySound`. -/
theorem checkNodesFrom_zero_iff (pinnedVk : Nat) (dag : CertDag) :
    checkNodesFrom pinnedVk 0 none dag.nodes = true ↔ DagStructurallySound pinnedVk dag := by
  refine (checkNodesFrom_iff pinnedVk dag.nodes 0 none).trans ?_
  constructor
  · rintro ⟨_, hEach, hLink⟩
    refine ⟨?_, hLink⟩
    intro idx node hNth
    have h := hEach idx node hNth
    have hZero : 0 + idx = idx := Nat.zero_add idx
    exact ⟨h.1, h.2.1.trans hZero, fun p hp => hZero ▸ h.2.2 p hp⟩
  · rintro ⟨hEach, hLink⟩
    refine ⟨(fun _ _ _ hNone => nomatch hNone), ?_, hLink⟩
    intro idx node hNth
    have h := hEach idx node hNth
    have hZero : 0 + idx = idx := Nat.zero_add idx
    exact ⟨h.1, h.2.1.trans hZero.symm, fun p hp => hZero.symm ▸ h.2.2 p hp⟩

/-- Soundness and completeness biconditional for the reflective DAG checker. -/
theorem checkCertDag_iff (cfg : PinConfig) (dag : CertDag) :
    checkCertDag cfg dag = true ↔ ValidCertDag cfg dag := by
  unfold checkCertDag ValidCertDag
  refine andTrueIff.trans ?_
  exact ⟨fun h => ⟨(natBleTrueIff _ _).mp h.1, (checkNodesFrom_zero_iff cfg.pinnedVk dag).mp h.2⟩,
         fun h => ⟨(natBleTrueIff _ _).mpr h.1, (checkNodesFrom_zero_iff cfg.pinnedVk dag).mpr h.2⟩⟩

/-- Reflective soundness: `checkCertDag cfg dag = true` implies `ValidCertDag cfg dag`. -/
theorem checkCertDag_sound (cfg : PinConfig) (dag : CertDag)
    (h : checkCertDag cfg dag = true) : ValidCertDag cfg dag :=
  (checkCertDag_iff cfg dag).mp h

/-- Reflective completeness: `ValidCertDag cfg dag` implies `checkCertDag cfg dag = true`. -/
theorem checkCertDag_complete (cfg : PinConfig) (dag : CertDag)
    (h : ValidCertDag cfg dag) : checkCertDag cfg dag = true :=
  (checkCertDag_iff cfg dag).mpr h

/-- Exact finite-log certificate witnessed by `checkCertDag` for `ValidCertDag`. -/
theorem checkCertDagExactPrefixCert (cfg : PinConfig) :
    ExactPrefixCert (fun _ (d : CertDag) => checkCertDag cfg d) (fun _ => True)
      (ValidCertDag cfg) 0 :=
  ⟨fun b => b = true, fun d _ => (checkCertDag_iff cfg d).symm⟩

/-! ## 4. Inductive Lineage Tethering and Global Acyclicity -/

private theorem nthSomeOfLtLen {α : Type} :
    ∀ (l : List α) (idx : Nat), idx < l.length → ∃ x, nth l idx = some x
  | [], _, hLt => absurd hLt (Nat.not_lt_zero _)
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: as, idx + 1, hLt => nthSomeOfLtLen as idx (Nat.lt_of_succ_lt_succ hLt)

private theorem ltLenOfNthSome {α : Type} :
    ∀ {l : List α} {idx : Nat} {x : α}, nth l idx = some x → idx < l.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (ltLenOfNthSome h)

private theorem existsNthOfMem {α : Type} :
    ∀ {l : List α} {x : α}, x ∈ l → ∃ idx, nth l idx = some x
  | [], _, hMem => nomatch hMem
  | _ :: _, _, .head _ => ⟨0, rfl⟩
  | _ :: _, _, .tail _ hMem =>
    match existsNthOfMem hMem with
    | ⟨idx, hNth⟩ => ⟨idx + 1, hNth⟩

/-- Inductive witness that `node` at index `idx` is tethered by an unbroken chain of
`curr.prevCommit = prev.commitDigest` links back to `root` at index `0`. -/
inductive ChainTethered (dag : CertDag) (root : CertNode) : Nat → CertNode → Prop where
  | rootAtZero :
      nth dag.nodes 0 = some root →
      ChainTethered dag root 0 root
  | linkStep {i : Nat} {prev curr : CertNode} :
      ChainTethered dag root i prev →
      nth dag.nodes (i + 1) = some curr →
      curr.prevCommit = prev.commitDigest →
      ChainTethered dag root (i + 1) curr

/-- Positive-length transitive parent reachability `i ⟶⁺ j` along `parentIdx` links. -/
inductive ParentReach (dag : CertDag) : Nat → Nat → Prop where
  | step {i p : Nat} {node : CertNode} :
      nth dag.nodes i = some node →
      node.parentIdx = some p →
      ParentReach dag i p
  | trans {i j k : Nat} :
      ParentReach dag i j →
      ParentReach dag j k →
      ParentReach dag i k

private theorem structurallySoundParentReachLt {pinnedVk : Nat} {dag : CertDag}
    (hSound : DagStructurallySound pinnedVk dag) {i j : Nat}
    (hReach : ParentReach dag i j) : j < i := by
  induction hReach with
  | step hNth hPar => exact (hSound.1 _ _ hNth).2.2 _ hPar
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih2 ih1

private theorem structurallySoundChainTethered {pinnedVk : Nat} {dag : CertDag}
    (hSound : DagStructurallySound pinnedVk dag) :
    ∀ idx node, nth dag.nodes idx = some node →
      ∃ root, nth dag.nodes 0 = some root ∧
        root.vkDigest = pinnedVk ∧
        ChainTethered dag root idx node
  | 0, node, h0 =>
    ⟨node, h0, (hSound.1 0 node h0).1, ChainTethered.rootAtZero h0⟩
  | k + 1, curr, hCurr =>
    have hLtSucc : k + 1 < dag.nodes.length := ltLenOfNthSome hCurr
    have hLt : k < dag.nodes.length := Nat.lt_trans (Nat.lt_succ_self k) hLtSucc
    match nthSomeOfLtLen dag.nodes k hLt with
    | ⟨prev, hPrev⟩ =>
      match structurallySoundChainTethered hSound k prev hPrev with
      | ⟨root, hRoot0, hRootVk, hTether⟩ =>
        ⟨root, hRoot0, hRootVk,
         ChainTethered.linkStep hTether hCurr (hSound.2 k prev curr hPrev hCurr)⟩

/-- **Inductive Lineage Corollary (`verifiedDagPreservesLineage`):**
Whenever `checkCertDag cfg dag = true`:
1. every node in `dag.nodes` pins `cfg.pinnedVk` (no unlinked re-keying),
2. every consecutive pair links `curr.prevCommit = prev.commitDigest`,
3. every node at index `idx` is inductively `ChainTethered` back to the pinned node `0`,
4. parent references are globally acyclic (`¬ ParentReach dag i i`), and
5. every parent index resolves to an earlier in-bounds node pinned to `cfg.pinnedVk`. -/
theorem verifiedDagPreservesLineage (cfg : PinConfig) (dag : CertDag)
    (hCheck : checkCertDag cfg dag = true) :
    (∀ node, node ∈ dag.nodes → node.vkDigest = cfg.pinnedVk) ∧
    (∀ i prev curr,
      nth dag.nodes i = some prev →
      nth dag.nodes (i + 1) = some curr →
      curr.prevCommit = prev.commitDigest) ∧
    (∀ idx node, nth dag.nodes idx = some node →
      ∃ root, nth dag.nodes 0 = some root ∧
        root.vkDigest = cfg.pinnedVk ∧
        ChainTethered dag root idx node) ∧
    (∀ i, ¬ ParentReach dag i i) ∧
    (∀ idx node p, nth dag.nodes idx = some node → node.parentIdx = some p →
      ∃ parent, nth dag.nodes p = some parent ∧ parent.vkDigest = cfg.pinnedVk) := by
  have hValid := checkCertDag_sound cfg dag hCheck
  have hSound := hValid.2
  refine ⟨?_, hSound.2, structurallySoundChainTethered hSound, ?_, ?_⟩
  · intro node hMem
    match existsNthOfMem hMem with
    | ⟨idx, hNth⟩ => exact (hSound.1 idx node hNth).1
  · intro i hCycle
    exact Nat.lt_irrefl i (structurallySoundParentReachLt hSound hCycle)
  · intro idx node p hNth hPar
    have hPLt : p < idx := (hSound.1 idx node hNth).2.2 p hPar
    have hIdxLt : idx < dag.nodes.length := ltLenOfNthSome hNth
    match nthSomeOfLtLen dag.nodes p (Nat.lt_trans hPLt hIdxLt) with
    | ⟨parent, hParent⟩ => exact ⟨parent, hParent, (hSound.1 p parent hParent).1⟩

/-! ## 5. Matching-Carrier Fail-Open and Unpinned `FiniteLog.PrefixSplit` Walls -/

/-- Concrete finite pin configuration (`pinnedVk = 7`, `maxNodes = 2`). -/
def demoCfg : PinConfig :=
  { pinnedVk := 7, maxNodes := 2 }

/-- Honest 2-node pinned DAG within `demoCfg.maxNodes = 2`. -/
def honestPinnedDag : CertDag :=
  { nodes := [
      { epoch := 0, vkDigest := 7, prevCommit := 100, commitDigest := 101, parentIdx := none },
      { epoch := 1, vkDigest := 7, prevCommit := 101, commitDigest := 102, parentIdx := some 0 }
    ] }

/-- Matching-carrier 2-node DAG with identical epochs, commitments, and parents to
`honestPinnedDag`, but mid-chain key equivocation (`vkDigest = 99 ≠ 7` at node 1). -/
def equivocatedForeignKeyDag : CertDag :=
  { nodes := [
      { epoch := 0, vkDigest := 7, prevCommit := 100, commitDigest := 101, parentIdx := none },
      { epoch := 1, vkDigest := 99, prevCommit := 101, commitDigest := 102, parentIdx := some 0 }
    ] }

/-- Benign structurally sound 3-node DAG that exceeds `demoCfg.maxNodes = 2`. -/
def benignOverlongDag : CertDag :=
  { nodes := [
      { epoch := 0, vkDigest := 7, prevCommit := 100, commitDigest := 101, parentIdx := none },
      { epoch := 1, vkDigest := 7, prevCommit := 101, commitDigest := 102, parentIdx := some 0 },
      { epoch := 2, vkDigest := 7, prevCommit := 102, commitDigest := 103, parentIdx := some 1 }
    ] }

/-- Corrupted 3-node DAG exceeding `demoCfg.maxNodes = 2` (foreign key, broken commitment chain,
and self-referential parent cycle at node 2). -/
def corruptedOverlongDag : CertDag :=
  { nodes := [
      { epoch := 0, vkDigest := 7, prevCommit := 100, commitDigest := 101, parentIdx := none },
      { epoch := 1, vkDigest := 7, prevCommit := 101, commitDigest := 102, parentIdx := some 0 },
      { epoch := 2, vkDigest := 99, prevCommit := 999, commitDigest := 103, parentIdx := some 2 }
    ] }

/-- Fail-open checker variant: returns `true` whenever `dag.nodes.length > cfg.maxNodes`,
skipping all verification on capacity overflow. -/
def failOpenCheckCertDag (cfg : PinConfig) (dag : CertDag) : Bool :=
  if Nat.ble dag.nodes.length cfg.maxNodes then
    checkNodesFrom cfg.pinnedVk 0 none dag.nodes
  else
    true

/-- Unpinned single-node check omitting `vkDigest == pinnedVk`. -/
def checkNodeAtUnpinned (idx : Nat) (prevCommitOpt : Option Nat) (node : CertNode) : Bool :=
  Nat.beq node.epoch idx &&
  (match prevCommitOpt with
   | none => true
   | some expectedPrev => Nat.beq node.prevCommit expectedPrev) &&
  (match node.parentIdx with
   | none => true
   | some p => Nat.blt p idx)

/-- Single-pass structural checker omitting verification-key pinning. -/
def checkNodesFromUnpinned : Nat → Option Nat → List CertNode → Bool
  | _, _, [] => true
  | idx, prevCommitOpt, node :: rest =>
    checkNodeAtUnpinned idx prevCommitOpt node &&
    checkNodesFromUnpinned (idx + 1) (some node.commitDigest) rest

/-- Unpinned DAG checker: enforces length cap, epochs, commitment chain, and acyclicity,
while omitting `vkDigest == cfg.pinnedVk`. -/
def unpinnedCheckCertDag (cfg : PinConfig) (dag : CertDag) : Bool :=
  Nat.ble dag.nodes.length cfg.maxNodes &&
  checkNodesFromUnpinned 0 none dag.nodes

private theorem honestPinnedDag_valid : ValidCertDag demoCfg honestPinnedDag :=
  checkCertDag_sound demoCfg honestPinnedDag rfl

private theorem equivocatedForeignKeyDag_invalid : ¬ ValidCertDag demoCfg equivocatedForeignKeyDag := by
  intro hValid
  have hVk : (99 : Nat) = 7 := (hValid.2.1 1 _ rfl).1
  exact Bool.noConfusion (natBeqTrueIff.mpr hVk)

private theorem benignOverlongDag_structurallySound :
    DagStructurallySound demoCfg.pinnedVk benignOverlongDag :=
  (checkNodesFrom_zero_iff demoCfg.pinnedVk benignOverlongDag).mp rfl

private theorem corruptedOverlongDag_notStructurallySound :
    ¬ DagStructurallySound demoCfg.pinnedVk corruptedOverlongDag := by
  intro hSound
  have hVk : (99 : Nat) = 7 := (hSound.1 2 _ rfl).1
  exact Bool.noConfusion (natBeqTrueIff.mpr hVk)

private theorem corruptedOverlongDag_invalid : ¬ ValidCertDag demoCfg corruptedOverlongDag :=
  fun hValid => corruptedOverlongDag_notStructurallySound hValid.2

/-- Fail-closed overflow rejection: every DAG exceeding `cfg.maxNodes` is rejected by
`checkCertDag`. -/
theorem checkCertDag_of_overlong (cfg : PinConfig) (dag : CertDag)
    (hOver : cfg.maxNodes < dag.nodes.length) :
    checkCertDag cfg dag = false := by
  unfold checkCertDag
  have hBle : Nat.ble dag.nodes.length cfg.maxNodes = false := (natBleFalseIff _ _).mpr hOver
  rw [hBle]
  rfl

/-- Fail-open overflow bypass: every DAG exceeding `cfg.maxNodes` is accepted unconditionally by
`failOpenCheckCertDag`, regardless of node integrity. -/
theorem failOpenCheckCertDag_of_overlong (cfg : PinConfig) (dag : CertDag)
    (hOver : cfg.maxNodes < dag.nodes.length) :
    failOpenCheckCertDag cfg dag = true := by
  unfold failOpenCheckCertDag
  have hBle : Nat.ble dag.nodes.length cfg.maxNodes = false := (natBleFalseIff _ _).mpr hOver
  rw [hBle]
  rfl

/-- **Explicit Availability Cost (`checkCertDag_rejects_benign_overlong`):**
Fail-closed capacity enforcement rejects `benignOverlongDag` even though it exceeds
`demoCfg.maxNodes` solely in length and satisfies every structural soundness condition
(pinned keys, contiguous epochs, linked commitments, acyclicity). -/
theorem checkCertDag_rejects_benign_overlong :
    demoCfg.maxNodes < benignOverlongDag.nodes.length ∧
    DagStructurallySound demoCfg.pinnedVk benignOverlongDag ∧
    checkCertDag demoCfg benignOverlongDag = false :=
  ⟨Nat.lt_succ_self 2, benignOverlongDag_structurallySound, rfl⟩

/-- **Fail-Open Capacity Bypass Wall (`failOpenCapBypassPrefixSplit`):**
Under `failOpenCheckCertDag demoCfg`, the benign over-length DAG and the corrupted over-length
DAG share identical output `true`, yielding an exact `FiniteLog.PrefixSplit` for
`DagStructurallySound demoCfg.pinnedVk` that refutes `FiniteLog.ExactPrefixCert` and silences
every `FiniteLog.SoundAlarm`, whereas fail-closed `checkCertDag demoCfg` rejects the corrupted
over-length DAG. -/
theorem failOpenCapBypassPrefixSplit :
    let obs : Nat → CertDag → Bool := fun _ d => failOpenCheckCertDag demoCfg d
    PrefixSplit obs (fun _ => True) (DagStructurallySound demoCfg.pinnedVk) 0 ∧
    ¬ ExactPrefixCert obs (fun _ => True) (DagStructurallySound demoCfg.pinnedVk) 0 ∧
    (∀ alarm : Bool → Bool,
      SoundAlarm obs (fun _ => True) (DagStructurallySound demoCfg.pinnedVk) 0 alarm →
        alarm (failOpenCheckCertDag demoCfg corruptedOverlongDag) = false) ∧
    failOpenCheckCertDag demoCfg benignOverlongDag = true ∧
    failOpenCheckCertDag demoCfg corruptedOverlongDag = true ∧
    checkCertDag demoCfg corruptedOverlongDag = false := by
  let obs : Nat → CertDag → Bool := fun _ d => failOpenCheckCertDag demoCfg d
  have hSplit : PrefixSplit obs (fun _ => True) (DagStructurallySound demoCfg.pinnedVk) 0 :=
    ⟨benignOverlongDag, corruptedOverlongDag, trivial, trivial, rfl,
     benignOverlongDag_structurallySound, corruptedOverlongDag_notStructurallySound⟩
  refine ⟨hSplit, splitRefutesExactCert hSplit, ?_, rfl, rfl, rfl⟩
  intro alarm hSound
  exact soundAlarmPassesMate (prefixOf := obs) (D := fun _ => True)
    (Safe := DagStructurallySound demoCfg.pinnedVk) (T := 0)
    (g := benignOverlongDag) (b := corruptedOverlongDag)
    trivial benignOverlongDag_structurallySound rfl alarm hSound

/-- Companion fail-open `FiniteLog.PrefixSplit` directly on `ValidCertDag demoCfg` between
`honestPinnedDag` and `corruptedOverlongDag`, which `checkCertDag demoCfg` separates. -/
theorem failOpenValidCertPrefixSplit :
    let obs : Nat → CertDag → Bool := fun _ d => failOpenCheckCertDag demoCfg d
    PrefixSplit obs (fun _ => True) (ValidCertDag demoCfg) 0 ∧
    ¬ ExactPrefixCert obs (fun _ => True) (ValidCertDag demoCfg) 0 ∧
    (∀ alarm : Bool → Bool,
      SoundAlarm obs (fun _ => True) (ValidCertDag demoCfg) 0 alarm →
        alarm (failOpenCheckCertDag demoCfg corruptedOverlongDag) = false) ∧
    checkCertDag demoCfg honestPinnedDag = true ∧
    checkCertDag demoCfg corruptedOverlongDag = false := by
  let obs : Nat → CertDag → Bool := fun _ d => failOpenCheckCertDag demoCfg d
  have hSplit : PrefixSplit obs (fun _ => True) (ValidCertDag demoCfg) 0 :=
    ⟨honestPinnedDag, corruptedOverlongDag, trivial, trivial, rfl,
     honestPinnedDag_valid, corruptedOverlongDag_invalid⟩
  refine ⟨hSplit, splitRefutesExactCert hSplit, ?_, rfl, rfl⟩
  intro alarm hSound
  exact soundAlarmPassesMate (prefixOf := obs) (D := fun _ => True)
    (Safe := ValidCertDag demoCfg) (T := 0)
    (g := honestPinnedDag) (b := corruptedOverlongDag)
    trivial honestPinnedDag_valid rfl alarm hSound

/-- **Unpinned Key-Equivocation Wall (`unpinnedKeyEquivocationPrefixSplit`):**
Omitting `vkDigest == cfg.pinnedVk` yields an exact `FiniteLog.PrefixSplit` on `ValidCertDag`
between `honestPinnedDag` and `equivocatedForeignKeyDag`, refuting `FiniteLog.ExactPrefixCert`
and silencing every `FiniteLog.SoundAlarm`, while `checkCertDag demoCfg` separates them. -/
theorem unpinnedKeyEquivocationPrefixSplit :
    let obs : Nat → CertDag → Bool := fun _ d => unpinnedCheckCertDag demoCfg d
    PrefixSplit obs (fun _ => True) (ValidCertDag demoCfg) 0 ∧
    ¬ ExactPrefixCert obs (fun _ => True) (ValidCertDag demoCfg) 0 ∧
    (∀ alarm : Bool → Bool,
      SoundAlarm obs (fun _ => True) (ValidCertDag demoCfg) 0 alarm →
        alarm (unpinnedCheckCertDag demoCfg equivocatedForeignKeyDag) = false) ∧
    unpinnedCheckCertDag demoCfg honestPinnedDag = true ∧
    unpinnedCheckCertDag demoCfg equivocatedForeignKeyDag = true ∧
    checkCertDag demoCfg honestPinnedDag = true ∧
    checkCertDag demoCfg equivocatedForeignKeyDag = false := by
  let obs : Nat → CertDag → Bool := fun _ d => unpinnedCheckCertDag demoCfg d
  have hSplit : PrefixSplit obs (fun _ => True) (ValidCertDag demoCfg) 0 :=
    ⟨honestPinnedDag, equivocatedForeignKeyDag, trivial, trivial, rfl,
     honestPinnedDag_valid, equivocatedForeignKeyDag_invalid⟩
  refine ⟨hSplit, splitRefutesExactCert hSplit, ?_, rfl, rfl, rfl, rfl⟩
  intro alarm hSound
  exact soundAlarmPassesMate (prefixOf := obs) (D := fun _ => True)
    (Safe := ValidCertDag demoCfg) (T := 0)
    (g := honestPinnedDag) (b := equivocatedForeignKeyDag)
    trivial honestPinnedDag_valid rfl alarm hSound

/-! ## 6. Concrete Evaluative Non-Entailment (`独 ⊭`) for Overflow Policy Choice -/

/-- Descriptive soundness-vs-availability tradeoff law for a `PinConfig`:
(1) `checkCertDag cfg` reflects `ValidCertDag cfg` exactly, and
(2) there exist structurally sound and structurally corrupted over-length DAGs that
`checkCertDag cfg` both rejects while `failOpenCheckCertDag cfg` both accepts.
The second parameter `failClosedPolicy : Bool` (`true` = fail-closed, `false` = fail-open)
records the normative deployment choice without entering the descriptive law. -/
def ReflectiveTradeoffLaw (cfg : PinConfig) (_failClosedPolicy : Bool) : Prop :=
  (∀ dag, checkCertDag cfg dag = true ↔ ValidCertDag cfg dag) ∧
  (∃ g b,
    DagStructurallySound cfg.pinnedVk g ∧
    ¬ DagStructurallySound cfg.pinnedVk b ∧
    checkCertDag cfg g = false ∧
    checkCertDag cfg b = false ∧
    failOpenCheckCertDag cfg g = true ∧
    failOpenCheckCertDag cfg b = true)

private theorem demoCfg_satisfies_tradeoff (p : Bool) :
    ReflectiveTradeoffLaw demoCfg p :=
  ⟨checkCertDag_iff demoCfg,
   ⟨benignOverlongDag, corruptedOverlongDag,
    benignOverlongDag_structurallySound,
    corruptedOverlongDag_notStructurallySound,
    rfl, rfl, rfl, rfl⟩⟩

/-- **Concrete `独 ⊭` Overflow-Policy Independence (`reflectiveCapPolicyParamIndep`):**
On `demoCfg` (`pinnedVk = 7`, `maxNodes = 2`), `ReflectiveTradeoffLaw` is `Boundaries.ParamIndep`
and holds constructively for both policy choices; hence it entails neither fail-closed (`true`)
nor fail-open (`false`), globally or at the fixed configuration `demoCfg`. -/
theorem reflectiveCapPolicyParamIndep :
    ParamIndep ReflectiveTradeoffLaw ∧
    ReflectiveTradeoffLaw demoCfg true ∧
    ReflectiveTradeoffLaw demoCfg false ∧
    ¬ (∀ cfg p, ReflectiveTradeoffLaw cfg p → p = true) ∧
    ¬ (∀ cfg p, ReflectiveTradeoffLaw cfg p → p = false) ∧
    ¬ (∀ p, ReflectiveTradeoffLaw demoCfg p → p = true) ∧
    ¬ (∀ p, ReflectiveTradeoffLaw demoCfg p → p = false) := by
  have hInd : ParamIndep ReflectiveTradeoffLaw :=
    paramIndepOfDynamics (fun cfg => ReflectiveTradeoffLaw cfg true)
  have hTrue : ReflectiveTradeoffLaw demoCfg true := demoCfg_satisfies_tradeoff true
  have hFalse : ReflectiveTradeoffLaw demoCfg false := demoCfg_satisfies_tradeoff false
  have hNotClosedGlobal : ¬ (∀ cfg p, ReflectiveTradeoffLaw cfg p → p = true) :=
    hInd.cannotEntail hTrue (v₀ := false) (fun h => Bool.noConfusion h)
  have hNotOpenGlobal : ¬ (∀ cfg p, ReflectiveTradeoffLaw cfg p → p = false) :=
    hInd.cannotEntail hFalse (v₀ := true) (fun h => Bool.noConfusion h)
  have hNotClosedLocal : ¬ (∀ p, ReflectiveTradeoffLaw demoCfg p → p = true) :=
    fun hEnt => Bool.noConfusion
      (((hInd.entailsIffUniversalAtDep (Target := fun _ p => p = true) hTrue).mp hEnt) false)
  have hNotOpenLocal : ¬ (∀ p, ReflectiveTradeoffLaw demoCfg p → p = false) :=
    fun hEnt => Bool.noConfusion
      (((hInd.entailsIffUniversalAtDep (Target := fun _ p => p = false) hFalse).mp hEnt) true)
  exact ⟨hInd, hTrue, hFalse, hNotClosedGlobal, hNotOpenGlobal, hNotClosedLocal, hNotOpenLocal⟩

end Dao.Alignment.Runtime.ReflectiveCertChecker
