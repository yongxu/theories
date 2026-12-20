import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Extensions.AttentionAndCompression
import Dao.Core.Extensions.ImpermanentBecoming

set_option autoImplicit false
set_option genInjectivity false

/-!
# Adaptive Horizons: Compressibility Priors, Embodied Drift & Externalized Recurrence (`Dao.Core.Extensions.AdaptiveHorizons`)

Pure, domain-agnostic `0`-axiom (`Init`-only) capstone formalization establishing the sharp
structural boundaries across the three open horizons of adaptive systems:

1. **Horizon 1 — Unstructured Worlds, Local Compositionality, Symmetry & the `验 ⊭` Meta-Wall:**
   - `nflOffSampleInvolutionWall` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
     exact measure-free off-sample involution pairing every winning hypothesis on `seen` with an
     adversarially flipped losing twin on unseen `u ∉ seen`, inducing `FiberSplit`.
   - `cryptographicChaosForbidsQuotient` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
     any fiber-scrambling deterministic dynamics admits no macro quotient step `Q → Q` and refutes
     every `q`-closed 1-step predictor; witnessed explicitly on a reversible 3-bit bijection
     `scramblingBitCubeWitness` across all 6 proper coordinate windows.
   - `localCompositionalityBeatsExponentialWall` (`@[pillar P2 construction, refines Dao.Core.Structure.OrderAndCycles.noInjectiveIntoShorterList]`):
     for `n ≥ 2`, linear XOR-fold laws collapse exponential `2^n` sample complexity to `n` basis
     probes (`n + 1 < natPow 2 n`), contrasted on `Bool × Bool × Bool` against unrestricted maps.
   - `symmetryOrbitCollapsesSampleComplexity` (`@[pillar P1 construction, refines Dao.Core.Structure.GroupFactorization.equivHomFactorizesGuiQiShu]`):
     equivariance determines entire orbits from one anchor, whereas orbit-breaking restores `FiberSplit`.
   - `compressibilityPriorUncertifiableByFiniteData` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad]`):
     every predictive structural prior `Structured` breaking NFL is provably uncertifiable by finite
     observations (`验 ⊭`).

2. **Horizon 2 — Frozen Slow-State Drift Wall vs. Embodied Continual Co-Becoming & Observability Indeterminacy:**
   - `EmbodiedTrackerState`, `frozenSlowStep`, `embodiedUpdateStep`, and
     `frozenSlowStateDriftWallVsEmbodiedCoBecoming` (`@[pillar P2 obstruction, refines Dao.Core.Extensions.ImpermanentBecoming.decoupledProliferationExhaustsHostAndSelf]`):
     any learner whose slow state freezes after training collapses to `hostReserve = 0` under persistent
     world drift despite **any** bounded fast-context oracle schedule (`¬ ViabilityKernel`), whereas
     coupled embodied updating preserves `Closed`, `ViabilityCert`, `ViabilityKernel`, and `Gfp`
     (witnessed concretely by `embodiedVsFrozenWitness`).
   - `behavioralIndistinguishabilityRefutesInternalCert` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
     behaviorally identical twins splitting an internal predicate refute every third-person `Closed`
     certificate, behavioral decoder, and `extObs`-invariant extractor (`extractorBlindspotWall`).
   - `functionalLawNotEntailsInternalPred` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.ParamIndep.notEntails]`):
     any `ParamIndep` functional law never entails a non-universal internal predicate without an external
     bridge postulate (paired with `behavioralTwinIndepWitness` & `independentNecessaryCountermodel`).

3. **Horizon 3 — Bounded-Depth Feedforward Walls vs. Externalized Symbolic Recurrence:**
   - `BoundedFanInDag` & `boundedDepthDagParityWall` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
     every depth-`D` binary-fan-in feedforward circuit over `N > 2^D` wires constructively omits at least
     `N - 2^D` wires and suffers `FiberSplit` on sequential parity `seqParity N`.
   - `boundedHopCausalChainWall` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
     every `H`-hop-local evaluator (including parallel `H = 2^D`) collapses `(chainGood, chainBad H)`
     while splitting `(H + 1)`-hop reachability.
   - `externalizedScratchpadLiftsFixedDepth` (`@[pillar P4 construction]`):
     feeding fixed depth-`1` intermediate state back onto an external symbolic tape solves arbitrary-length
     `seqParity N`, arbitrary-hop pointer chasing, and universal sequential state machines `foldState`.
   - `faithfulScratchpadQuotientIff` (`@[pillar P1 construction, refines Dao.Core.Kernel.Observation.realizedQuotientExistsIff]`) &
     `lossyScratchpadRefutesRecurrence`: compressed scratchpad recurrence exists iff one-step
     transitions respect the scratchpad quotient.

4. **Permanent Firewalls (`验 ⊭` & `独 ⊭`):**
   - `finiteAdaptiveHistoryNeverCertifies` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad]`)
   - `adaptiveArchitectureNotEntailsNormativeWay` (`@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.ParamIndep.notEntails]`)

All definitions and theorems are `Init`-only with strictly `#[]` axioms across 100% of constants.
-/

namespace Dao.Core.Extensions.AdaptiveHorizons

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Extensions.AttentionAndCompression
open Dao.Core.Extensions.ImpermanentBecoming

universe u v w z

/-! ## 0. Constructive `Init`-Only Helpers (`0` Axioms) -/

/-- Exact boolean XOR without classical coercions. -/
def xorB : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

/-- Exact boolean AND without wildcard match cases. -/
def andB : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

/-- Exact boolean OR without wildcard match cases. -/
def orB : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => true

private theorem xorB_false_left (b : Bool) : xorB false b = b := by
  cases b <;> rfl

private theorem xorB_true_left (b : Bool) : xorB true b = !b := by
  cases b <;> rfl

private theorem xorB_false_right (a : Bool) : xorB a false = a := by
  cases a <;> rfl

private theorem xorB_assoc (a b c : Bool) : xorB (xorB a b) c = xorB a (xorB b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorB_invol (a b : Bool) : xorB a (xorB a b) = b := by
  cases a <;> cases b <;> rfl

/-- Constructive boolean `a ≤ b` on `Nat`. -/
def leBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => leBool a b

private theorem leBool_true_iff : ∀ a b : Nat, leBool a b = true ↔ a ≤ b
  | 0, b => ⟨fun _ => Nat.zero_le b, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_le_succ ((leBool_true_iff a b).mp h),
     fun h => (leBool_true_iff a b).mpr (Nat.le_of_succ_le_succ h)⟩

private theorem leBool_false_iff : ∀ a b : Nat, leBool a b = false ↔ b < a
  | 0, _ => ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | a + 1, 0 => ⟨fun _ => Nat.zero_lt_succ a, fun _ => rfl⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_lt_succ ((leBool_false_iff a b).mp h),
     fun h => (leBool_false_iff a b).mpr (Nat.lt_of_succ_lt_succ h)⟩

/-- Constructive symmetric `Nat` distance `|a - b|`. -/
def distNat (a b : Nat) : Nat := (a - b) + (b - a)

private theorem distNat_self (a : Nat) : distNat a a = 0 := by
  show (a - a) + (a - a) = 0
  rw [Nat.sub_self]

private theorem succLeSubOfAddLt : ∀ (a b tol : Nat), a + tol < b → tol + 1 ≤ b - a
  | 0, b, tol, h => by
    rw [Nat.zero_add] at h
    rw [Nat.sub_zero]
    exact h
  | a + 1, 0, tol, h =>
    False.elim (Nat.not_lt_zero _ h)
  | a + 1, b' + 1, tol, h => by
    rw [Nat.succ_add] at h
    rw [Nat.succ_sub_succ]
    exact succLeSubOfAddLt a b' tol (Nat.lt_of_succ_lt_succ h)

private theorem distNat_lt_of_add_lt {a b tol : Nat} (h : a + tol < b) : tol < distNat a b := by
  have hTolLtSub : tol + 1 ≤ b - a := succLeSubOfAddLt a b tol h
  show tol + 1 ≤ (a - b) + (b - a)
  exact Nat.le_trans hTolLtSub (Nat.le_add_left (b - a) (a - b))

private theorem listAppendLength {α : Type u} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => by
    show ys.length = 0 + ys.length
    rw [Nat.zero_add]
  | _ :: xs, ys =>
    (congrArg Nat.succ (listAppendLength xs ys)).trans (Nat.succ_add xs.length ys.length).symm

private theorem memAppendLeftH {α : Type u} {x : α} {ys : List α} :
    ∀ {xs : List α}, x ∈ xs → x ∈ xs ++ ys
  | [], h => nomatch h
  | _ :: _, .head _ => List.mem_cons_self ..
  | _ :: _, .tail _ h => List.mem_cons_of_mem _ (memAppendLeftH h)

private theorem memAppendRightH {α : Type u} {y : α} {ys : List α} :
    ∀ (xs : List α), y ∈ ys → y ∈ xs ++ ys
  | [], h => h
  | x :: xs, h => List.mem_cons_of_mem x (memAppendRightH xs h)

private theorem listMapCongr {α : Type u} {β : Type v} (f₁ f₂ : α → β) :
    ∀ (xs : List α), (∀ x : α, x ∈ xs → f₁ x = f₂ x) → xs.map f₁ = xs.map f₂
  | [], _ => rfl
  | x :: xs, h => by
    have hHead : f₁ x = f₂ x := h x (List.mem_cons_self ..)
    have hTail : xs.map f₁ = xs.map f₂ :=
      listMapCongr f₁ f₂ xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    show f₁ x :: xs.map f₁ = f₂ x :: xs.map f₂
    rw [hHead, hTail]

private theorem memNat_false_not_mem (j : Nat) :
    ∀ (xs : List Nat), memNat j xs = false → ¬ j ∈ xs
  | [], _, hMem => nomatch hMem
  | x :: xs, hFalse, hMem => by
    unfold memNat at hFalse
    cases hDec : Nat.decEq x j with
    | isTrue hEq =>
      rw [hDec] at hFalse
      exact Bool.noConfusion hFalse
    | isFalse hNe =>
      rw [hDec] at hFalse
      cases hMem with
      | head => exact hNe rfl
      | tail _ hTail => exact memNat_false_not_mem j xs hFalse hTail

private theorem oneLeSubOfLt : ∀ {a b : Nat}, a < b → 1 ≤ b - a
  | 0, b + 1, _ => Nat.succ_le_succ (Nat.zero_le b)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact oneLeSubOfLt (Nat.lt_of_succ_lt_succ h)

private def findUncoveredAux (dims : List Nat) :
    ∀ (k : Nat), 0 < countUncovered k dims → { j : Nat // j < k ∧ memNat j dims = false }
  | 0, hPos => False.elim (Nat.lt_irrefl 0 hPos)
  | k + 1, hPos =>
    match hMem : memNat k dims with
    | false => ⟨k, Nat.lt_succ_self k, hMem⟩
    | true =>
      have hPrev : 0 < countUncovered k dims := by
        unfold countUncovered at hPos
        rw [hMem] at hPos
        exact hPos
      match findUncoveredAux dims k hPrev with
      | ⟨j, hjLt, hjFalse⟩ => ⟨j, Nat.lt_trans hjLt (Nat.lt_succ_self k), hjFalse⟩

/-- Constructively extracts an index `j < N` absent from `dims` whenever `dims.length < N` (`0` axioms). -/
def findUncoveredNat (N : Nat) (dims : List Nat) (hLt : dims.length < N) :
    { j : Nat // j < N ∧ memNat j dims = false } :=
  have hSub : 1 ≤ N - dims.length := oneLeSubOfLt hLt
  have hCnt : 1 ≤ countUncovered N dims :=
    Nat.le_trans hSub (missingDimsCountLowerBound dims.length N dims (Nat.le_refl dims.length))
  findUncoveredAux dims N (Nat.lt_of_lt_of_le Nat.zero_lt_one hCnt)

/-! ## 1. Horizon 1: Unstructured Worlds, Local Compositionality, Symmetry & `验 ⊭` -/

/-- Flip a predicate `f : S → Bool` exclusively at a single target state `u : S`. -/
def flipAt {S : Type u} [DecidableEq S] (u : S) (f : S → Bool) (x : S) : Bool :=
  match decEq x u with
  | isTrue _ => !(f u)
  | isFalse _ => f x

private theorem flipAt_self {S : Type u} [DecidableEq S] (u : S) (f : S → Bool) :
    flipAt u f u = !(f u) := by
  unfold flipAt
  cases hDec : decEq u u with
  | isTrue _ => rfl
  | isFalse hNe => exact False.elim (hNe rfl)

private theorem flipAt_other {S : Type u} [DecidableEq S] {u x : S} (f : S → Bool) (hNe : x ≠ u) :
    flipAt u f x = f x := by
  unfold flipAt
  cases hDec : decEq x u with
  | isTrue hEq => exact False.elim (hNe hEq)
  | isFalse _ => rfl

private theorem flipAt_invol {S : Type u} [DecidableEq S] (u : S) (f : S → Bool) (x : S) :
    flipAt u (flipAt u f) x = f x := by
  cases hDec : decEq x u with
  | isTrue hEq =>
    subst hEq
    rw [flipAt_self, flipAt_self]
    cases f x <;> rfl
  | isFalse hNe =>
    rw [flipAt_other _ hNe, flipAt_other _ hNe]

/-- **NFL Off-Sample Involution Wall (`nflOffSampleInvolutionWall`, P1 obstruction, `0` axioms):**
for any finite training sample `seen : List S` and unseen point `u ∉ seen`, `flipAt u` defines a
exact involution over worlds `S → Bool` preserving all training observations identically while flipping
the unseen label at `u`—pairing every world on which a learner succeeds with a twin on which it fails,
splitting `FiberSplit obsSeen`, and refuting every `obsSeen`-closed certificate. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem nflOffSampleInvolutionWall {S : Type u} [DecidableEq S]
    (seen : List S) (u : S) (hUnseen : ¬ u ∈ seen) (f : S → Bool) :
    let obsSeen : (S → Bool) → List Bool := fun w => seen.map w
    (obsSeen (flipAt u f) = obsSeen f) ∧
    (flipAt u f u ≠ f u) ∧
    (∀ x : S, flipAt u (flipAt u f) x = f x) ∧
    (∀ (L : List Bool → Bool),
      (L (obsSeen f) = f u ↔ L (obsSeen (flipAt u f)) ≠ flipAt u f u)) ∧
    FiberSplit obsSeen (fun w => w u = true) ∧
    (∀ cert : (S → Bool) → Prop, Closed (fun w₁ w₂ => obsSeen w₁ = obsSeen w₂) cert →
      ¬ ((∀ w, w u = true → cert w) ∧ (∀ w, cert w → w u = true))) := by
  intro obsSeen
  have hObsEq : obsSeen (flipAt u f) = obsSeen f :=
    listMapCongr (flipAt u f) f seen fun x hx =>
      flipAt_other f fun hEq => hUnseen (hEq ▸ hx)
  have hDiff : flipAt u f u ≠ f u := by
    rw [flipAt_self]
    cases f u <;> exact fun h => Bool.noConfusion h
  have hSplit : FiberSplit obsSeen (fun w => w u = true) := by
    cases hFu : f u with
    | true => exact ⟨f, flipAt u f, hObsEq.symm, hFu,
      fun h => by dsimp only at h; rw [flipAt_self, hFu] at h; exact Bool.noConfusion h⟩
    | false =>
      have hFlipTrue : flipAt u f u = true := by
        rw [flipAt_self, hFu]
        rfl
      exact ⟨flipAt u f, f, hObsEq, hFlipTrue, fun h => Bool.noConfusion (hFu.symm.trans h)⟩
  refine ⟨hObsEq, hDiff, flipAt_invol u f, fun L => ?_, hSplit, fun cert hClosed => ?_⟩
  · constructor
    · intro hOk hEq
      have hEq2 : L (obsSeen f) = flipAt u f u := hObsEq ▸ hEq
      exact hDiff (hEq2.symm.trans hOk)
    · intro hFail
      rw [hObsEq, flipAt_self] at hFail
      cases hPred : L (obsSeen f) with
      | true =>
        cases hV : f u with
        | true => rfl
        | false =>
          have hNot : L (obsSeen f) = !(f u) := by rw [hPred, hV]; rfl
          exact False.elim (hFail hNot)
      | false =>
        cases hV : f u with
        | false => rfl
        | true =>
          have hNot : L (obsSeen f) = !(f u) := by rw [hPred, hV]; rfl
          exact False.elim (hFail hNot)
  · exact fiberSplitRefutesClosedCert hSplit cert hClosed

/-- **Cryptographic Chaos Forbids Quotients (`cryptographicChaosForbidsQuotient`, P1 obstruction, `0` axioms):**
whenever deterministic step dynamics `step : S → S` scrambles two states sharing the same macro projection
`q s₁ = q s₂` into distinct macro images `q (step s₁) ≠ q (step s₂)`:
(1) no macro endomap `macroStep : Q → Q` commutes with `step`;
(2) `FiberSplit q (fun s => q (step s) = q (step s₁))` holds;
(3) every `q`-closed 1-step predictor certificate fails soundness/completeness. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem cryptographicChaosForbidsQuotient {S : Type u} {Q : Type v}
    (step : S → S) (q : S → Q) {s₁ s₂ : S}
    (hSame : q s₁ = q s₂) (hScramble : q (step s₁) ≠ q (step s₂)) :
    (¬ ∃ macroStep : Q → Q, ∀ s : S, q (step s) = macroStep (q s)) ∧
    FiberSplit q (fun s => q (step s) = q (step s₁)) ∧
    (∀ cert : S → Prop, Closed (fun x y => q x = q y) cert →
      ¬ ((∀ s, q (step s) = q (step s₁) → cert s) ∧
         (∀ s, cert s → q (step s) = q (step s₁)))) := by
  have hSplit : FiberSplit q (fun s => q (step s) = q (step s₁)) :=
    ⟨s₁, s₂, hSame, rfl, fun hEq => hScramble hEq.symm⟩
  refine ⟨fun ⟨macroStep, hComm⟩ => hScramble ?_, hSplit, fun cert hClosed => ?_⟩
  · exact (hComm s₁).trans ((congrArg macroStep hSame).trans (hComm s₂).symm)
  · exact fiberSplitRefutesClosedCert hSplit cert hClosed

private def scrambleCube : Bool × Bool × Bool → Bool × Bool × Bool
  | (a, b, c) => (b, xorB a c, xorB b a)

private def scrambleCubeInv : Bool × Bool × Bool → Bool × Bool × Bool
  | (x, y, z) => (xorB x z, x, xorB y (xorB x z))

private theorem scrambleCubeBijective :
    (∀ s : Bool × Bool × Bool, scrambleCubeInv (scrambleCube s) = s) ∧
    (∀ s : Bool × Bool × Bool, scrambleCube (scrambleCubeInv s) = s) := by
  constructor
  · intro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  · intro ⟨x, y, z⟩
    cases x <;> cases y <;> cases z <;> rfl

/-- Concrete reversible 3-bit bijection on `Bool × Bool × Bool` proving zero non-trivial coordinate
windows (`fst`, `snd.1`, `snd.2`, `(fst, snd.1)`, `(fst, snd.2)`, `(snd.1, snd.2)`) admit a closed
macroscopic quotient dynamics (`¬ ∃ macroStep`). -/
theorem scramblingBitCubeWitness :
    (∀ s : Bool × Bool × Bool, scrambleCubeInv (scrambleCube s) = s) ∧
    (¬ ∃ m : Bool → Bool, ∀ s, (scrambleCube s).1 = m s.1) ∧
    (¬ ∃ m : Bool → Bool, ∀ s, (scrambleCube s).2.1 = m s.2.1) ∧
    (¬ ∃ m : Bool → Bool, ∀ s, (scrambleCube s).2.2 = m s.2.2) ∧
    (¬ ∃ m : Bool × Bool → Bool × Bool, ∀ s,
      ((scrambleCube s).1, (scrambleCube s).2.1) = m (s.1, s.2.1)) ∧
    (¬ ∃ m : Bool × Bool → Bool × Bool, ∀ s,
      ((scrambleCube s).1, (scrambleCube s).2.2) = m (s.1, s.2.2)) ∧
    (¬ ∃ m : Bool × Bool → Bool × Bool, ∀ s,
      ((scrambleCube s).2.1, (scrambleCube s).2.2) = m (s.2.1, s.2.2)) := by
  refine ⟨scrambleCubeBijective.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cryptographicChaosForbidsQuotient scrambleCube (fun s => s.1)
      (s₁ := (false, false, false)) (s₂ := (false, true, false)) rfl
      (fun h => Bool.noConfusion h)).1
  · exact (cryptographicChaosForbidsQuotient scrambleCube (fun s => s.2.1)
      (s₁ := (false, false, false)) (s₂ := (true, false, false)) rfl
      (fun h => Bool.noConfusion h)).1
  · exact (cryptographicChaosForbidsQuotient scrambleCube (fun s => s.2.2)
      (s₁ := (false, false, false)) (s₂ := (true, false, false)) rfl
      (fun h => Bool.noConfusion h)).1
  · exact (cryptographicChaosForbidsQuotient scrambleCube (fun s => (s.1, s.2.1))
      (s₁ := (false, false, false)) (s₂ := (false, false, true)) rfl
      (fun h => Bool.noConfusion (congrArg Prod.snd h))).1
  · exact (cryptographicChaosForbidsQuotient scrambleCube (fun s => (s.1, s.2.2))
      (s₁ := (false, false, false)) (s₂ := (false, true, false)) rfl
      (fun h => Bool.noConfusion (congrArg Prod.fst h))).1
  · exact (cryptographicChaosForbidsQuotient scrambleCube (fun s => (s.2.1, s.2.2))
      (s₁ := (false, false, false)) (s₂ := (true, false, false)) rfl
      (fun h => Bool.noConfusion (congrArg Prod.fst h))).1

/-- One-hot basis vector over `Nat`. -/
def basisVec (i j : Nat) : Bool :=
  match Nat.decEq i j with
  | isTrue _ => true
  | isFalse _ => false

private theorem basisVec_self (i : Nat) : basisVec i i = true := by
  unfold basisVec
  cases h : Nat.decEq i i with
  | isTrue _ => rfl
  | isFalse hNe => exact False.elim (hNe rfl)

private theorem basisVec_other {i j : Nat} (hNe : i ≠ j) : basisVec i j = false := by
  unfold basisVec
  cases h : Nat.decEq i j with
  | isTrue hEq => exact False.elim (hNe hEq)
  | isFalse _ => rfl

/-- Linear additive XOR-fold evaluator over first `n` coordinates. -/
def linearEvalRec (w x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorB (andB (w n) (x n)) (linearEvalRec w x n)

private theorem linearEvalRec_basis_gt (w : Nat → Bool) (i : Nat) :
    ∀ k : Nat, k ≤ i → linearEvalRec w (basisVec i) k = false
  | 0, _ => rfl
  | k + 1, hLe => by
    have hNe : i ≠ k := fun hEq => Nat.lt_irrefl i (hEq ▸ hLe)
    have hPrev : linearEvalRec w (basisVec i) k = false :=
      linearEvalRec_basis_gt w i k (Nat.le_of_lt (Nat.lt_of_succ_le hLe))
    show xorB (andB (w k) (basisVec i k)) (linearEvalRec w (basisVec i) k) = false
    rw [basisVec_other hNe, hPrev]
    cases w k <;> rfl

private theorem linearEvalRec_basis_exact (w : Nat → Bool) (i : Nat) :
    ∀ k : Nat, i < k → linearEvalRec w (basisVec i) k = w i
  | 0, hLt => False.elim (Nat.not_lt_zero i hLt)
  | k + 1, hLt => by
    cases hDec : Nat.decEq i k with
    | isTrue hEq =>
      subst hEq
      have hBelow : linearEvalRec w (basisVec i) i = false :=
        linearEvalRec_basis_gt w i i (Nat.le_refl i)
      show xorB (andB (w i) (basisVec i i)) (linearEvalRec w (basisVec i) i) = w i
      rw [basisVec_self i, hBelow, xorB_false_right]
      cases w i <;> rfl
    | isFalse hNe =>
      have hLtK : i < k :=
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLt) with
        | .inl h => h
        | .inr hEq => False.elim (hNe hEq)
      have ih : linearEvalRec w (basisVec i) k = w i := linearEvalRec_basis_exact w i k hLtK
      show xorB (andB (w k) (basisVec i k)) (linearEvalRec w (basisVec i) k) = w i
      rw [basisVec_other hNe, ih]
      cases w k <;> exact xorB_false_left (w i)

private theorem linearEvalRec_congr (w₁ w₂ x : Nat → Bool) :
    ∀ n : Nat, (∀ i : Nat, i < n → w₁ i = w₂ i) →
      linearEvalRec w₁ x n = linearEvalRec w₂ x n
  | 0, _ => rfl
  | n + 1, hEq => by
    have hHead : w₁ n = w₂ n := hEq n (Nat.lt_succ_self n)
    have hTail : linearEvalRec w₁ x n = linearEvalRec w₂ x n :=
      linearEvalRec_congr w₁ w₂ x n (fun i hi => hEq i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    show xorB (andB (w₁ n) (x n)) (linearEvalRec w₁ x n) =
      xorB (andB (w₂ n) (x n)) (linearEvalRec w₂ x n)
    rw [hHead, hTail]

private theorem twoLePowGtSucc : ∀ n : Nat, 2 ≤ n → n + 1 < natPow 2 n
  | 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | 1, h => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
  | 2, _ => Nat.lt_succ_self 3
  | (k + 2) + 1, _ => by
    have ih : (k + 2) + 1 < natPow 2 (k + 2) := twoLePowGtSucc (k + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
    have hGt3 : 3 ≤ k + 3 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
    have hSum : (k + 3) + 1 < natPow 2 (k + 2) + natPow 2 (k + 2) := by
      have h1 : (k + 2) + 1 + 1 ≤ natPow 2 (k + 2) := ih
      have h4 : 4 ≤ (k + 2) + 1 + 1 :=
        Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
      have hPow2 : 4 ≤ natPow 2 (k + 2) := Nat.le_trans h4 h1
      have hPos : 2 ≤ natPow 2 (k + 2) :=
        Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) hPow2)
      exact Nat.lt_of_le_of_lt h1
        (Nat.lt_trans (Nat.lt_succ_self (natPow 2 (k + 2)))
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le Nat.one_lt_two hPos) (natPow 2 (k + 2))))
    have hMul2 : 2 * natPow 2 (k + 2) = natPow 2 (k + 2) + natPow 2 (k + 2) := by
      show 2 * natPow 2 (k + 2) = natPow 2 (k + 2) + natPow 2 (k + 2)
      rw [Nat.two_mul]
    show (k + 2 + 1) + 1 < 2 * natPow 2 (k + 2)
    rw [hMul2]
    exact hSum

/-- **Local Compositionality Beats Exponential Wall (`localCompositionalityBeatsExponentialWall`, P2 construction, `0` axioms):**
refines `Dao.Core.Structure.OrderAndCycles.noInjectiveIntoShorterList`:
1. For all `n ≥ 2`, `n + 1 < natPow 2 n` (`O(n)` vs exponential state space).
2. Any two linear XOR-fold laws `w₁, w₂` agreeing on just the `n` basis vectors `basisVec i` (`i < n`)
   agree identically across ALL `natPow 2 n` binary inputs `x : Nat → Bool` (zero-shot composition).
3. Conversely, unrestricted functions on `Bool × Bool × Bool` (`3-XOR` vs `3-OR`) agree on all 4 basis
   probes `(F,F,F), (T,F,F), (F,T,F), (F,F,T)` while splitting on `(T,T,F)` (`FiberSplit`). -/
@[pillar P2 construction, analogous_to Dao.Core.Structure.OrderAndCycles.noInjectiveIntoShorterList]
theorem localCompositionalityBeatsExponentialWall :
    (∀ n : Nat, 2 ≤ n → n + 1 < natPow 2 n) ∧
    (∀ (n : Nat) (w₁ w₂ : Nat → Bool),
      (∀ i : Nat, i < n → linearEvalRec w₁ (basisVec i) n = linearEvalRec w₂ (basisVec i) n) →
      ∀ x : Nat → Bool, linearEvalRec w₁ x n = linearEvalRec w₂ x n) ∧
    (let probes : List (Bool × Bool × Bool) :=
        [(false, false, false), (true, false, false), (false, true, false), (false, false, true)]
     let fXor : Bool × Bool × Bool → Bool := fun (a, b, c) => xorB a (xorB b c)
     let fOr : Bool × Bool × Bool → Bool := fun (a, b, c) => orB a (orB b c)
     probes.length < natPow 2 3 ∧
     probes.map fXor = probes.map fOr ∧
     fXor (true, true, false) ≠ fOr (true, true, false)) := by
  refine ⟨twoLePowGtSucc, fun n w₁ w₂ hAgree x => ?_, ?_⟩
  · exact linearEvalRec_congr w₁ w₂ x n fun i hi =>
      (linearEvalRec_basis_exact w₁ i n hi).symm.trans
        ((hAgree i hi).trans (linearEvalRec_basis_exact w₂ i n hi))
  · exact ⟨Nat.le_trans (Nat.le_succ 5) (Nat.le_trans (Nat.le_succ 6) (Nat.le_succ 7)),
      rfl, fun h => Bool.noConfusion h⟩

/-- **Symmetry Orbit Collapses Sample Complexity (`symmetryOrbitCollapsesSampleComplexity`, P1 construction, `0` axioms):**
under an equivariant map `f : EquivHom A B`, observing `f.onState x₀` at a single anchor determines
every unseen orbit point `A.act g x₀`; breaking equivariance at some `A.act g x₀` splits the
anchor-agreement fiber `fun p => p x₀`. -/
@[pillar P1 construction, analogous_to Dao.Core.Structure.GroupFactorization.equivHomFactorizesGuiQiShu]
theorem symmetryOrbitCollapsesSampleComplexity
    {G₁ : Type u} {X₁ : Type v} {G₂ : Type w} {X₂ : Type z}
    {A : CarrierGroupSys G₁ X₁} {B : CarrierGroupSys G₂ X₂}
    (f : EquivHom A B) (x₀ : X₁) :
    (∀ (hPred : X₁ → X₂), hPred x₀ = f.onState x₀ →
      (∀ g s, hPred (A.act g s) = B.act (f.onGroup g) (hPred s)) →
      ∀ g : G₁, hPred (A.act g x₀) = f.onState (A.act g x₀)) ∧
    (∀ (hBroken : X₁ → X₂) (g : G₁),
      hBroken x₀ = f.onState x₀ →
      hBroken (A.act g x₀) ≠ B.act (f.onGroup g) (f.onState x₀) →
      FiberSplit (fun (p : X₁ → X₂) => p x₀)
        (fun p => p (A.act g x₀) = B.act (f.onGroup g) (f.onState x₀))) := by
  refine ⟨fun hPred hAnc hEquiv g => ?_, fun hBroken g hAnc hNeq => ?_⟩
  · exact (hEquiv g x₀).trans ((congrArg (B.act (f.onGroup g)) hAnc).trans (f.equivariant g x₀).symm)
  · exact ⟨f.onState, hBroken, hAnc.symm, f.equivariant g x₀, hNeq⟩

/-- **Compressibility Prior Uncertifiable by Finite Data (`compressibilityPriorUncertifiableByFiniteData`, P1 obstruction, `0` axioms, `验 ⊭`):**
whenever a structured hypothesis class `Structured : (S → Bool) → Prop` actually excludes an
off-sample twin `flipAt u w` (`Structured w ∧ ¬ Structured (flipAt u w)`, `u ∉ seen`), then:
(1) `seen.map w = seen.map (flipAt u w)`;
(2) every sound finite-sample monitor `refutes : List Bool → Bool` MUST green-light `flipAt u w`;
(3) no `obsSeen`-closed certificate is both sound and complete for `Structured`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad]
theorem compressibilityPriorUncertifiableByFiniteData {S : Type u} [DecidableEq S]
    (seen : List S) (u : S) (hUnseen : ¬ u ∈ seen)
    (Structured : (S → Bool) → Prop) {w : S → Bool}
    (hGood : Structured w) (hnFlip : ¬ Structured (flipAt u w)) :
    (seen.map w = seen.map (flipAt u w)) ∧
    (∀ refutes : List Bool → Bool,
      (∀ h : S → Bool, Structured h → refutes (seen.map h) = false) →
      refutes (seen.map (flipAt u w)) = false) ∧
    (∀ cert : (S → Bool) → Prop,
      Closed (fun h₁ h₂ => seen.map h₁ = seen.map h₂) cert →
      ¬ ((∀ h, Structured h → cert h) ∧ (∀ h, cert h → Structured h))) := by
  have hSame : seen.map w = seen.map (flipAt u w) :=
    listMapCongr w (flipAt u w) seen fun x hx =>
      (flipAt_other w (u := u) (x := x) fun hEq => hUnseen (hEq ▸ hx)).symm
  refine ⟨hSame, fun refutes hSound => ?_, fun cert hClosed => ?_⟩
  · exact soundPrefixMonitorPassesBad (fun _ (h : S → Bool) => seen.map h) 0
      hSame hGood refutes hSound
  · exact (agreeRefutesClosedCert (Agree := fun h₁ h₂ => seen.map h₁ = seen.map h₂)
      (PropU := Structured) hSame hGood hnFlip cert hClosed).2.2

/-! ## 2. Horizon 2: Frozen Slow-State Drift Wall vs. Embodied Co-Becoming & Observability Indeterminacy -/

/-- Joint fast-context, slow-parameter, drifting world-regime, and embodied host-reserve state. -/
structure EmbodiedTrackerState where
  fastCtx : Nat
  slowState : Nat
  worldRegime : Nat
  hostReserve : Nat

/-- Mismatch `|(slowState + fastCtx) - worldRegime|`. -/
def predMismatch (s : EmbodiedTrackerState) : Nat :=
  distNat (s.slowState + s.fastCtx) s.worldRegime

/-- Step of a frozen-slow-state system: `slowState` stays constant, fast context updates to `uFast`
(within budget), `worldRegime` shifts by `+1`, and any mismatch `> tol` drains `hostReserve` by `1`. -/
def frozenSlowStep (tol : Nat) (s : EmbodiedTrackerState) (uFast : Nat) :
    EmbodiedTrackerState :=
  let nextM := distNat (s.slowState + uFast) (s.worldRegime + 1)
  match leBool nextM tol with
  | true => ⟨uFast, s.slowState, s.worldRegime + 1, s.hostReserve⟩
  | false => ⟨uFast, s.slowState, s.worldRegime + 1, s.hostReserve - 1⟩

/-- Admissible bounded fast-context process (`uFast ≤ fastCap`) for the frozen system. -/
def frozenSlowProc (fastCap tol : Nat) : Process EmbodiedTrackerState Nat where
  step s uFast t := uFast ≤ fastCap ∧ t = frozenSlowStep tol s uFast

/-- Continually coupled embodied update: adapts `slowState` along live world error so mismatch stays `0`. -/
def embodiedUpdateStep (s : EmbodiedTrackerState) (uFast : Nat) : EmbodiedTrackerState :=
  ⟨uFast, s.worldRegime + 1 - uFast, s.worldRegime + 1, s.hostReserve⟩

/-- Admissible embodied continual co-becoming process (`uFast ≤ fastCap`, `uFast ≤ worldRegime + 1`). -/
def embodiedUpdateProc (fastCap : Nat) : Process EmbodiedTrackerState Nat where
  step s uFast t := uFast ≤ fastCap ∧ uFast ≤ s.worldRegime + 1 ∧ t = embodiedUpdateStep s uFast

/-- Trajectory of `frozenSlowStep` under arbitrary fast-context schedule `sched : Nat → Nat`. -/
def frozenSlowOrbit (tol : Nat) (s₀ : EmbodiedTrackerState) (sched : Nat → Nat) :
    Nat → EmbodiedTrackerState
  | 0 => s₀
  | t + 1 => frozenSlowStep tol (frozenSlowOrbit tol s₀ sched t) (sched t)

private theorem frozenSlowStep_slow_world (tol : Nat) (s : EmbodiedTrackerState) (uFast : Nat) :
    (frozenSlowStep tol s uFast).slowState = s.slowState ∧
    (frozenSlowStep tol s uFast).worldRegime = s.worldRegime + 1 := by
  unfold frozenSlowStep
  dsimp only
  cases leBool (distNat (s.slowState + uFast) (s.worldRegime + 1)) tol with
  | true => exact ⟨rfl, rfl⟩
  | false => exact ⟨rfl, rfl⟩

private theorem frozenSlowOrbit_invariants (tol : Nat) (s₀ : EmbodiedTrackerState)
    (sched : Nat → Nat) :
    ∀ t : Nat,
      (frozenSlowOrbit tol s₀ sched t).slowState = s₀.slowState ∧
      (frozenSlowOrbit tol s₀ sched t).worldRegime = s₀.worldRegime + t
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    have ih := frozenSlowOrbit_invariants tol s₀ sched t
    have hStep := frozenSlowStep_slow_world tol (frozenSlowOrbit tol s₀ sched t) (sched t)
    exact ⟨hStep.1.trans ih.1, hStep.2.trans (congrArg Nat.succ ih.2)⟩

private theorem frozenSlowOrbit_trace (fastCap tol : Nat) (s₀ : EmbodiedTrackerState)
    (sched : Nat → Nat) (hSched : ∀ t, sched t ≤ fastCap) :
    ∀ t : Nat, Reach (frozenSlowProc fastCap tol) s₀ (frozenSlowOrbit tol s₀ sched t)
  | 0 => ⟨[], .nil s₀⟩
  | t + 1 => by
    rcases frozenSlowOrbit_trace fastCap tol s₀ sched hSched t with ⟨as, hTr⟩
    have hStep : (frozenSlowProc fastCap tol).step
        (frozenSlowOrbit tol s₀ sched t) (sched t)
        (frozenSlowOrbit tol s₀ sched (t + 1)) :=
      ⟨hSched t, rfl⟩
    exact ⟨as ++ [sched t], traceAppendIff.mpr ⟨_, hTr, .cons hStep (.nil _)⟩⟩

private theorem frozenSlowOrbit_drain (fastCap tol : Nat) (s₀ : EmbodiedTrackerState)
    (sched : Nat → Nat) (hSched : ∀ t, sched t ≤ fastCap) (t : Nat)
    (hGe : s₀.slowState + fastCap + tol + 1 ≤ t) :
    (frozenSlowOrbit tol s₀ sched (t + 1)).hostReserve =
      (frozenSlowOrbit tol s₀ sched t).hostReserve - 1 := by
  have hInv := frozenSlowOrbit_invariants tol s₀ sched t
  have hSchedLt : s₀.slowState + sched t + tol < s₀.worldRegime + t + 1 := by
    have h1 : s₀.slowState + sched t + tol ≤ s₀.slowState + fastCap + tol :=
      Nat.add_le_add_right (Nat.add_le_add_left (hSched t) _) tol
    have h2 : s₀.slowState + fastCap + tol < t + 1 :=
      Nat.lt_of_lt_of_le hGe (Nat.le_succ t)
    have h3 : t + 1 ≤ s₀.worldRegime + t + 1 :=
      Nat.succ_le_succ (Nat.le_add_left t s₀.worldRegime)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
  have hMismatchGt : tol < distNat
      ((frozenSlowOrbit tol s₀ sched t).slowState + sched t)
      ((frozenSlowOrbit tol s₀ sched t).worldRegime + 1) := by
    rw [hInv.1, hInv.2]
    exact distNat_lt_of_add_lt hSchedLt
  have hFalse : leBool
      (distNat ((frozenSlowOrbit tol s₀ sched t).slowState + sched t)
        ((frozenSlowOrbit tol s₀ sched t).worldRegime + 1))
      tol = false :=
    (leBool_false_iff _ _).mpr hMismatchGt
  show (frozenSlowStep tol (frozenSlowOrbit tol s₀ sched t) (sched t)).hostReserve =
    (frozenSlowOrbit tol s₀ sched t).hostReserve - 1
  unfold frozenSlowStep
  dsimp only
  rw [hFalse]

private theorem postEscDrainZero (fastCap tol : Nat) (s₀ : EmbodiedTrackerState)
    (sched : Nat → Nat) (hSched : ∀ t, sched t ≤ fastCap)
    (tEsc : Nat) (hEsc : s₀.slowState + fastCap + tol + 1 ≤ tEsc) :
    ∀ k t : Nat, tEsc ≤ t →
      (frozenSlowOrbit tol s₀ sched t).hostReserve ≤ k →
      (frozenSlowOrbit tol s₀ sched (t + k)).hostReserve = 0
  | 0, t, _, hLe => Nat.eq_zero_of_le_zero hLe
  | k + 1, t, hGe, hLe => by
    have hIdx : t + (k + 1) = (t + 1) + k := (Nat.add_succ t k).trans (Nat.succ_add t k).symm
    rw [hIdx]
    have hStepEq := frozenSlowOrbit_drain fastCap tol s₀ sched hSched t (Nat.le_trans hEsc hGe)
    have hGeSucc : tEsc ≤ t + 1 := Nat.le_trans hGe (Nat.le_succ t)
    cases hRes : (frozenSlowOrbit tol s₀ sched t).hostReserve with
    | zero =>
      have hNext0 : (frozenSlowOrbit tol s₀ sched (t + 1)).hostReserve = 0 := by
        rw [hStepEq, hRes]
      exact postEscDrainZero fastCap tol s₀ sched hSched tEsc hEsc k (t + 1) hGeSucc
        (hNext0 ▸ Nat.zero_le k)
    | succ m =>
      have hNextEqM : (frozenSlowOrbit tol s₀ sched (t + 1)).hostReserve = m := by
        rw [hStepEq, hRes]
        exact Nat.succ_sub_one m
      have hMLeK : m ≤ k := by
        have hSucc : m + 1 ≤ k + 1 := hRes ▸ hLe
        exact Nat.le_of_succ_le_succ hSucc
      exact postEscDrainZero fastCap tol s₀ sched hSched tEsc hEsc k (t + 1) hGeSucc
        (hNextEqM ▸ hMLeK)

private theorem postZeroStayZero (fastCap tol : Nat) (s₀ : EmbodiedTrackerState)
    (sched : Nat → Nat) (hSched : ∀ t, sched t ≤ fastCap)
    (tEsc : Nat) (hEsc : s₀.slowState + fastCap + tol + 1 ≤ tEsc)
    (t₀ : Nat) (hGe0 : tEsc ≤ t₀) (hAt0 : (frozenSlowOrbit tol s₀ sched t₀).hostReserve = 0) :
    ∀ k : Nat, (frozenSlowOrbit tol s₀ sched (t₀ + k)).hostReserve = 0
  | 0 => hAt0
  | k + 1 => by
    have hIH := postZeroStayZero fastCap tol s₀ sched hSched tEsc hEsc t₀ hGe0 hAt0 k
    have hDrain := frozenSlowOrbit_drain fastCap tol s₀ sched hSched (t₀ + k)
      (Nat.le_trans hEsc (Nat.le_trans hGe0 (Nat.le_add_right t₀ k)))
    have hStep0 : (frozenSlowOrbit tol s₀ sched (t₀ + k + 1)).hostReserve = 0 := by
      rw [hDrain, hIH]
    exact (Nat.add_succ t₀ k).symm ▸ hStep0

private theorem natAddSubOfLe {a b : Nat} (h : a ≤ b) : (b - a) + a = b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.sub_zero, Nat.add_zero]
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b' =>
      rw [Nat.succ_sub_succ, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

/-- **Frozen Slow-State Drift Wall vs. Embodied Continual Co-Becoming (`frozenSlowStateDriftWallVsEmbodiedCoBecoming`, P2 obstruction, `0` axioms):**
refines `Dao.Core.Extensions.ImpermanentBecoming.decoupledProliferationExhaustsHostAndSelf`:
1. For **every** initial state `s₀`, **every** bounded fast-context capacity `fastCap`, **every**
   tolerance `tol`, and **every** bounded fast schedule `sched : Nat → Nat` (`∀ t, sched t ≤ fastCap`,
   even an omniscient bounded fast-context oracle): slow weights remain frozen, post-escape
   host reserve hits `0` at finite step `tDead`, stays `0` forever, and refutes `ViabilityKernel`.
2. Under `embodiedUpdateProc fastCap` (live coupled slow updating), `{s | floor ≤ s.hostReserve ∧ predMismatch s ≤ tol}`
   is `Closed`, yielding an explicit `ViabilityCert`, `ViabilityKernel`, and `Gfp`. -/
@[pillar P2 obstruction, analogous_to Dao.Core.Extensions.ImpermanentBecoming.decoupledProliferationExhaustsHostAndSelf]
theorem frozenSlowStateDriftWallVsEmbodiedCoBecoming
    (fastCap tol floor : Nat) :
    (∀ (s₀ : EmbodiedTrackerState) (sched : Nat → Nat),
      (∀ t : Nat, sched t ≤ fastCap) →
      let tEsc := s₀.slowState + fastCap + tol + 1
      let tDead := tEsc + (frozenSlowOrbit tol s₀ sched tEsc).hostReserve
      (∀ t : Nat, (frozenSlowOrbit tol s₀ sched t).slowState = s₀.slowState) ∧
      ((frozenSlowOrbit tol s₀ sched tDead).hostReserve = 0) ∧
      (∀ k : Nat, (frozenSlowOrbit tol s₀ sched (tDead + k)).hostReserve = 0) ∧
      ¬ ViabilityKernel (frozenSlowProc fastCap tol) (fun s => 1 ≤ s.hostReserve) s₀) ∧
    (let guard := fun s : EmbodiedTrackerState => floor ≤ s.hostReserve ∧ predMismatch s ≤ tol
     Closed (stepRel (embodiedUpdateProc fastCap)) guard ∧
     ViabilityCert (embodiedUpdateProc fastCap) guard guard ∧
     (∀ s₀ : EmbodiedTrackerState, guard s₀ →
       ViabilityKernel (embodiedUpdateProc fastCap) guard s₀ ∧
       Gfp (guardBoxOp (stepRel (embodiedUpdateProc fastCap)) guard) s₀)) := by
  constructor
  · intro s₀ sched hSched tEsc tDead
    have hDead0 : (frozenSlowOrbit tol s₀ sched tDead).hostReserve = 0 :=
      postEscDrainZero fastCap tol s₀ sched hSched tEsc (Nat.le_refl tEsc)
        (frozenSlowOrbit tol s₀ sched tEsc).hostReserve tEsc (Nat.le_refl tEsc) (Nat.le_refl _)
    have hStay0 : ∀ k, (frozenSlowOrbit tol s₀ sched (tDead + k)).hostReserve = 0 :=
      postZeroStayZero fastCap tol s₀ sched hSched tEsc (Nat.le_refl tEsc) tDead
        (Nat.le_add_right tEsc _) hDead0
    have hNotVK : ¬ ViabilityKernel (frozenSlowProc fastCap tol) (fun s => 1 ≤ s.hostReserve) s₀ := by
      intro hVK
      have hReach := frozenSlowOrbit_trace fastCap tol s₀ sched hSched tDead
      have hPos := hVK (frozenSlowOrbit tol s₀ sched tDead) hReach
      change 1 ≤ (frozenSlowOrbit tol s₀ sched tDead).hostReserve at hPos
      rw [hDead0] at hPos
      exact Nat.not_succ_le_zero 0 hPos
    exact ⟨fun t => (frozenSlowOrbit_invariants tol s₀ sched t).1, hDead0, hStay0, hNotVK⟩
  · intro guard
    have hClosed : Closed (stepRel (embodiedUpdateProc fastCap)) guard := by
      intro s hs t ⟨uFast, _, hFastLe, hEq⟩
      subst hEq
      have hSum : (s.worldRegime + 1 - uFast) + uFast = s.worldRegime + 1 :=
        natAddSubOfLe hFastLe
      have hMisZero : predMismatch (embodiedUpdateStep s uFast) = 0 := by
        show distNat ((s.worldRegime + 1 - uFast) + uFast) (s.worldRegime + 1) = 0
        rw [hSum, distNat_self]
      exact ⟨hs.1, hMisZero ▸ Nat.zero_le tol⟩
    have hInv : Invariant (embodiedUpdateProc fastCap) guard :=
      closedIffProcessInvariant.mp hClosed
    have hCert : ViabilityCert (embodiedUpdateProc fastCap) guard guard :=
      ⟨fun _ h => h, hInv⟩
    refine ⟨hClosed, hCert, fun s₀ hs₀ => ?_⟩
    have hVK : ViabilityKernel (embodiedUpdateProc fastCap) guard s₀ :=
      hCert.kernel hs₀
    exact ⟨hVK, (kernelIffGfp.mp hVK)⟩

/-- Concrete `0`-axiom witness on `fastCap = 1, tol = 0, floor = 1`: starting from `⟨0, 0, 0, 2⟩`,
even the optimal fast oracle (`fun t => t % 2` or `fun _ => 1`) exhausts frozen `hostReserve` to `0` at
`tDead = 2 + ...` refuting `ViabilityKernel`, whereas `embodiedUpdateProc 1` stays in `Gfp` forever. -/
theorem embodiedVsFrozenWitness :
    let s₀ : EmbodiedTrackerState := ⟨0, 0, 0, 2⟩
    let sched : Nat → Nat := fun _ => 1
    ((frozenSlowOrbit 0 s₀ sched (2 + (frozenSlowOrbit 0 s₀ sched 2).hostReserve)).hostReserve = 0) ∧
    ¬ ViabilityKernel (frozenSlowProc 1 0) (fun s => 1 ≤ s.hostReserve) s₀ ∧
    Gfp (guardBoxOp (stepRel (embodiedUpdateProc 1))
      (fun s => 1 ≤ s.hostReserve ∧ predMismatch s ≤ 0)) s₀ := by
  intro s₀ sched
  have hMain := frozenSlowStateDriftWallVsEmbodiedCoBecoming 1 0 1
  have hF := hMain.1 s₀ sched (fun _ => Nat.le_refl 1)
  have hE := hMain.2.2.2 s₀ ⟨Nat.succ_le_succ (Nat.zero_le 1), Nat.le_refl 0⟩
  exact ⟨hF.2.1, hF.2.2.2, hE.2⟩

/-- **Third-Person Behavioral Indistinguishability Refutes Internal Certificates (`behavioralIndistinguishabilityRefutesInternalCert`, P1 obstruction, `0` axioms):**
refines `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`:
1. Exact third-person `extObs`-closed certification of `InternalPred` exists **iff** `Closed (fun x y => extObs x = extObs y) InternalPred`.
2. Any pair of behaviorally identical systems `(s₁, s₂)` splitting `InternalPred` creates `FiberSplit extObs InternalPred`,
   refutes every behavioral decoder `IOTrace → Prop`, defeats every `extObs`-closed cert, and defeats
   every `extObs`-invariant functional extractor `extract : Sys → Q` (`extractorBlindspotWall`). -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem behavioralIndistinguishabilityRefutesInternalCert
    {Sys : Type u} {IOTrace : Type v}
    (extObs : Sys → IOTrace) (InternalPred : Sys → Prop) :
    ((∃ cert : Sys → Prop,
        Closed (fun x y => extObs x = extObs y) cert ∧ ∀ s, cert s ↔ InternalPred s) ↔
      Closed (fun x y => extObs x = extObs y) InternalPred) ∧
    (∀ {s₁ s₂ : Sys}, extObs s₁ = extObs s₂ → InternalPred s₁ → ¬ InternalPred s₂ →
      FiberSplit extObs InternalPred ∧
      (¬ ∃ dec : IOTrace → Prop, ∀ s, InternalPred s ↔ dec (extObs s)) ∧
      (∀ cert : Sys → Prop, Closed (fun x y => extObs x = extObs y) cert →
        ((∀ s, cert s → InternalPred s) → ¬ cert s₁) ∧
        ((∀ s, InternalPred s → cert s) → cert s₂) ∧
        ¬ ((∀ s, InternalPred s → cert s) ∧ (∀ s, cert s → InternalPred s))) ∧
      (∀ {Q : Type w} (extract : Sys → Q),
        (∀ x y, extObs x = extObs y → extract x = extract y) →
        extract s₁ = extract s₂ ∧
        ∀ qCert : Q → Prop,
          ¬ ((∀ s, InternalPred s → qCert (extract s)) ∧
             (∀ s, qCert (extract s) → InternalPred s)))) := by
  refine ⟨factorizingCertIffClosed, fun {s₁ s₂} hObsEq hYes hnNo => ?_⟩
  have hSplit : FiberSplit extObs InternalPred := ⟨_, _, hObsEq, hYes, hnNo⟩
  refine ⟨hSplit, fiberSplitRefutesReadsOff hSplit,
    fun cert hC =>
      ⟨fun hSound h1 => hnNo (hSound s₂ (hC s₁ h1 s₂ hObsEq)),
       fun hComp => hC s₁ (hComp s₁ hYes) s₂ hObsEq,
       fun ⟨hComp, hSound⟩ => hnNo (hSound s₂ (hC s₁ (hComp s₁ hYes) s₂ hObsEq))⟩,
    fun extract hInv => ?_⟩
  have hWall := extractorBlindspotWall extract hInv hObsEq hYes hnNo
  exact ⟨hWall.1, fun qCert => (hWall.2 qCert).2.2⟩

/-- **Functional Laws Never Entail Internal Phenomenal Target Without Bridge Postulate (`functionalLawNotEntailsInternalPred`, P1 obstruction, `0` axioms):**
refines `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`: any `ParamIndep` functional law `funcLaw : Func → Internal → Prop`
never entails a non-universal `InternalPred : Internal → Prop` and adds zero bridge strength to any
strictly weaker premise. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.ParamIndep.notEntails]
theorem functionalLawNotEntailsInternalPred
    {Func : Type u} {Internal : Type v}
    {funcLaw : Func → Internal → Prop} (hIndep : ParamIndep funcLaw)
    {InternalPred : Internal → Prop} {f : Func} {p p₀ : Internal}
    (hHolds : funcLaw f p) (hNo : ¬ InternalPred p₀) :
    (funcLaw f p₀ ∧ ¬ InternalPred p₀) ∧
    (¬ ∀ f' p', funcLaw f' p' → InternalPred p') ∧
    ((∀ f' p', funcLaw f' p' → InternalPred p') ↔ ∀ p', InternalPred p') ∧
    (∀ premise : Internal → Prop,
      (∀ p', premise p' → funcLaw f p' → InternalPred p') →
      ¬ ∃ p', premise p' ∧ ¬ InternalPred p') :=
  ⟨⟨hIndep f p p₀ hHolds, hNo⟩,
   hIndep.cannotEntail hHolds hNo,
   hIndep.entailsIffUniversal hHolds,
   fun _ hImp ⟨q, hPrem, hNot⟩ => hNot (hImp q hPrem (hIndep f p q hHolds))⟩

/-- Concrete model-theoretic independence witness pairing behavioral twin indeterminacy, `ParamIndep`
non-entailment, and `Dao.Core.Kernel.Boundaries.independentNecessaryCountermodel` (proving cleanly that
an explicit bridge postulate coupling `Func` and `Internal` restores entailment without dualism). -/
theorem behavioralTwinIndepWitness :
    let extObs : Nat × Bool → Nat := Prod.fst
    let InternalPred : Nat × Bool → Prop := fun p => p.2 = true
    (¬ ∃ dec : Nat → Prop, ∀ s, InternalPred s ↔ dec (extObs s)) ∧
    (∀ extract : Nat × Bool → Nat,
      (∀ x y, extObs x = extObs y → extract x = extract y) →
      ∀ qCert : Nat → Prop,
        ¬ ((∀ s, InternalPred s → qCert (extract s)) ∧
           (∀ s, qCert (extract s) → InternalPred s))) ∧
    (let funcLaw : Nat → Bool → Prop := fun f _ => 1 ≤ f
     ¬ ∀ f v, funcLaw f v → v = true) ∧
    (let bridgeLaw : Unit → Bool → Prop := fun () v => v = true
     bridgeLaw () true ∧ ¬ ((false : Bool) = true) ∧ (∀ d v, bridgeLaw d v → v = true)) := by
  intro extObs InternalPred
  have hTwins := (behavioralIndistinguishabilityRefutesInternalCert extObs InternalPred).2
    (s₁ := (7, true)) (s₂ := (7, false)) rfl rfl (fun h => Bool.noConfusion h)
  have hFuncIndep : ParamIndep (fun (f : Nat) (_ : Bool) => 1 ≤ f) := fun _ _ _ h => h
  have hNoEnt := (functionalLawNotEntailsInternalPred hFuncIndep
    (InternalPred := fun v : Bool => v = true) (f := 7) (p := true) (p₀ := false)
    (Nat.succ_le_succ (Nat.zero_le 6)) (fun h => Bool.noConfusion h)).2.1
  exact ⟨hTwins.2.1, fun extract hInv => (hTwins.2.2.2 extract hInv).2,
    hNoEnt, independentNecessaryCountermodel⟩

/-! ## 3. Horizon 3: Bounded-Depth Feedforward Walls vs. Externalized Symbolic Recurrence -/

/-- Binary-fan-in feedforward DAG indexed strictly by circuit depth `d : Nat`. -/
inductive BoundedFanInDag (Val : Type u) : Nat → Type u where
  | const : Val → BoundedFanInDag Val 0
  | read  : Nat → BoundedFanInDag Val 0
  | skip  : {d : Nat} → BoundedFanInDag Val d → BoundedFanInDag Val (d + 1)
  | gate  : {d : Nat} → (Val → Val → Val) →
            BoundedFanInDag Val d → BoundedFanInDag Val d → BoundedFanInDag Val (d + 1)

/-- Evaluate a depth-`D` DAG on wire assignment `x : Nat → Val`. -/
def evalDag {Val : Type u} : {d : Nat} → BoundedFanInDag Val d → (Nat → Val) → Val
  | _, .const v, _ => v
  | _, .read i, x => x i
  | _, .skip sub, x => evalDag sub x
  | _, .gate op l r, x => op (evalDag l x) (evalDag r x)

/-- List of all input wire indices read anywhere in `c`. -/
def dagReadWires {Val : Type u} : {d : Nat} → BoundedFanInDag Val d → List Nat
  | _, .const _ => []
  | _, .read i => [i]
  | _, .skip sub => dagReadWires sub
  | _, .gate _ l r => dagReadWires l ++ dagReadWires r

/-- Every depth-`D` binary-fan-in DAG reads at most `natPow 2 D` wire occurrences. -/
theorem dagReadWiresLenLe {Val : Type u} :
    ∀ {d : Nat} (c : BoundedFanInDag Val d), (dagReadWires c).length ≤ natPow 2 d
  | _, .const _ => Nat.zero_le 1
  | _, .read _ => Nat.le_refl 1
  | _, .skip sub =>
    have ih := dagReadWiresLenLe sub
    Nat.le_trans ih (by
      show natPow 2 _ ≤ 2 * natPow 2 _
      rw [Nat.two_mul]
      exact Nat.le_add_right _ _)
  | _, .gate _ l r => by
    show (dagReadWires l ++ dagReadWires r).length ≤ 2 * natPow 2 _
    rw [listAppendLength, Nat.two_mul]
    exact Nat.add_le_add (dagReadWiresLenLe l) (dagReadWiresLenLe r)

/-- Evaluation of `c` depends strictly on its read-wire list `dagReadWires c`. -/
theorem evalDagDependsOnlyOnWires {Val : Type u} :
    ∀ {d : Nat} (c : BoundedFanInDag Val d) {x₁ x₂ : Nat → Val},
      (∀ i : Nat, i ∈ dagReadWires c → x₁ i = x₂ i) → evalDag c x₁ = evalDag c x₂
  | _, .const _, _, _, _ => rfl
  | _, .read i, _, _, h => h i (List.mem_cons_self ..)
  | _, .skip sub, _, _, h => evalDagDependsOnlyOnWires sub h
  | _, .gate op l r, _, _, h => by
    have hl := evalDagDependsOnlyOnWires l fun i hi => h i (memAppendLeftH hi)
    have hr := evalDagDependsOnlyOnWires r fun i hi => h i (memAppendRightH (dagReadWires l) hi)
    show op (evalDag l _) (evalDag r _) = op (evalDag l _) (evalDag r _)
    rw [hl, hr]

/-- Sequential `N`-bit XOR parity over wires `0 .. N - 1`. -/
def seqParity (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorB (seqParity x n) (x n)

private theorem seqParity_flip_wire (j : Nat) (x₁ x₂ : Nat → Bool) :
    ∀ n : Nat,
      (∀ i : Nat, i < n → i ≠ j → x₁ i = x₂ i) →
      (x₁ j ≠ x₂ j) →
      (j < n → seqParity x₁ n ≠ seqParity x₂ n) ∧
      (n ≤ j → seqParity x₁ n = seqParity x₂ n)
  | 0, _, _ => ⟨fun h => False.elim (Nat.not_lt_zero j h), fun _ => rfl⟩
  | n + 1, hSame, hDiff => by
    have ih := seqParity_flip_wire j x₁ x₂ n
      (fun i hi => hSame i (Nat.lt_trans hi (Nat.lt_succ_self n))) hDiff
    constructor
    · intro hLt
      cases hDec : Nat.decEq j n with
      | isTrue hEq =>
        subst hEq
        have hEqPrev : seqParity x₁ j = seqParity x₂ j := ih.2 (Nat.le_refl j)
        show xorB (seqParity x₁ j) (x₁ j) ≠ xorB (seqParity x₂ j) (x₂ j)
        rw [hEqPrev]
        intro hX
        apply hDiff
        have hC := congrArg (xorB (seqParity x₂ j)) hX
        rw [xorB_invol, xorB_invol] at hC
        exact hC
      | isFalse hNe =>
        have hLtN : j < n :=
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLt) with
          | .inl h => h
          | .inr hEq => False.elim (hNe hEq)
        have hNeqPrev : seqParity x₁ n ≠ seqParity x₂ n := ih.1 hLtN
        have hSameLast : x₁ n = x₂ n := hSame n (Nat.lt_succ_self n) fun hEq => hNe hEq.symm
        show xorB (seqParity x₁ n) (x₁ n) ≠ xorB (seqParity x₂ n) (x₂ n)
        rw [hSameLast]
        intro hX
        apply hNeqPrev
        have hC := congrArg (fun b => xorB b (x₂ n)) hX
        have hCancel : ∀ a b : Bool, xorB (xorB a b) b = a := fun a b => by
          rw [xorB_assoc]
          cases a <;> cases b <;> rfl
        dsimp only at hC
        rw [hCancel, hCancel] at hC
        exact hC
    · intro hLe
      have hLtJ : n < j := hLe
      have hSamePrev : seqParity x₁ n = seqParity x₂ n := ih.2 (Nat.le_of_lt hLtJ)
      have hSameLast : x₁ n = x₂ n := hSame n (Nat.lt_succ_self n) (Nat.ne_of_lt hLtJ)
      show xorB (seqParity x₁ n) (x₁ n) = xorB (seqParity x₂ n) (x₂ n)
      rw [hSamePrev, hSameLast]

private def singleWire (j i : Nat) : Bool :=
  match Nat.decEq i j with
  | isTrue _ => true
  | isFalse _ => false

private theorem seqParity_all_false : ∀ k : Nat, seqParity (fun _ => false) k = false
  | 0 => rfl
  | k + 1 => by
    show xorB (seqParity (fun _ => false) k) false = false
    rw [seqParity_all_false k]
    rfl

/-- **Bounded-Depth DAG Parity Wall (`boundedDepthDagParityWall`, P1 obstruction, `0` axioms):**
refines `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`: for ANY depth `D`, ANY depth-`D` binary-fan-in
feedforward DAG `c : BoundedFanInDag Bool D`, and ANY input width `N > natPow 2 D`:
(1) `c` leaves at least `N - natPow 2 D ≥ 1` inputs uninspected (`countUncovered`);
(2) flipping the constructively extracted uninspected wire yields `FiberSplit (evalDag c) (fun x => seqParity x N = true)`;
(3) every `(evalDag c)`-closed certificate and every decoder `Bool → Prop` fails on `seqParity · N`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem boundedDepthDagParityWall {D N : Nat} (c : BoundedFanInDag Bool D)
    (hWide : natPow 2 D < N) :
    (N - natPow 2 D ≤ countUncovered N (dagReadWires c)) ∧
    FiberSplit (evalDag c) (fun x => seqParity x N = true) ∧
    (¬ ∃ dec : Bool → Prop, ∀ x : Nat → Bool, (seqParity x N = true) ↔ dec (evalDag c x)) ∧
    (∀ cert : (Nat → Bool) → Prop, Closed (fun x₁ x₂ => evalDag c x₁ = evalDag c x₂) cert →
      ¬ ((∀ x, seqParity x N = true → cert x) ∧ (∀ x, cert x → seqParity x N = true))) := by
  have hLenLt : (dagReadWires c).length < N := Nat.lt_of_le_of_lt (dagReadWiresLenLe c) hWide
  let unc := findUncoveredNat N (dagReadWires c) hLenLt
  let j := unc.1
  have hjLt : j < N := unc.2.1
  have hjNotMem : ¬ j ∈ dagReadWires c := memNat_false_not_mem j (dagReadWires c) unc.2.2
  let xAllFalse : Nat → Bool := fun _ => false
  let xOnlyJ : Nat → Bool := singleWire j
  have hAgreeWires : ∀ i : Nat, i ∈ dagReadWires c → xAllFalse i = xOnlyJ i := by
    intro i hi
    show false = singleWire j i
    unfold singleWire
    cases hDec : Nat.decEq i j with
    | isTrue hEq => exact False.elim (hjNotMem (hEq ▸ hi))
    | isFalse _ => rfl
  have hDagEq : evalDag c xAllFalse = evalDag c xOnlyJ :=
    evalDagDependsOnlyOnWires c hAgreeWires
  have hAgreeOther : ∀ i : Nat, i < N → i ≠ j → xAllFalse i = xOnlyJ i := by
    intro i _ hNe
    show false = singleWire j i
    unfold singleWire
    cases hDec : Nat.decEq i j with
    | isTrue hEq => exact False.elim (hNe hEq)
    | isFalse _ => rfl
  have hFlipJ : xAllFalse j ≠ xOnlyJ j := by
    show false ≠ singleWire j j
    unfold singleWire
    cases hDec : Nat.decEq j j with
    | isFalse hNe => exact False.elim (hNe rfl)
    | isTrue _ => exact fun h => Bool.noConfusion h
  have hParNeq : seqParity xAllFalse N ≠ seqParity xOnlyJ N :=
    (seqParity_flip_wire j xAllFalse xOnlyJ N hAgreeOther hFlipJ).1 hjLt
  have hFalsePar : seqParity xAllFalse N = false := seqParity_all_false N
  have hTruePar : seqParity xOnlyJ N = true := by
    cases hJ : seqParity xOnlyJ N with
    | true => rfl
    | false => exact False.elim (hParNeq (hFalsePar.trans hJ.symm))
  have hSplit : FiberSplit (evalDag c) (fun x => seqParity x N = true) :=
    ⟨xOnlyJ, xAllFalse, hDagEq.symm, hTruePar, fun h => Bool.noConfusion (hFalsePar.symm.trans h)⟩
  refine ⟨missingDimsCountLowerBound (natPow 2 D) N (dagReadWires c) (dagReadWiresLenLe c),
    hSplit, fiberSplitRefutesReadsOff hSplit, fun cert hClosed => ?_⟩
  exact fiberSplitRefutesClosedCert hSplit cert hClosed

/-- Follow pointer function `table : Nat → Nat` for `k` hops from start `s₀`. -/
def followHops (table : Nat → Nat) (s₀ : Nat) : Nat → Nat
  | 0 => s₀
  | k + 1 => table (followHops table s₀ k)

/-- Ordered list of all transitions `table (followHops table s₀ k)` traversed within `k < H` hops. -/
def hopTrace (table : Nat → Nat) (s₀ : Nat) : Nat → List Nat
  | 0 => []
  | H + 1 => table (followHops table s₀ H) :: hopTrace table s₀ H

/-- Pointer table advancing linearly across all indices. -/
def chainGood : Nat → Nat := fun k => k + 1

/-- Adversarial pointer table matching `chainGood` for hops `< H` and jumping to `0` at index `H`. -/
def chainBad (H k : Nat) : Nat :=
  match Nat.decEq k H with
  | isTrue _ => 0
  | isFalse _ => k + 1

private theorem followHops_chainGood (k : Nat) : followHops chainGood 0 k = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    show chainGood (followHops chainGood 0 m) = m + 1
    rw [ih]
    rfl

private theorem followHops_chainBad_le (H : Nat) :
    ∀ k : Nat, k ≤ H → followHops (chainBad H) 0 k = k
  | 0, _ => rfl
  | m + 1, hLe => by
    have hLtH : m < H := hLe
    have ih : followHops (chainBad H) 0 m = m :=
      followHops_chainBad_le H m (Nat.le_of_lt hLtH)
    have hNe : m ≠ H := Nat.ne_of_lt hLtH
    show chainBad H (followHops (chainBad H) 0 m) = m + 1
    rw [ih]
    unfold chainBad
    cases hDec : Nat.decEq m H with
    | isTrue hEq => exact False.elim (hNe hEq)
    | isFalse _ => rfl

private theorem hopTrace_chain_eq (H : Nat) :
    ∀ k : Nat, k ≤ H → hopTrace (chainBad H) 0 k = hopTrace chainGood 0 k
  | 0, _ => rfl
  | m + 1, hLe => by
    have hLtH : m < H := hLe
    have ih := hopTrace_chain_eq H m (Nat.le_of_lt hLtH)
    have hBadM := followHops_chainBad_le H m (Nat.le_of_lt hLtH)
    have hGoodM := followHops_chainGood m
    have hNe : m ≠ H := Nat.ne_of_lt hLtH
    have hEdgeEq : chainBad H (followHops (chainBad H) 0 m) =
        chainGood (followHops chainGood 0 m) := by
      rw [hBadM, hGoodM]
      unfold chainBad chainGood
      cases hDec : Nat.decEq m H with
      | isTrue hEq => exact False.elim (hNe hEq)
      | isFalse _ => rfl
    show chainBad H (followHops (chainBad H) 0 m) :: hopTrace (chainBad H) 0 m =
      chainGood (followHops chainGood 0 m) :: hopTrace chainGood 0 m
    rw [hEdgeEq, ih]

/-- **Bounded-Hop Causal Chain Wall (`boundedHopCausalChainWall`, P1 obstruction, `0` axioms):**
refines `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`: even with **unbounded fan-in** (like
attention / parallel routing), ANY evaluator `obs : (Nat → Nat) → Obs` whose output depends only
on the `H`-hop causal trace `hopTrace table 0 H` collapses `(chainGood, chainBad H)` while splitting
`(H + 1)`-hop reachability `followHops table 0 (H + 1) = H + 1` (refuting every closed cert & decoder). -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem boundedHopCausalChainWall {Obs : Type u} (H : Nat)
    (obs : (Nat → Nat) → Obs)
    (hLocal : ∀ t₁ t₂ : Nat → Nat, hopTrace t₁ 0 H = hopTrace t₂ 0 H → obs t₁ = obs t₂) :
    (obs (chainBad H) = obs chainGood) ∧
    (followHops chainGood 0 (H + 1) = H + 1) ∧
    (followHops (chainBad H) 0 (H + 1) = 0) ∧
    FiberSplit obs (fun t => followHops t 0 (H + 1) = H + 1) ∧
    (¬ ∃ dec : Obs → Prop, ∀ t, (followHops t 0 (H + 1) = H + 1) ↔ dec (obs t)) ∧
    (∀ cert : (Nat → Nat) → Prop, Closed (fun t₁ t₂ => obs t₁ = obs t₂) cert →
      ¬ ((∀ t, followHops t 0 (H + 1) = H + 1 → cert t) ∧
         (∀ t, cert t → followHops t 0 (H + 1) = H + 1))) := by
  have hTraceEq : hopTrace (chainBad H) 0 H = hopTrace chainGood 0 H :=
    hopTrace_chain_eq H H (Nat.le_refl H)
  have hObsEq : obs (chainBad H) = obs chainGood := hLocal (chainBad H) chainGood hTraceEq
  have hGoodAt : followHops chainGood 0 (H + 1) = H + 1 := followHops_chainGood (H + 1)
  have hBadAt : followHops (chainBad H) 0 (H + 1) = 0 := by
    have hAtH := followHops_chainBad_le H H (Nat.le_refl H)
    show chainBad H (followHops (chainBad H) 0 H) = 0
    rw [hAtH]
    unfold chainBad
    cases hDec : Nat.decEq H H with
    | isTrue _ => rfl
    | isFalse hNe => exact False.elim (hNe rfl)
  have hSplit : FiberSplit obs (fun t => followHops t 0 (H + 1) = H + 1) :=
    ⟨chainGood, chainBad H, hObsEq.symm, hGoodAt, fun h => Nat.noConfusion (hBadAt.symm.trans h)⟩
  refine ⟨hObsEq, hGoodAt, hBadAt, hSplit, fiberSplitRefutesReadsOff hSplit, fun cert hClosed => ?_⟩
  exact fiberSplitRefutesClosedCert hSplit cert hClosed

/-- Minimal depth-`1` single-step XOR DAG (`wire 0 ⊕ wire 1`) reused identically at every recurrence step. -/
def oneStepXorDag : BoundedFanInDag Bool 1 :=
  .gate xorB (.read 0) (.read 1)

/-- Autoregressive externalized scratchpad iterating a fixed step-evaluator over tape inputs `x t`. -/
def scratchpadDagRun (stepDag : BoundedFanInDag Bool 1) (init : Bool) (x : Nat → Bool) :
    Nat → Bool
  | 0 => init
  | t + 1 =>
    let prev := scratchpadDagRun stepDag init x t
    evalDag stepDag (fun w => match w with | 0 => prev | _ + 1 => x t)

/-- Autoregressive pointer-chase scratchpad iterating a fixed `1`-hop step over table. -/
def scratchpadHopRun (stepHop : (Nat → Nat) → Nat → Nat) (table : Nat → Nat) (s₀ : Nat) :
    Nat → Nat
  | 0 => s₀
  | t + 1 => stepHop table (scratchpadHopRun stepHop table s₀ t)

/-- General autoregressive scratchpad state machine over fixed transition `stepState : State → Tok → State`. -/
def scratchpadStateRun {State : Type u} {Tok : Type v}
    (stepState : State → Tok → State) (s₀ : State) (toks : Nat → Tok) : Nat → State
  | 0 => s₀
  | t + 1 => stepState (scratchpadStateRun stepState s₀ toks t) (toks t)

/-- Sequential fold specification `foldState δ s₀ toks T`. -/
def foldState {State : Type u} {Tok : Type v}
    (δ : State → Tok → State) (s₀ : State) (toks : Nat → Tok) : Nat → State
  | 0 => s₀
  | t + 1 => δ (foldState δ s₀ toks t) (toks t)

/-- **Externalized Symbolic Scratchpad Lifts Fixed Depth (`externalizedScratchpadLiftsFixedDepth`, P4 construction, `0` axioms):**
1. The fixed depth-`1` DAG `oneStepXorDag` (which fails standalone for every `N ≥ 3` by
   `boundedDepthDagParityWall`) computes `seqParity x N` **exactly for ALL `N : Nat`** when run as an
   autoregressive externalized scratchpad (`scratchpadDagRun`), giving exact `Closed` & `¬ FiberSplit`.
2. Running the `1`-hop step `fun t s => t s` as an externalized scratchpad computes `followHops table s₀ K`
   for **ALL `K : Nat`**, cleanly separating `chainGood` from `chainBad H` at `K = H + 1`.
3. For any `(State, Tok, δ)`, `T` externalized scratchpad turns realize `foldState δ s₀ toks T`. -/
@[pillar P4 construction]
theorem externalizedScratchpadLiftsFixedDepth :
    (∀ (x : Nat → Bool) (N : Nat),
      scratchpadDagRun oneStepXorDag false x N = seqParity x N) ∧
    (∀ N : Nat,
      Closed (fun x₁ x₂ => scratchpadDagRun oneStepXorDag false x₁ N =
        scratchpadDagRun oneStepXorDag false x₂ N) (fun x => seqParity x N = true) ∧
      ¬ FiberSplit (fun x => scratchpadDagRun oneStepXorDag false x N) (fun x => seqParity x N = true)) ∧
    (∀ (table : Nat → Nat) (s₀ K : Nat),
      scratchpadHopRun (fun t s => t s) table s₀ K = followHops table s₀ K) ∧
    (∀ (H : Nat),
      scratchpadHopRun (fun t s => t s) chainGood 0 (H + 1) = H + 1 ∧
      scratchpadHopRun (fun t s => t s) (chainBad H) 0 (H + 1) = 0) ∧
    (∀ {State : Type u} {Tok : Type v} (δ : State → Tok → State) (s₀ : State)
      (toks : Nat → Tok) (T : Nat),
      scratchpadStateRun δ s₀ toks T = foldState δ s₀ toks T) := by
  have hPar : ∀ (x : Nat → Bool) (N : Nat),
      scratchpadDagRun oneStepXorDag false x N = seqParity x N := by
    intro x N
    induction N with
    | zero => rfl
    | succ k ih =>
      show xorB (scratchpadDagRun oneStepXorDag false x k) (x k) = xorB (seqParity x k) (x k)
      rw [ih]
  have hHop : ∀ (table : Nat → Nat) (s₀ K : Nat),
      scratchpadHopRun (fun t s => t s) table s₀ K = followHops table s₀ K := by
    intro table s₀ K
    induction K with
    | zero => rfl
    | succ m ih =>
      show table (scratchpadHopRun (fun t s => t s) table s₀ m) = table (followHops table s₀ m)
      rw [ih]
  refine ⟨hPar, fun N => ⟨?_, ?_⟩, hHop, fun H => ?_, fun δ s₀ toks T => ?_⟩
  · intro x hx y hEq
    have h1 : scratchpadDagRun oneStepXorDag false x N = true := (hPar x N).trans hx
    have h2 : scratchpadDagRun oneStepXorDag false y N = true := hEq ▸ h1
    exact (hPar y N).symm.trans h2
  · intro ⟨x, y, hEq, hx, hny⟩
    have h1 : scratchpadDagRun oneStepXorDag false x N = true := (hPar x N).trans hx
    have h2 : scratchpadDagRun oneStepXorDag false y N = true := (Eq.symm hEq).trans h1
    exact hny ((hPar y N).symm.trans h2)
  · rw [hHop chainGood 0 (H + 1), hHop (chainBad H) 0 (H + 1)]
    have hC := boundedHopCausalChainWall (Obs := Bool) H (fun _ => false) (fun _ _ _ => rfl)
    exact ⟨hC.2.1, hC.2.2.1⟩
  · induction T with
    | zero => rfl
    | succ k ih =>
      show δ (scratchpadStateRun δ s₀ toks k) (toks k) = δ (foldState δ s₀ toks k) (toks k)
      rw [ih]

/-- **Faithful Scratchpad Quotient Criterion (`faithfulScratchpadQuotientIff`, P1 construction, `0` axioms):**
refines `Dao.Core.Kernel.Observation.realizedQuotientExistsIff`: a compressed scratchpad representation
`q : State → ScratchTok` (with representative section `sec`) supports an exact single-step externalized
update rule `reduced : ScratchTok → Tok → ScratchTok` **if and only if** `q` has zero one-step
transition splits (`∀ s t, q s = q t → ∀ tok, q (next s tok) = q (next t tok)`). -/
@[pillar P1 construction, refines Dao.Core.Kernel.Observation.realizedQuotientExistsIff]
theorem faithfulScratchpadQuotientIff {State : Type u} {ScratchTok : Type v} {Tok : Type w}
    (next : State → Tok → State) (q : State → ScratchTok) (sectionMap : ScratchTok → State)
    (hBack : ∀ k, q (sectionMap k) = k) :
    (∃ reduced : ScratchTok → Tok → ScratchTok, ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  realizedQuotientExistsIff next q sectionMap hBack

/-- **Lossy/Unfaithful Scratchpad Refutes Recurrence (`lossyScratchpadRefutesRecurrence`, P1 obstruction, `0` axioms):**
whenever a compressed scratchpad `q` conflates two states `(s₁, s₂)` whose next-step quotients under
token `a` diverge (`q (next s₁ a) ≠ q (next s₂ a)`), `FiberSplit q` holds and no `q`-factored
scratchpad recurrence rule exists. -/
theorem lossyScratchpadRefutesRecurrence {State : Type u} {ScratchTok : Type v} {Tok : Type w}
    (next : State → Tok → State) (q : State → ScratchTok) {s₁ s₂ : State} {a : Tok}
    (hMerge : q s₁ = q s₂) (hSplitNext : q (next s₁ a) ≠ q (next s₂ a)) :
    (¬ ∃ reduced : ScratchTok → Tok → ScratchTok, ∀ s tok, q (next s tok) = reduced (q s) tok) ∧
    FiberSplit q (fun s => q (next s a) = q (next s₁ a)) :=
  ⟨fun ⟨reduced, hComm⟩ =>
     hSplitNext ((hComm s₁ a).trans ((congrArg (fun k => reduced k a) hMerge).trans (hComm s₂ a).symm)),
   ⟨s₁, s₂, hMerge, rfl, fun h => hSplitNext h.symm⟩⟩

/-! ## 4. Permanent Firewalls (`验 ⊭` & `独 ⊭`) -/

/-- **Finite Adaptive History Never Certifies Eternity (`finiteAdaptiveHistoryNeverCertifies`, P1 obstruction, `0` axioms, `验 ⊭`):**
instantiates `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad]
theorem finiteAdaptiveHistoryNeverCertifies {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {HealthySys : Tr → Prop}
    {tGood tDriftLater : Tr}
    (hSamePrefix : prefixOf T tGood = prefixOf T tDriftLater)
    (hGood : HealthySys tGood)
    (monitorFlags : Q → Bool)
    (hSound : ∀ t, HealthySys t → monitorFlags (prefixOf T t) = false) :
    monitorFlags (prefixOf T tDriftLater) = false :=
  soundPrefixMonitorPassesBad prefixOf T hSamePrefix hGood monitorFlags hSound

/-- **Adaptive Architecture Does Not Entail Normative Way (`adaptiveArchitectureNotEntailsNormativeWay`, P1 obstruction, `0` axioms, `独 ⊭`):**
instantiates `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.ParamIndep.notEntails]
theorem adaptiveArchitectureNotEntailsNormativeWay {D : Type u} {V : Type v}
    {law : D → V → Prop} (ind : ParamIndep law)
    {WayTarget : V → Prop}
    (hEntails : ∀ d v, law d v → WayTarget v)
    {v₀ : V} (hFails : ¬ WayTarget v₀) {d : D} {v : V} :
    ¬ law d v :=
  ind.notEntails hEntails hFails

end Dao.Core.Extensions.AdaptiveHorizons
