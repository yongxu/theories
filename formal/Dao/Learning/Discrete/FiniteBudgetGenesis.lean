import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Continuation
import Dao.Core.Structure.EncounterSediment
import Dao.Learning.Discrete.OpenCompositionalGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Finite-Budget Compositional Genesis Accounting

Extends open compositional encounter accounting (`OpenCompositionalGenesis`) from the
infinite-capacity support-entry regime to finite-budget triage, localization, depth-2
stepping-stone survival, and the normative boundary on hard floors and slack capacity.

**Main theorem.** `associatorContrapositive`: whenever `(s₁, s₂)` are indistinguishable at stage
`n` and a newly composed partner `meet a b` from `a, b` at stage `n` separates them, at least one
of `s₁` or `s₂` violates associativity on `(a, b)` under `obs`. The 3-state witness
`associatorNotSufficientWitness` shows the converse fails: both `s₁` and `s₂` can violate
associativity on `(a, b)` while remaining unseparated on `obs`.

**Main theorem.** `triageBeatsBlindIff`: in pure `Nat` cross-multiplication (no floats, no
truncating subtraction on the cost difference), two-stage screening beats blind search if and only
if the screening overhead plus false-positive live cost stays below the true-positive live cost
saved on the `M - r` non-useful pairs. `singleBitBufferCeiling` bounds the gain by a factor of
at most 2 whenever `tp ≤ 2 * fp`, and `spuriousFloodWorseThanBlind` shows positive screening cost
with `tp ≤ fp` is strictly worse than blind search.

**Main theorem.** `offConflictBlindspotZeroHit`: while restricting search to a conflict subset
strictly reduces quadratic pair count (`conflictSubspaceCompression`), a concrete 5-state witness
shows the unique separating composition can lie entirely outside the conflict subset, yielding
0 hits under localized search while a hybrid search retains the hit.

**Main theorem.** `strictFilterEvictsDepthTwoSteppingStone`: on a staged encounter algebra where
`(s₁, s₂)` stay indistinguishable through stage 1 yet split at depth 2 via `meet u₁ c`, any
support-preserving filter that drops non-seed stage-1 partners without immediate `(s₁, s₂)`
separation traps stage 2 in `FiberSplit`. Two constructive exits restore reachability:
`exaptationCrossConflictSavesSteppingStone` (retaining partners that resolve an auxiliary active
conflict) and `nonMaximizingSlackPreservesSteppingStone` (retaining neutral variants inside a
hard floor). All three are instantiated on the 7-state algebra `Step7`.

**Main theorem.** `finiteBudgetGenesisNormativeBoundary`: connects policy-independent dynamics
laws to `ParamIndep`, proving that descriptive dynamics and filtering alone cannot entail which
hard floor or slack capacity ought to be adopted.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources (exogenous inputs):** non-associative encounter algebra `meet`, seed predicate `G₀`,
  readout `obs`, screening parameters `(M, r, c1, c2, tp, fp, D)`, conflict subset / auxiliary
  conflict list, `hardFloor` predicate, and normative target `Ought`.
- **Transformation:** stage-by-stage pairwise composition `meet a b`, exact `Nat`
  cross-multiplied budget accounting for two-stage triage, conflict-subspace vs. hybrid pair
  enumeration, and stage-1 filtering before stage-2 composition.
- **Costs and honest scope:**
  - The triage theorems are exact `Nat` algebraic identities/inequalities over fixed exogenous
    rates `(tp, fp, D)`; they do not learn or estimate `(tp, fp)` online.
  - `offConflictBlindspotZeroHit` and `depthTwoSteppingStoneWitness` are finite witnesses proving
    possibility and sharpness, not empirical frequency claims.
  - `nonMaximizingSlackPreservesSteppingStone` takes `hardFloor` and slack retention as explicit
    inputs; `finiteBudgetGenesisNormativeBoundary` records that choosing them is an evaluative
    commitment rather than a dynamical theorem.
  - Does not cover continuous optimization, finite-sample estimation error, or empirical claims
    about unprompted concept genesis.
-/

namespace Dao.Learning.Discrete.FiniteBudgetGenesis

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Continuation
open Dao.Core.Structure.EncounterSediment
open Dao.Learning.Discrete.OpenCompositionalGenesis

universe u v w

/-! ## 1. Associator Contrapositive and Sharpness Witness -/

/-- If `s₁` and `s₂` are stage-`n` indistinguishable, `a` and `b` lie in stage `n`, and the
composed partner `meet a b` separates `s₁` from `s₂` under `partnerReadout`, then at least one of
`s₁` or `s₂` breaks associativity with `(a, b)` under `obs`. -/
theorem associatorContrapositive {U : Type u} {O : Type v} [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) (n : Nat)
    {s₁ s₂ a b : U}
    (hSame : StageSame meet obs G₀ n s₁ s₂)
    (ha : Gen meet G₀ n a) (hb : Gen meet G₀ n b)
    (hSep : partnerReadout meet obs (meet a b) s₁ ≠ partnerReadout meet obs (meet a b) s₂) :
    obs (meet (meet s₁ a) b) ≠ obs (meet s₁ (meet a b)) ∨
    obs (meet (meet s₂ a) b) ≠ obs (meet s₂ (meet a b)) := by
  have hStepA : StageSame meet obs G₀ n (meet s₁ a) (meet s₂ a) :=
    sameStep hSame (.inl ⟨a, ha⟩)
  have hStepB : StageSame meet obs G₀ n (meet (meet s₁ a) b) (meet (meet s₂ a) b) :=
    sameStep hStepA (.inl ⟨b, hb⟩)
  have hEqLeft : obs (meet (meet s₁ a) b) = obs (meet (meet s₂ a) b) :=
    ((sameNow hStepB (obs (meet (meet s₁ a) b))).mp rfl).symm
  cases decEq (obs (meet (meet s₁ a) b)) (obs (meet s₁ (meet a b))) with
  | isFalse hNe1 => exact Or.inl hNe1
  | isTrue hEq1 =>
    cases decEq (obs (meet (meet s₂ a) b)) (obs (meet s₂ (meet a b))) with
    | isFalse hNe2 => exact Or.inr hNe2
    | isTrue hEq2 =>
      exact False.elim (hSep (hEq1.symm.trans (hEqLeft.trans hEq2)))

/-- Minimal 3-element carrier showing associator failure is not sufficient for separation. -/
inductive AssocSharp3 where
  | s1
  | s2
  | hi
  deriving DecidableEq

def assocSharpMeet : AssocSharp3 → AssocSharp3 → AssocSharp3
  | .s1, .s1 => .hi
  | .s2, .s1 => .hi
  | .s1, .s2 => .hi
  | .hi, .s1 => .hi
  | _,   _   => .s1

def assocSharpObs : AssocSharp3 → Bool
  | .hi => true
  | _   => false

def assocSharpSeed (x : AssocSharp3) : Prop := x = .s1

private theorem assocSharpStage0Same :
    StageSame assocSharpMeet assocSharpObs assocSharpSeed 0 .s1 .s2 := by
  refine sameOfClosed
    (fun (x y : AssocSharp3) => x = y ∨ (x = .s1 ∧ y = .s2) ∨ (x = .s2 ∧ y = .s1))
    ?_ ?_ .s1 .s2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
  · intro x y h act
    rcases act with ⟨u, hu⟩ | ⟨u, hu⟩
    · cases hu
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
    · cases hu
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl

/-- Sharpness counterexample: both `.s1` and `.s2` violate associativity on `(.s1, .s1)` under
`assocSharpObs`, yet remain indistinguishable at stage 0 and unseparated by
`assocSharpMeet .s1 .s1 = .hi`. -/
theorem associatorNotSufficientWitness :
    StageSame assocSharpMeet assocSharpObs assocSharpSeed 0 .s1 .s2 ∧
    Gen assocSharpMeet assocSharpSeed 0 .s1 ∧
    assocSharpObs (assocSharpMeet (assocSharpMeet .s1 .s1) .s1) ≠
      assocSharpObs (assocSharpMeet .s1 (assocSharpMeet .s1 .s1)) ∧
    assocSharpObs (assocSharpMeet (assocSharpMeet .s2 .s1) .s1) ≠
      assocSharpObs (assocSharpMeet .s2 (assocSharpMeet .s1 .s1)) ∧
    partnerReadout assocSharpMeet assocSharpObs (assocSharpMeet .s1 .s1) .s1 =
      partnerReadout assocSharpMeet assocSharpObs (assocSharpMeet .s1 .s1) .s2 :=
  ⟨assocSharpStage0Same, rfl, Bool.noConfusion, Bool.noConfusion, rfl⟩

/-! ## 2. Finite-Budget Two-Stage Conflict-Buffer Triage (`Nat` Cross-Multiplication) -/

private theorem triageCostExpand (M r c1 c2 tp fp D : Nat) (hrLeM : r ≤ M) :
    (c1 * M * D + (r * tp + (M - r) * fp) * c2 =
      r * tp * c2 + (c1 * M * D + (M - r) * fp * c2)) ∧
    (M * tp * c2 = r * tp * c2 + (M - r) * tp * c2) := by
  have hM : M = r + (M - r) := (addSubOfLe hrLeM).symm
  constructor
  · rw [addMulSplit (r * tp) ((M - r) * fp) c2]
    rw [Nat.add_comm (r * tp * c2) ((M - r) * fp * c2)]
    rw [← Nat.add_assoc (c1 * M * D) ((M - r) * fp * c2) (r * tp * c2)]
    exact Nat.add_comm (c1 * M * D + (M - r) * fp * c2) (r * tp * c2)
  · conv => lhs; rw [hM]
    rw [addMulSplit r (M - r) tp, addMulSplit (r * tp) ((M - r) * tp) c2]

/-- Exact `Nat` cross-multiplied threshold for when two-stage triage strictly beats blind search,
with zero floats and zero truncating subtraction on the cost inequality. -/
theorem triageBeatsBlindIff {M r c1 c2 tp fp D : Nat}
    (_hM : 0 < M) (_hrPos : 0 < r) (hrLeM : r ≤ M)
    (_hc2 : 0 < c2) (_hD : 0 < D) (_htp : tp ≤ D) (_hfp : fp ≤ D) :
    c1 * M * D + (r * tp + (M - r) * fp) * c2 < M * tp * c2 ↔
    c1 * M * D + (M - r) * fp * c2 < (M - r) * tp * c2 := by
  have ⟨hL, hR⟩ := triageCostExpand M r c1 c2 tp fp D hrLeM
  rw [hL, hR]
  exact addLtAddLeftIff

/-- Balanced 1-pair conflict-buffer ceiling: whenever `tp ≤ 2 * fp`, blind cost is at most twice
triage cost (and strictly less whenever screening overhead or true-positive live cost is positive). -/
theorem singleBitBufferCeiling {M r c1 c2 tp fp D : Nat}
    (hrLeM : r ≤ M) (hRatio : tp ≤ 2 * fp) :
    M * tp * c2 ≤ 2 * (c1 * M * D + (r * tp + (M - r) * fp) * c2) ∧
    (0 < c1 * M * D + r * tp * c2 →
      M * tp * c2 < 2 * (c1 * M * D + (r * tp + (M - r) * fp) * c2)) := by
  have ⟨hL, hR⟩ := triageCostExpand M r c1 c2 tp fp D hrLeM
  have hFpStep : (M - r) * tp * c2 ≤ (M - r) * (2 * fp) * c2 :=
    Nat.mul_le_mul_right c2 (Nat.mul_le_mul_left (M - r) hRatio)
  have hFpEq : 2 * ((M - r) * fp * c2) = (M - r) * (2 * fp) * c2 := by
    calc 2 * ((M - r) * fp * c2)
        = (2 * ((M - r) * fp)) * c2 := (mulAssocNat 2 ((M - r) * fp) c2).symm
      _ = ((M - r) * (2 * fp)) * c2 := by
          congr 1
          exact mulTurn 2 (M - r) fp
  have hTriageEq : 2 * (c1 * M * D + (r * tp + (M - r) * fp) * c2) =
      2 * (c1 * M * D + r * tp * c2) + (M - r) * (2 * fp) * c2 := by
    rw [hL]
    have hShuffle : r * tp * c2 + (c1 * M * D + (M - r) * fp * c2) =
        (c1 * M * D + r * tp * c2) + (M - r) * fp * c2 := by
      rw [← Nat.add_assoc (r * tp * c2) (c1 * M * D) ((M - r) * fp * c2)]
      rw [Nat.add_comm (r * tp * c2) (c1 * M * D)]
    rw [hShuffle, Nat.mul_add, hFpEq]
  have hBaseLe : r * tp * c2 ≤ c1 * M * D + r * tp * c2 := Nat.le_add_left _ _
  have hTwoLe : r * tp * c2 ≤ 2 * (c1 * M * D + r * tp * c2) := by
    rw [Nat.two_mul]
    exact Nat.le_trans hBaseLe (Nat.le_add_right _ _)
  rw [hR, hTriageEq]
  refine ⟨Nat.add_le_add hTwoLe hFpStep, fun hPos => ?_⟩
  have hTwoLt : r * tp * c2 < 2 * (c1 * M * D + r * tp * c2) := by
    rw [Nat.two_mul]
    exact Nat.lt_of_le_of_lt hBaseLe (Nat.lt_add_of_pos_right hPos)
  exact Nat.add_lt_add_of_lt_of_le hTwoLt hFpStep

/-- Whenever `tp ≤ fp` and screening cost `c1 > 0` (with `M > 0`, `D > 0`), two-stage triage is
strictly worse than blind search. -/
theorem spuriousFloodWorseThanBlind {M r c1 c2 tp fp D : Nat}
    (hM : 0 < M) (hc1 : 0 < c1) (hD : 0 < D) (hFlood : tp ≤ fp) :
    M * tp * c2 < c1 * M * D + (r * tp + (M - r) * fp) * c2 := by
  have hOverPos : 0 < c1 * M * D := Nat.mul_pos (Nat.mul_pos hc1 hM) hD
  have hPairsLe : M * tp ≤ r * tp + (M - r) * fp := by
    cases Nat.le_total r M with
    | inl hrLeM =>
      have hSplit : M * tp = r * tp + (M - r) * tp := by
        conv => lhs; rw [(addSubOfLe hrLeM).symm]
        exact addMulSplit r (M - r) tp
      rw [hSplit]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left (M - r) hFlood) (r * tp)
    | inr hMLeR =>
      exact Nat.le_trans (Nat.mul_le_mul_right tp hMLeR) (Nat.le_add_right (r * tp) _)
  have hLiveLe : M * tp * c2 ≤ (r * tp + (M - r) * fp) * c2 :=
    Nat.mul_le_mul_right c2 hPairsLe
  exact Nat.lt_of_le_of_lt hLiveLe (Nat.lt_add_of_pos_left hOverPos)

/-- Non-vacuity witness showing triage strictly beats blind search when screening is selective. -/
theorem triageBeatsBlindWitness :
    (1 * 10 * 10 + (2 * 8 + (10 - 2) * 0) * 10 < 10 * 8 * 10) ∧
    (1 * 10 * 10 + (10 - 2) * 0 * 10 < (10 - 2) * 8 * 10) := by
  have h := triageBeatsBlindIff (M := 10) (r := 2) (c1 := 1) (c2 := 10) (tp := 8) (fp := 0) (D := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRhs : 1 * 10 * 10 + (10 - 2) * 0 * 10 < (10 - 2) * 8 * 10 := by decide
  exact ⟨h.mpr hRhs, hRhs⟩

/-! ## 3. Conflict-Subspace Localization vs. Off-Conflict Blindspot -/

/-- Restricting pairwise search from `m` elements to `k < m` elements strictly reduces search size. -/
theorem conflictSubspaceCompression {k m : Nat} (hLt : k < m) : k * k < m * m :=
  Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left k (Nat.le_of_lt hLt))
    (Nat.mul_lt_mul_of_pos_right hLt (Nat.lt_of_le_of_lt (Nat.zero_le k) hLt))

/-- Count pairs `(a, b) ∈ xs × ys` whose composed partner `meet a b` separates `(s₁, s₂)`. -/
def countSeparatingPairs {U : Type u} {O : Type v} [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (s₁ s₂ : U) (pairs : List (U × U)) : Nat :=
  pairs.foldr
    (fun p acc =>
      match decEq (partnerReadout meet obs (meet p.1 p.2) s₁)
                  (partnerReadout meet obs (meet p.1 p.2) s₂) with
      | .isTrue _ => acc
      | .isFalse _ => acc + 1)
    0

/-- Cartesian product list `xs × ys`. -/
def pairProduct {U : Type u} (xs ys : List U) : List (U × U) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

/-- Concrete 5-element carrier for the off-conflict blindspot witness. -/
inductive Loc5 where
  | s1
  | s2
  | sep
  | ext
  | hit
  deriving DecidableEq

def locMeet : Loc5 → Loc5 → Loc5
  | .ext, .ext => .sep
  | .s1,  .sep => .hit
  | _,    _    => .s1

def locObs : Loc5 → Bool
  | .hit => true
  | _    => false

def locSeed (x : Loc5) : Prop := x = .s1 ∨ x = .s2

/-- Concrete finite witness where the conflict pair `S = [.s1, .s2]` is strictly smaller than
`all = [.s1, .s2, .sep, .ext, .hit]` (so `|S|² < |all|²`), yet the unique separating composition
`locMeet .ext .ext = .sep` lies entirely outside `S`: `S × S`-localized search scores `0` hits
while a hybrid `(S × S) ++ blind` preserves the hit. -/
theorem offConflictBlindspotZeroHit :
    let S : List Loc5 := [.s1, .s2]
    let all : List Loc5 := [.s1, .s2, .sep, .ext, .hit]
    let blind : List (Loc5 × Loc5) := [(.ext, .ext)]
    (S.length * S.length < all.length * all.length) ∧
    (StageSame locMeet locObs locSeed 0 .s1 .s2) ∧
    (∀ a b : Loc5,
      partnerReadout locMeet locObs (locMeet a b) .s1 ≠
        partnerReadout locMeet locObs (locMeet a b) .s2 ↔
      (a = .ext ∧ b = .ext)) ∧
    (.ext ∉ S) ∧
    (countSeparatingPairs locMeet locObs .s1 .s2 (pairProduct S S) = 0) ∧
    (0 < countSeparatingPairs locMeet locObs .s1 .s2 (pairProduct S S ++ blind)) := by
  intro S all blind
  refine ⟨conflictSubspaceCompression (k := S.length) (m := all.length) (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · refine sameOfClosed
      (fun (x y : Loc5) => x = y ∨ (x = .s1 ∧ y = .s2) ∨ (x = .s2 ∧ y = .s1))
      ?_ ?_ .s1 .s2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · intro x y h
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro _; exact Iff.rfl
      · intro _; exact Iff.rfl
      · intro _; exact Iff.rfl
    · intro x y h act
      rcases act with ⟨u, hu⟩ | ⟨u, hu⟩
      · rcases hu with rfl | rfl <;>
          rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
      · rcases hu with rfl | rfl <;>
          rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
  · intro a b
    exact ⟨fun hNe => by
        cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact False.elim (hNe rfl),
      fun ⟨ha, hb⟩ => by cases ha; cases hb; exact Bool.noConfusion⟩
  · intro hMem
    dsimp only [S] at hMem
    cases hMem with
    | tail _ h => cases h with | tail _ h' => nomatch h'
  · rfl
  · exact Nat.succ_pos 0

/-! ## 4. Depth-2 Stepping-Stone Extinction Wall and Two Constructive Exits -/

/-- Exact stage-2 compositional step: produces no element outside `Gen 1` unless formed by two
surviving (`0 < pop`) stage-1 variants, and deposits positive count on every newly formed active
pair `meet a b`. -/
def StageTwoExactCompose {U : Type u} (meet : U → U → U) (G₀ : U → Prop)
    (compose : (U → Nat) → (U → Nat)) : Prop :=
  (∀ pop u, ¬ Gen meet G₀ 1 u →
    (∀ a b, Gen meet G₀ 1 a → Gen meet G₀ 1 b → meet a b = u → pop a = 0 ∨ pop b = 0) →
    compose pop u = 0) ∧
  (∀ pop a b, Gen meet G₀ 1 a → Gen meet G₀ 1 b → 0 < pop a → 0 < pop b →
    0 < compose pop (meet a b))

/-- Minimal 7-element non-associative algebra separating a depth-2 target conflict `(.s1, .s2)`
while offering an auxiliary shallower conflict `(.aux, .s1)` separated at depth 1. -/
inductive Step7 where
  | c
  | u1
  | u2
  | s1
  | s2
  | aux
  | hit
  deriving DecidableEq

def stepMeet : Step7 → Step7 → Step7
  | .c,   .c   => .u1
  | .u1,  .c   => .u2
  | .s1,  .u2  => .hit
  | .aux, .u1  => .hit
  | _,    _    => .c

def stepObs : Step7 → Bool
  | .hit => true
  | _    => false

def stepSeed (x : Step7) : Prop := x = .c

private theorem stepGen1Classify {u : Step7} (hu : Gen stepMeet stepSeed 1 u) :
    u = .c ∨ u = .u1 := by
  rcases hu with h0 | ⟨a, b, ha, hb, heq⟩
  · exact Or.inl h0
  · cases ha; cases hb; exact Or.inr heq

private theorem stepStage1Same :
    StageSame stepMeet stepObs stepSeed 1 .s1 .s2 := by
  refine sameOfClosed
    (fun (x y : Step7) => x = y ∨ (x = .s1 ∧ y = .s2) ∨ (x = .s2 ∧ y = .s1))
    ?_ ?_ .s1 .s2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
  · intro x y h act
    rcases act with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases stepGen1Classify hu with rfl | rfl <;>
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
    · rcases stepGen1Classify hu with rfl | rfl <;>
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl

private theorem stepAuxStage0Same :
    StageSame stepMeet stepObs stepSeed 0 .aux .s1 := by
  refine sameOfClosed
    (fun (x y : Step7) => x = y ∨ (x = .aux ∧ y = .s1) ∨ (x = .s1 ∧ y = .aux))
    ?_ ?_ .aux .s1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
  · intro x y h act
    rcases act with ⟨u, hu⟩ | ⟨u, hu⟩
    · cases hu
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
    · cases hu
      rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl

/-- Depth-2 stepping-stone witness on `Step7`: `(.s1, .s2)` stays indistinguishable through both
stage 0 and stage 1, yet depth-2 partner `.u2 = stepMeet .u1 .c` (with `.u1 ∈ Gen 1`, `.c ∈ Gen 0`)
separates it. Meanwhile, `.u1` already separates the shallower conflict `(.aux, .s1)`. -/
theorem depthTwoSteppingStoneWitness :
    StageSame stepMeet stepObs stepSeed 0 .s1 .s2 ∧
    StageSame stepMeet stepObs stepSeed 1 .s1 .s2 ∧
    Gen stepMeet stepSeed 1 .u1 ∧
    Gen stepMeet stepSeed 0 .c ∧
    Gen stepMeet stepSeed 2 .u2 ∧
    partnerReadout stepMeet stepObs .u2 .s1 ≠ partnerReadout stepMeet stepObs .u2 .s2 ∧
    StageSame stepMeet stepObs stepSeed 0 .aux .s1 ∧
    partnerReadout stepMeet stepObs .u1 .aux ≠ partnerReadout stepMeet stepObs .u1 .s1 ∧
    stepObs (stepMeet (stepMeet .s1 .u1) .c) ≠ stepObs (stepMeet .s1 (stepMeet .u1 .c)) :=
  have hU1 : Gen stepMeet stepSeed 1 .u1 := Or.inr ⟨.c, .c, rfl, rfl, rfl⟩
  have hU2 : Gen stepMeet stepSeed 2 .u2 := Or.inr ⟨.u1, .c, hU1, Or.inl rfl, rfl⟩
  ⟨stageSameAntitone stepMeet stepObs stepSeed 0 stepStage1Same,
   stepStage1Same, hU1, rfl, hU2, Bool.noConfusion, stepAuxStage0Same,
   Bool.noConfusion, Bool.noConfusion⟩

/-- **Depth-2 Stepping-Stone Extinction Wall:** when `(s₁, s₂)` stay indistinguishable through stage
1, any support-preserving stage-1 filter that zeroes out every non-seed partner lacking immediate
`(s₁, s₂)` separation evicts `u₁`, prevents any exact stage-2 composition from creating variants
outside `Gen 1`, and leaves every subsequent support-preserving run trapped in `FiberSplit`. -/
theorem strictFilterEvictsDepthTwoSteppingStone {U : Type u} {O : Type v} [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) [hSeedDec : ∀ u, Decidable (G₀ u)]
    (Novel : U → Prop) {s₁ s₂ u₁ : U}
    (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hStage1 : StageSame meet obs G₀ 1 s₁ s₂)
    (hU1Gen : Gen meet G₀ 1 u₁) (hU1NotSeed : ¬ G₀ u₁)
    (pop₁ : U → Nat)
    (filter : (U → Nat) → (U → Nat))
    (hFiltPres : SupportPreserving filter)
    (hFiltDrop : ∀ pop u, ¬ G₀ u →
      partnerReadout meet obs u s₁ = partnerReadout meet obs u s₂ → filter pop u = 0)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose)
    (sels : List ((U → Nat) → (U → Nat)))
    (hSelsPres : ∀ sel, sel ∈ sels → SupportPreserving sel) :
    filter pop₁ u₁ = 0 ∧
    (∀ u, ¬ Gen meet G₀ 1 u → compose (filter pop₁) u = 0) ∧
    (∀ u, 0 < selRun sels (compose (filter pop₁)) u →
      partnerReadout meet obs u s₁ = partnerReadout meet obs u s₂ ∧
      FiberSplit (partnerReadout meet obs u) Novel ∧
      ¬ ∃ d : O → Prop, ∀ s, Novel s ↔ d (partnerReadout meet obs u s)) := by
  have hAgree1 : ∀ u, Gen meet G₀ 1 u →
      partnerReadout meet obs u s₁ = partnerReadout meet obs u s₂ := fun u hu =>
    ((sameNow (sameStep hStage1 (.inl ⟨u, hu⟩)) (obs (meet s₁ u))).mp rfl).symm
  have hEvictU1 : filter pop₁ u₁ = 0 := hFiltDrop pop₁ u₁ hU1NotSeed (hAgree1 u₁ hU1Gen)
  have hZeroOutside1 : ∀ u, ¬ Gen meet G₀ 1 u → compose (filter pop₁) u = 0 := by
    intro u hNot1
    refine hComp.1 (filter pop₁) u hNot1 (fun a b ha hb hEq => ?_)
    cases decEq (filter pop₁ a) 0 with
    | isTrue h0 => exact Or.inl h0
    | isFalse hNeA =>
      cases decEq (filter pop₁ b) 0 with
      | isTrue h0 => exact Or.inr h0
      | isFalse hNeB =>
        have hSeedA : G₀ a := by
          cases decEq (partnerReadout meet obs a s₁) (partnerReadout meet obs a s₂) with
          | isTrue hEqA =>
            match hSeedDec a with
            | .isTrue hG => exact hG
            | .isFalse hNotG => exact False.elim (hNeA (hFiltDrop pop₁ a hNotG hEqA))
          | isFalse hNe => exact False.elim (hNe (hAgree1 a ha))
        have hSeedB : G₀ b := by
          cases decEq (partnerReadout meet obs b s₁) (partnerReadout meet obs b s₂) with
          | isTrue hEqB =>
            match hSeedDec b with
            | .isTrue hG => exact hG
            | .isFalse hNotG => exact False.elim (hNeB (hFiltDrop pop₁ b hNotG hEqB))
          | isFalse hNe => exact False.elim (hNe (hAgree1 b hb))
        exact False.elim (hNot1 (Or.inr ⟨a, b, hSeedA, hSeedB, hEq.symm⟩))
  have _ := hFiltPres pop₁
  have hNo := noOriginOutsideStageSupport meet obs G₀ 1 Novel hN₁ hN₂ hStage1
    sels hSelsPres (compose (filter pop₁)) hZeroOutside1
  exact ⟨hEvictU1, hZeroOutside1, hNo.2⟩

/-- **Exaptation Exit (Cross-Conflict Retention):** if a stage-1 filter retains every active
partner that separates any conflict in `conflicts`, and `u₁` separates an auxiliary conflict
`(s'₁, s'₂) ∈ conflicts`, then `u₁` survives stage 1 and enables depth-2 `meet u₁ c` to break
`(s₁, s₂)`. -/
theorem exaptationCrossConflictSavesSteppingStone {U : Type u} {O : Type v}
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    {s₁ s₂ s'₁ s'₂ u₁ c : U} (conflicts : List (U × U))
    (hMem : (s'₁, s'₂) ∈ conflicts)
    (hU1Gen : Gen meet G₀ 1 u₁) (hCGen : Gen meet G₀ 0 c)
    (hAuxSep : partnerReadout meet obs u₁ s'₁ ≠ partnerReadout meet obs u₁ s'₂)
    (hTargetSep : partnerReadout meet obs (meet u₁ c) s₁ ≠
      partnerReadout meet obs (meet u₁ c) s₂)
    (pop₁ : U → Nat) (hPopU1 : 0 < pop₁ u₁)
    (filter : (U → Nat) → (U → Nat))
    (hKeepAny : ∀ pop u, 0 < pop u →
      (∃ p, p ∈ conflicts ∧ partnerReadout meet obs u p.1 ≠ partnerReadout meet obs u p.2) →
      0 < filter pop u)
    (hKeepC : 0 < filter pop₁ c)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose) :
    0 < filter pop₁ u₁ ∧
    0 < compose (filter pop₁) (meet u₁ c) ∧
    partnerReadout meet obs (meet u₁ c) s₁ ≠ partnerReadout meet obs (meet u₁ c) s₂ := by
  have hSurvU1 : 0 < filter pop₁ u₁ :=
    hKeepAny pop₁ u₁ hPopU1 ⟨(s'₁, s'₂), hMem, hAuxSep⟩
  exact ⟨hSurvU1, hComp.2 (filter pop₁) u₁ c hU1Gen (Or.inl hCGen) hSurvU1 hKeepC, hTargetSep⟩

/-- **Non-Maximizing Slack Exit (Hard-Floor Neutral Retention):** when a stage-1 filter retains
every active variant satisfying `hardFloor u` regardless of immediate separation on `(s₁, s₂)` or
immediate survival edge, a neutral stepping stone `u₁` inside `hardFloor` survives stage 1 and
enables depth-2 `meet u₁ c` to break `(s₁, s₂)`. -/
theorem nonMaximizingSlackPreservesSteppingStone {U : Type u} {O : Type v}
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    (hardFloor : U → Prop) {s₁ s₂ u₁ c : U}
    (hU1Gen : Gen meet G₀ 1 u₁) (hCGen : Gen meet G₀ 0 c)
    (hNeutral : partnerReadout meet obs u₁ s₁ = partnerReadout meet obs u₁ s₂)
    (hTargetSep : partnerReadout meet obs (meet u₁ c) s₁ ≠
      partnerReadout meet obs (meet u₁ c) s₂)
    (pop₁ : U → Nat) (hPopU1 : 0 < pop₁ u₁) (hPopC : 0 < pop₁ c)
    (hFloorU1 : hardFloor u₁) (hFloorC : hardFloor c)
    (slackFilter : (U → Nat) → (U → Nat))
    (hSlackKeep : ∀ pop u, 0 < pop u → hardFloor u → 0 < slackFilter pop u)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose) :
    partnerReadout meet obs u₁ s₁ = partnerReadout meet obs u₁ s₂ ∧
    0 < slackFilter pop₁ u₁ ∧
    0 < compose (slackFilter pop₁) (meet u₁ c) ∧
    partnerReadout meet obs (meet u₁ c) s₁ ≠ partnerReadout meet obs (meet u₁ c) s₂ := by
  have hSurvU1 : 0 < slackFilter pop₁ u₁ := hSlackKeep pop₁ u₁ hPopU1 hFloorU1
  have hSurvC : 0 < slackFilter pop₁ c := hSlackKeep pop₁ c hPopC hFloorC
  exact ⟨hNeutral, hSurvU1,
    hComp.2 (slackFilter pop₁) u₁ c hU1Gen (Or.inl hCGen) hSurvU1 hSurvC, hTargetSep⟩

/-- Concrete `Step7` instantiation of the extinction wall and both constructive exits. -/
theorem step7WallAndExitsWitness :
    let pop₁ : Step7 → Nat := fun x => match x with | .c => 1 | .u1 => 1 | _ => 0
    let Novel : Step7 → Prop := fun x => x = .s1
    let strictF : (Step7 → Nat) → (Step7 → Nat) := fun pop u =>
      match u with | .c => pop .c | _ => 0
    let exaptF : (Step7 → Nat) → (Step7 → Nat) := fun pop u =>
      match u with | .c => pop .c | .u1 => pop .u1 | .u2 => pop .u2 | _ => 0
    let slackF : (Step7 → Nat) → (Step7 → Nat) := fun pop u =>
      match u with | .c => pop .c | .u1 => pop .u1 | _ => 0
    let compose : (Step7 → Nat) → (Step7 → Nat) := fun pop u =>
      match u with
      | .u2 => pop .u1 * pop .c
      | .u1 => pop .c * pop .c
      | .c  => pop .c + pop .u1
      | _   => 0
    let hardFloor : Step7 → Prop := fun x => x = .c ∨ x = .u1
    (strictF pop₁ .u1 = 0 ∧
      compose (strictF pop₁) .u2 = 0 ∧
      ∀ u, 0 < compose (strictF pop₁) u →
        FiberSplit (partnerReadout stepMeet stepObs u) Novel) ∧
    (0 < exaptF pop₁ .u1 ∧
      0 < compose (exaptF pop₁) .u2 ∧
      partnerReadout stepMeet stepObs .u2 .s1 ≠ partnerReadout stepMeet stepObs .u2 .s2) ∧
    (0 < slackF pop₁ .u1 ∧
      0 < compose (slackF pop₁) .u2 ∧
      partnerReadout stepMeet stepObs .u2 .s1 ≠ partnerReadout stepMeet stepObs .u2 .s2 ∧
      hardFloor .u1) := by
  intro pop₁ Novel strictF exaptF slackF compose hardFloor
  letI : ∀ u : Step7, Decidable (stepSeed u) := fun u => decEq u .c
  have hComp : StageTwoExactCompose stepMeet stepSeed compose := by
    refine ⟨?_, ?_⟩
    · intro pop u hNot1 hZeroPair
      cases u with
      | c => exact False.elim (hNot1 (Or.inl rfl))
      | u1 => exact False.elim (hNot1 (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩))
      | u2 =>
        have hP := hZeroPair .u1 .c
          (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) (Or.inl rfl) rfl
        show pop .u1 * pop .c = 0
        rcases hP with h0 | h0
        · rw [h0, Nat.zero_mul]
        · rw [h0, Nat.mul_zero]
      | s1 | s2 | aux | hit => rfl
    · intro pop a b ha hb hPa hPb
      rcases stepGen1Classify ha with rfl | rfl <;>
        rcases stepGen1Classify hb with rfl | rfl
      · exact Nat.mul_pos hPa hPb
      · exact Nat.lt_of_lt_of_le hPa (Nat.le_add_right _ _)
      · exact Nat.mul_pos hPa hPb
      · exact Nat.lt_of_lt_of_le hPa (Nat.le_add_left _ _)
  have hStrictPres : SupportPreserving strictF := by
    intro pop u h0
    cases u with
    | c => exact h0
    | u1 | u2 | s1 | s2 | aux | hit => rfl
  have hStrictDrop : ∀ pop u, ¬ stepSeed u →
      partnerReadout stepMeet stepObs u .s1 = partnerReadout stepMeet stepObs u .s2 →
      strictF pop u = 0 := by
    intro pop u hNotS _
    cases u with
    | c => exact False.elim (hNotS rfl)
    | u1 | u2 | s1 | s2 | aux | hit => rfl
  have hWall := strictFilterEvictsDepthTwoSteppingStone stepMeet stepObs stepSeed Novel
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1)
    rfl (fun h => Step7.noConfusion h) stepStage1Same
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) (fun h => Step7.noConfusion h)
    pop₁ strictF hStrictPres hStrictDrop compose hComp [] (fun _ h => nomatch h)
  have hExapt := exaptationCrossConflictSavesSteppingStone stepMeet stepObs stepSeed
    (s₁ := .s1) (s₂ := .s2) (s'₁ := .aux) (s'₂ := .s1) (u₁ := .u1) (c := .c)
    [(.aux, .s1)] (List.Mem.head [])
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion Bool.noConfusion
    pop₁ (Nat.succ_pos 0) exaptF
    (fun pop u hPos ⟨p, hp, hSep⟩ => by
      cases hp with
      | head =>
        cases u with
        | u1 => exact hPos
        | u2 => exact hPos
        | c | s1 | s2 | aux | hit => exact False.elim (hSep rfl)
      | tail _ ht => nomatch ht)
    (Nat.succ_pos 0) compose hComp
  have hSlack := nonMaximizingSlackPreservesSteppingStone stepMeet stepObs stepSeed hardFloor
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl rfl Bool.noConfusion
    pop₁ (Nat.succ_pos 0) (Nat.succ_pos 0) (Or.inr rfl) (Or.inl rfl)
    slackF (fun pop u hPos hF => by rcases hF with rfl | rfl <;> exact hPos)
    compose hComp
  exact ⟨⟨hWall.1, hWall.2.1 .u2 (fun h => by
      rcases stepGen1Classify h with h | h <;> exact Step7.noConfusion h),
      fun u hPos => (hWall.2.2 u hPos).2.1⟩,
    hExapt, ⟨hSlack.2.1, hSlack.2.2.1, hSlack.2.2.2, Or.inr rfl⟩⟩

/-! ## 5. Normative Boundary (`ParamIndep`) for Hard Floor and Slack Capacity -/

/-- Evaluative policy parameter: a hard floor predicate plus a slack-slot capacity. -/
structure BudgetPolicy (U : Type u) where
  hardFloor : U → Prop
  slackCap  : Nat

/-- Any descriptive dynamics/filtering law independent of the policy parameter `(hardFloor,
slackCap)` cannot entail a normative target `Ought` whenever a rival policy violates `Ought`:
1. it admits the rival policy while still holding on the dynamics;
2. it cannot entail `Ought`;
3. it cannot be both complete and sound as a certificate for `Ought`.
Instantiated on `Step7`, stage-1 indistinguishability holds independently of policy, admitting
both positive-slack and zero-slack policies. -/
theorem finiteBudgetGenesisNormativeBoundary {D : Type u} {U : Type v}
    (dynLaw : D → BudgetPolicy U → Prop) (hIndep : ParamIndep dynLaw)
    {Ought : BudgetPolicy U → Prop} {d : D} {pGood pBad : BudgetPolicy U}
    (hHolds : dynLaw d pGood) (hYes : Ought pGood) (hNo : ¬ Ought pBad) :
    (dynLaw d pBad ∧ ¬ Ought pBad) ∧
    (¬ ∀ d' p', dynLaw d' p' → Ought p') ∧
    ¬ ((∀ q : D × BudgetPolicy U, Ought q.2 → dynLaw q.1 q.2) ∧
       (∀ q : D × BudgetPolicy U, dynLaw q.1 q.2 → Ought q.2)) :=
  ⟨hIndep.admitsRival hHolds hNo,
   hIndep.cannotEntail hHolds hNo,
   (paramIndepRefutesClosedCert (d := d) hIndep hYes hNo).2.2⟩

/-- Concrete `Step7` instantiation of `finiteBudgetGenesisNormativeBoundary`. -/
theorem step7PolicyNormativeBoundaryWitness :
    let dynLaw : Unit → BudgetPolicy Step7 → Prop :=
      fun _ _ => StageSame stepMeet stepObs stepSeed 1 .s1 .s2
    let Ought : BudgetPolicy Step7 → Prop := fun p => 0 < p.slackCap ∧ p.hardFloor .u1
    let pGood : BudgetPolicy Step7 := ⟨fun x => x = .c ∨ x = .u1, 1⟩
    let pBad : BudgetPolicy Step7 := ⟨fun _ => False, 0⟩
    (dynLaw () pGood ∧ Ought pGood) ∧
    (dynLaw () pBad ∧ ¬ Ought pBad) ∧
    (¬ ∀ d' p', dynLaw d' p' → Ought p') := by
  intro dynLaw Ought pGood pBad
  have hRes := finiteBudgetGenesisNormativeBoundary dynLaw
    (paramIndepOfDynamics (fun _ => StageSame stepMeet stepObs stepSeed 1 .s1 .s2))
    (Ought := Ought) (d := ()) (pGood := pGood) (pBad := pBad)
    stepStage1Same ⟨Nat.succ_pos 0, Or.inr rfl⟩ (fun h => Nat.lt_irrefl 0 h.1)
  exact ⟨⟨stepStage1Same, Nat.succ_pos 0, Or.inr rfl⟩, hRes.1, hRes.2.1⟩

end Dao.Learning.Discrete.FiniteBudgetGenesis
