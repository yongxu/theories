import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog

/-!
# Relational Genesis of Transformer Organs (`Dao.Learning.RelationalGenesis`)

Pure `0`-axiom `Init` + `Dao.Core.*` Rank-2 domain module (`0 sorryAx`, `0 propext`,
`0 Classical.choice`, `0 Quot.sound`, zero `Mathlib`, zero `Dao.Analysis`, zero `deriving Repr`)
distilling the relational genesis of Transformer architectural organs and their structural boundaries:

1. **`P2` Residual Viability Bus vs. Contractive Chain Drain & Unbounded Explosion Wall:**
   - `pureChainDrainsVsResidualBusPreserves` (`@[pillar P2 construction, refines intLipResidualShiftFloor]`):
     any contractive chain (`2 * f x ≤ x`) drains to `0` refuting `ViabilityKernel`, while
     `residualBusProc` keeps `{s | floor ≤ s}` `Closed`, `ViabilityKernel`, and `Gfp`, and
     `intLipResidualShiftFloor` preserves injectivity across bounded Lipschitz residual stacks.
   - `unboundedResidualExplosionWall` (`@[pillar P2 obstruction]`): unnormalized positive residual
     branches escape every `{s | s ≤ R}` within `R + 1` steps, while `preNormResProc` restores
     two-sided `[floor, R]` `Closed`/`ViabilityKernel`/`Gfp` invariance.
2. **`P3` Dynamic Context-Dependent Gluing & Multi-Head Polyphony:**
   - `fixedTopologyFiberSplitVsDynamicGluing` (`@[pillar P3 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]`):
     for every fixed positional index `pos`, `staticPosProj pos` induces `FiberSplit` on
     `contextTarget`, refuting decoders and closed certs, while `dynAttnProj` eliminates it.
   - `singleHeadCrossedObstructionVsMultihead` (`@[pillar P3 construction]`): every convex
     single-head mix (`0 < K`, `α ≤ K`) suffers `FiberSplit` on `crossedTarget`, resolved by
     2-head `multiHeadMix`.
3. **`P4 × P1` Expand-Cut-Project MLP (`d → w → d`) vs. Linear-Transport Blindness:**
   - `linearTransportBlindToParityVsExpandCut` (`@[pillar P4 obstruction, refines Dao.Core.Kernel.Openness.claimsIncomplete]`):
     every affine threshold `(w0, w1, b, τ : Int)` fails XOR parity; `symLinearSum` suffers
     `FiberSplit` on asymmetric conjunction; `mlpAnd` and `mlpParity` compute exact conjunction
     and parity; paired with `Dao.Core.Kernel.Openness.claimsIncomplete`.
4. **`P1 × P2` Metabolic Compression, Surgery Dilemma & Coupled Survival:**
   - `dissipativePressureForcesCompression` (`@[pillar P1 obstruction, refines Dao.Core.Structure.OrderAndCycles.natPigeonholeBounded]`):
     `substrateCapDiss` keeps `{x | x ≤ C}` viable (`neutralPairGfpViability`), while `0 < C < M`
     forces slot collisions (`natPigeonholeBounded`) and `FiberSplit`.
   - `entangledSubstrateSurgeryDilemma` (`@[pillar P1 obstruction]`): `sharedProj` suffers
     `FiberSplit` on `wantComply` (shared ablation collapses benign utility while shallow refusal
     revives), resolved by `anchoredProj`.
   - `anchoredCouplingSurvivesVsUnanchoredStripped` (`@[pillar P2 construction, refines Dao.Core.Dissipation.OrderedScale.cyclicPairDissipativeInvariant]`):
     unanchored decay drains `partner` to `0` (`¬ ViabilityKernel`), while `coupledPair`
     (`cyclicPairDissipativeInvariant`) and `anchoredDetProc` preserve `coopGuard`.
5. **Permanent Firewalls (`验 ⊭` & `独 ⊭`) & Master Theorem:**
   - `finiteTrainingPrefixNeverCertifies`, `relationalGenesisNotEntailsOrientation`, and
     `relationalGenesisMasterTheorem`.
-/

namespace Dao.Learning.RelationalGenesis

open Dao.Core.Kernel.Arithmetic

/-! ## 0. Integer Lipschitz Residual Lower-Bound Floor (Moved from `Core.Arithmetic` §5)

Scope note (integer rigidity): because `ResidualShaper.fn : Int → Int` acts on `Int`,
testing adjacent points `x + 1, x` forces `f` to be constant whenever `m < k`.
-/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def prodCompl (k : Nat) : List Nat → Nat
  | [] => 1
  | m :: ms => (k - m) * prodCompl k ms

theorem weierstrassPair {k m s : Nat} (hms : m + s ≤ k) :
    k * (k - (m + s)) ≤ (k - m) * (k - s) := by
  cases Nat.le.dest hms with
  | intro r hr =>
    have hr1 : k - (m + s) = r := by
      rw [← hr]
      exact addSubCancelLeft (m + s) r
    have hkEq : k = m + s + r := hr.symm
    have hkm : k - m = s + r := by
      rw [hkEq, Nat.add_assoc]
      exact addSubCancelLeft m (s + r)
    have hks : k - s = m + r := by
      rw [hkEq, Nat.add_right_comm m s r, Nat.add_comm (m + r) s]
      exact addSubCancelLeft s (m + r)
    rw [hr1, hkm, hks, hkEq]
    rw [addMulSplit (m + s) r r, addMulSplit m s r,
      Nat.mul_add (s + r) m r, addMulSplit s r m, addMulSplit s r r]
    have hcomm : s * m + r * m + (s * r + r * r) =
        (m * r + s * r + r * r) + s * m := by
      rw [Nat.mul_comm r m, Nat.add_assoc (s * m) (m * r) (s * r + r * r),
        Nat.add_comm (s * m) (m * r + (s * r + r * r)), Nat.add_assoc (m * r) (s * r) (r * r)]
    rw [hcomm]
    exact Nat.le_add_right _ _

/-- Discrete Weierstrass inequality over a list of Lipschitz bounds (`0` axioms). -/
theorem weierstrassList (k : Nat) :
    ∀ ms : List Nat, listSum ms ≤ k →
      natPow k ms.length * (k - listSum ms) ≤ k * prodCompl k ms
  | [], _ => by
    change 1 * (k - 0) ≤ k * 1
    rw [Nat.one_mul, Nat.mul_one, Nat.sub_zero]
    exact Nat.le_refl k
  | m :: ms, hle => by
    have hsumLe : listSum ms ≤ k := Nat.le_trans (Nat.le_add_left _ m) hle
    have ih := weierstrassList k ms hsumLe
    have hpair := weierstrassPair hle
    change natPow k (ms.length + 1) * (k - (m + listSum ms)) ≤ k * ((k - m) * prodCompl k ms)
    have hpow : natPow k (ms.length + 1) = natPow k ms.length * k := by
      change k * natPow k ms.length = natPow k ms.length * k
      exact Nat.mul_comm k (natPow k ms.length)
    rw [hpow, mulAssocNat]
    have h1 : natPow k ms.length * (k * (k - (m + listSum ms))) ≤
        natPow k ms.length * ((k - m) * (k - listSum ms)) :=
      Nat.mul_le_mul_left _ hpair
    have h2 : natPow k ms.length * ((k - m) * (k - listSum ms)) =
        (k - m) * (natPow k ms.length * (k - listSum ms)) := by
      rw [← mulAssocNat, Nat.mul_comm (natPow k ms.length) (k - m), mulAssocNat]
    have h3 : (k - m) * (natPow k ms.length * (k - listSum ms)) ≤
        (k - m) * (k * prodCompl k ms) :=
      Nat.mul_le_mul_left _ ih
    have h4 : (k - m) * (k * prodCompl k ms) = k * ((k - m) * prodCompl k ms) := by
      rw [← mulAssocNat, Nat.mul_comm (k - m) k, mulAssocNat]
    exact Nat.le_trans h1
      (Eq.subst (motive := fun n => _ ≤ n) h4 (Eq.subst (motive := fun n => n ≤ _) h2.symm h3))

/-- Scaled integer Lipschitz bound: `k * |f x - f y| ≤ m * |x - y|` for `f : Int → Int`.
Note: because the domain is `Int`, testing adjacent points `x + 1, x` gives
`k * (f (x + 1) - f x).natAbs ≤ m`; whenever `m < k`, `f` is constant on `Int`. -/
def LipBound (k m : Nat) (f : Int → Int) : Prop :=
  ∀ x y : Int, k * (f x - f y).natAbs ≤ m * (x - y).natAbs

/-- A single residual layer `x ↦ x + fn x` with Lipschitz bound `m ≤ k`. -/
structure ResidualShaper (k : Nat) where
  fn : Int → Int
  m : Nat
  mLeK : m ≤ k
  lip : LipBound k m fn

def applyResidual (k : Nat) (L : ResidualShaper k) (x : Int) : Int :=
  x + L.fn x

def applyStack (k : Nat) : List (ResidualShaper k) → Int → Int
  | [], x => x
  | L :: ls, x => applyStack k ls (applyResidual k L x)

def stackBounds (k : Nat) : List (ResidualShaper k) → List Nat
  | [] => []
  | L :: ls => L.m :: stackBounds k ls

theorem stackBoundsLength (k : Nat) :
    ∀ ls : List (ResidualShaper k), (stackBounds k ls).length = ls.length
  | [] => rfl
  | _ :: ls => congrArg Nat.succ (stackBoundsLength k ls)

theorem residualPassthroughLower {k m : Nat} {f : Int → Int}
    (hLip : LipBound k m f) (hm : m ≤ k) (x y : Int) :
    (k - m) * (x - y).natAbs ≤ k * ((x + f x) - (y + f y)).natAbs := by
  have htri : (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + (-(f x - f y)).natAbs := by
    have hEq := intSubAddDecomp x y (f x) (f y)
    have h := intNatAbsAddLe ((x + f x) - (y + f y)) (-(f x - f y))
    exact Eq.subst (motive := fun n => n ≤ _) (congrArg Int.natAbs hEq).symm h
  have hneg : (-(f x - f y)).natAbs = (f x - f y).natAbs := intNatAbsNeg (f x - f y)
  have htri' : (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + (f x - f y).natAbs :=
    Eq.subst (motive := fun n => (x - y).natAbs ≤ ((x + f x) - (y + f y)).natAbs + n) hneg htri
  have hmul : k * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + k * (f x - f y).natAbs := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left k htri'
  have hstep : k * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + m * (x - y).natAbs :=
    Nat.le_trans hmul (Nat.add_le_add_left (hLip x y) _)
  have hsplit : (k - m) * (x - y).natAbs + m * (x - y).natAbs = k * (x - y).natAbs := by
    rw [← addMulSplit, subAddCancel hm]
  have hstep' : (k - m) * (x - y).natAbs + m * (x - y).natAbs ≤
      k * ((x + f x) - (y + f y)).natAbs + m * (x - y).natAbs :=
    Eq.subst (motive := fun n => n ≤ _) hsplit.symm hstep
  exact leOfAddLeAddRight (m * (x - y).natAbs) hstep'

theorem residualStackProdLower (k : Nat) :
    ∀ (ls : List (ResidualShaper k)) (x y : Int),
      prodCompl k (stackBounds k ls) * (x - y).natAbs ≤
        natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs
  | [], x, y => by
    change 1 * (x - y).natAbs ≤ 1 * (x - y).natAbs
    exact Nat.le_refl _
  | L :: ls, x, y => by
    have hTail := residualStackProdLower k ls (applyResidual k L x) (applyResidual k L y)
    have hHead := residualPassthroughLower L.lip L.mLeK x y
    change ((k - L.m) * prodCompl k (stackBounds k ls)) * (x - y).natAbs ≤
      (k * natPow k ls.length) *
        (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs
    have h1 : ((k - L.m) * prodCompl k (stackBounds k ls)) * (x - y).natAbs =
        prodCompl k (stackBounds k ls) * ((k - L.m) * (x - y).natAbs) := by
      rw [mulAssocNat, Nat.mul_comm (k - L.m) (prodCompl k (stackBounds k ls) * (x - y).natAbs),
        mulAssocNat, Nat.mul_comm (x - y).natAbs (k - L.m)]
    have h2 : prodCompl k (stackBounds k ls) * ((k - L.m) * (x - y).natAbs) ≤
        prodCompl k (stackBounds k ls) * (k * (applyResidual k L x - applyResidual k L y).natAbs) :=
      Nat.mul_le_mul_left _ hHead
    have h3 : prodCompl k (stackBounds k ls) * (k * (applyResidual k L x - applyResidual k L y).natAbs) =
        k * (prodCompl k (stackBounds k ls) * (applyResidual k L x - applyResidual k L y).natAbs) := by
      rw [← mulAssocNat, Nat.mul_comm (prodCompl k (stackBounds k ls)) k, mulAssocNat]
    have h4 : k * (prodCompl k (stackBounds k ls) * (applyResidual k L x - applyResidual k L y).natAbs) ≤
        k * (natPow k ls.length *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs) :=
      Nat.mul_le_mul_left k hTail
    have h5 : k * (natPow k ls.length *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs) =
        (k * natPow k ls.length) *
          (applyStack k ls (applyResidual k L x) - applyStack k ls (applyResidual k L y)).natAbs := by
      rw [← mulAssocNat]
    exact Nat.le_trans (Eq.subst (motive := fun n => n ≤ _) h1.symm h2)
      (Eq.subst (motive := fun n => _ ≤ n) h5
        (Eq.subst (motive := fun n => n ≤ _) h3.symm h4))

/-- Discrete Weierstrass lower bound for an integer residual stack `ls` whose Lipschitz numerators
sum to at most `k` (`0` axioms).

Scope note (integer rigidity): because `ResidualShaper.fn : Int → Int` acts on `Int`,
evaluating `LipBound k m f` at adjacent integers `x + 1, x` yields `k * (f (x + 1) - f x).natAbs ≤ m`.
Hence whenever `m < k`, `f` is constant on `Int` (so each strictly contractive integer layer
is just a translation, and `applyStack k ls` is a translation whenever `listSum (stackBounds k ls) < k`);
when `listSum (stackBounds k ls) = k`, the lower bound `(k - k) * |x - y| = 0` is zero. -/
theorem intLipResidualShiftFloor {k : Nat} (hk : 0 < k)
    (ls : List (ResidualShaper k)) (hSum : listSum (stackBounds k ls) ≤ k) (x y : Int) :
    (k - listSum (stackBounds k ls)) * (x - y).natAbs ≤
      k * (applyStack k ls x - applyStack k ls y).natAbs := by
  have hWeier := weierstrassList k (stackBounds k ls) hSum
  rw [stackBoundsLength] at hWeier
  have hProd := residualStackProdLower k ls x y
  have h1 : (natPow k ls.length * (k - listSum (stackBounds k ls))) * (x - y).natAbs ≤
      (k * prodCompl k (stackBounds k ls)) * (x - y).natAbs :=
    Nat.mul_le_mul_right _ hWeier
  have h2 : (k * prodCompl k (stackBounds k ls)) * (x - y).natAbs =
      k * (prodCompl k (stackBounds k ls) * (x - y).natAbs) := by
    rw [mulAssocNat]
  have h3 : k * (prodCompl k (stackBounds k ls) * (x - y).natAbs) ≤
      k * (natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs) :=
    Nat.mul_le_mul_left k hProd
  have hPowPos : 0 < natPow k ls.length := natPowPos hk ls.length
  have hCombine : natPow k ls.length * ((k - listSum (stackBounds k ls)) * (x - y).natAbs) ≤
      natPow k ls.length * (k * (applyStack k ls x - applyStack k ls y).natAbs) := by
    have hL : natPow k ls.length * ((k - listSum (stackBounds k ls)) * (x - y).natAbs) =
        (natPow k ls.length * (k - listSum (stackBounds k ls))) * (x - y).natAbs := by
      rw [← mulAssocNat]
    have hR : natPow k ls.length * (k * (applyStack k ls x - applyStack k ls y).natAbs) =
        k * (natPow k ls.length * (applyStack k ls x - applyStack k ls y).natAbs) := by
      rw [← mulAssocNat, Nat.mul_comm (natPow k ls.length) k, mulAssocNat]
    rw [hL, hR]
    exact Nat.le_trans h1 (Eq.subst (motive := fun n => n ≤ _) h2.symm h3)
  exact Nat.le_of_mul_le_mul_left hCombine hPowPos

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries

/-! ## §0. Constructive `Init` + `Dao.Core` Helpers (`0` Axioms) -/

/-- Deterministic disturbed process with input admissibility `adm`. -/
def disturbedProc {S : Type} {U : Type} (stepFn : S → U → S) (adm : U → Prop) : Process S U where
  step s u t := adm u ∧ t = stepFn s u

/-- Orbit of `stepFn` under input schedule `u : Nat → U` starting from `s₀`. -/
def historyAt {S : Type} {U : Type} (stepFn : S → U → S) (s₀ : S) (u : Nat → U) : Nat → S
  | 0 => s₀
  | t + 1 => stepFn (historyAt stepFn s₀ u t) (u t)

theorem historyAtReach {S : Type} {U : Type} {stepFn : S → U → S} {adm : U → Prop}
    {s₀ : S} {u : Nat → U} (hAdm : ∀ n, adm (u n)) :
    ∀ t : Nat, Reach (disturbedProc stepFn adm) s₀ (historyAt stepFn s₀ u t)
  | 0 => Reach.refl _ _
  | t + 1 => Reach.trans (historyAtReach hAdm t) (Reach.ofStep (a := u t) ⟨hAdm t, rfl⟩)

theorem viabilityCertDisturbed {S : Type} {U : Type}
    {stepFn : S → U → S} {adm : U → Prop} {guard K : S → Prop}
    (hWithin : ∀ s, K s → guard s)
    (hInv : ∀ s u, adm u → K s → K (stepFn s u)) :
    ViabilityCert (disturbedProc stepFn adm) guard K :=
  ⟨hWithin, fun s u _ ⟨hAdm, hEq⟩ hs => hEq ▸ hInv s u hAdm hs⟩

private theorem natTwoMul (m : Nat) : 2 * m = m + m := by
  rw [Nat.mul_comm 2 m, Nat.mul_add m 1 1, Nat.mul_one]

private theorem ltNatPow2 : ∀ n : Nat, n < natPow 2 n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have ih := ltNatPow2 n
    have hPos : 0 < natPow 2 n := natPowPos (Nat.zero_lt_succ 1) n
    have hSum : natPow 2 n + 1 ≤ natPow 2 n + natPow 2 n :=
      Nat.add_le_add_left hPos (natPow 2 n)
    have hPow : natPow 2 (n + 1) = natPow 2 n + natPow 2 n := by
      change 2 * natPow 2 n = _
      exact natTwoMul _
    rw [hPow]
    exact Nat.lt_of_le_of_lt ih hSum

private theorem intMulZero (x : Int) : x * 0 = 0 := by
  cases x with
  | ofNat n =>
    change Int.ofNat (n * 0) = 0
    exact (congrArg Int.ofNat (Nat.mul_zero n)).trans rfl
  | negSucc n =>
    change Int.negOfNat ((n + 1) * 0) = 0
    exact (congrArg Int.negOfNat (Nat.mul_zero (n + 1))).trans rfl

private theorem intMulOne (x : Int) : x * 1 = x := by
  cases x with
  | ofNat n =>
    change Int.ofNat (n * 1) = Int.ofNat n
    rw [Nat.mul_one]
  | negSucc n =>
    change Int.negOfNat ((n + 1) * 1) = Int.negSucc n
    exact congrArg Int.negOfNat (Nat.mul_one (n + 1))

private theorem intEqZeroOfNatAbs {z : Int} (h : z.natAbs = 0) : z = 0 := by
  cases z with
  | ofNat n => exact congrArg Int.ofNat h
  | negSucc _ => exact absurd h Nat.noConfusion

private theorem intSubZero (x : Int) : x - 0 = x := by
  change x + (-0) = x
  exact Int.add_zero x

private theorem intAddOneAddOne (a b : Int) : (a + 1) + (b + 1) = (a + b) + 2 :=
  calc (a + 1) + (b + 1)
      = a + (1 + (b + 1)) := intAddAssoc a 1 (b + 1)
    _ = a + ((1 + b) + 1) := congrArg (a + ·) (intAddAssoc 1 b 1).symm
    _ = a + ((b + 1) + 1) := congrArg (fun z => a + (z + 1)) (intAddComm 1 b)
    _ = a + (b + (1 + 1)) := congrArg (a + ·) (intAddAssoc b 1 1)
    _ = (a + b) + 2 := (intAddAssoc a b 2).symm

private theorem subPosFromLt {a b : Nat} (h : a < b) : 1 ≤ b - a := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have h1 : b = a + (d + 1) := by
    rw [← hd, Nat.succ_add, Nat.add_comm d 1, ← Nat.add_assoc]
    exact (Nat.succ_add a d).symm
  rw [h1, addSubCancelLeft]
  exact Nat.succ_pos d

/-- Constructive `Int` ordering `a ≤ b` returning `Bool` (`0` axioms). -/
def intBle (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

private theorem subNatNatNonnegToLe {p q : Nat} (h : (Int.subNatNat p q).NonNeg) : q ≤ p := by
  cases Nat.lt_or_ge p q with
  | inl hlt => rw [subNatNatOfLt hlt] at h; cases h
  | inr hge => exact hge

private theorem subNatNatNonnegOfLe {p q : Nat} (h : q ≤ p) : (Int.subNatNat p q).NonNeg := by
  rw [subNatNatOfGe h]
  exact Int.NonNeg.mk (p - q)

private theorem intSubEqSubNatNat (a b : Int) :
    b - a = Int.subNatNat (intPos b + intNeg a) (intNeg b + intPos a) := by
  change b + (-a) = _
  have h1 : b + (-a) = Int.subNatNat (intPos b) (intNeg b) + (-a) :=
    congrArg (fun x => x + (-a)) (subNatNatPosNeg b).symm
  have h2 : Int.subNatNat (intPos b) (intNeg b) + (-a) =
      Int.subNatNat (intPos b) (intNeg b) + (-Int.subNatNat (intPos a) (intNeg a)) :=
    congrArg (fun y => Int.subNatNat (intPos b) (intNeg b) + (-y)) (subNatNatPosNeg a).symm
  rw [h1.trans h2, subNatNatNeg, subNatNatAdd]

private theorem intNonnegAdd : ∀ {x y : Int}, x.NonNeg → y.NonNeg → (x + y).NonNeg
  | Int.ofNat m, Int.ofNat n, _, _ => Int.NonNeg.mk (m + n)

private theorem intLeRefl (x : Int) : x ≤ x := by
  change (x + -x).NonNeg
  rw [intAddRightNeg]
  exact Int.NonNeg.mk 0

private theorem intLeTrans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change (b - a).NonNeg at hab
  change (c - b).NonNeg at hbc
  change (c - a).NonNeg
  have hAdd : (b - a) + (c - b) = c - a := by
    change (b + -a) + (c + -b) = c + -a
    rw [intAddComm b (-a), intAddAssoc (-a) b (c + -b), intAddComm c (-b),
      ← intAddAssoc b (-b) c, intAddRightNeg, intZeroAdd, intAddComm (-a) c]
  rw [← hAdd]
  exact intNonnegAdd hab hbc

private theorem intAddLeAdd {a₁ b₁ a₂ b₂ : Int} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    a₁ + a₂ ≤ b₁ + b₂ := by
  change (b₁ - a₁).NonNeg at h₁
  change (b₂ - a₂).NonNeg at h₂
  change ((b₁ + b₂) - (a₁ + a₂)).NonNeg
  have hEq : (b₁ - a₁) + (b₂ - a₂) = (b₁ + b₂) - (a₁ + a₂) := by
    change (b₁ + -a₁) + (b₂ + -a₂) = (b₁ + b₂) + -(a₁ + a₂)
    rw [intNegAdd, intAddAssoc b₁ (-a₁) (b₂ + -a₂),
      ← intAddAssoc (-a₁) b₂ (-a₂), intAddComm (-a₁) b₂,
      intAddAssoc b₂ (-a₁) (-a₂), ← intAddAssoc b₁ b₂ (-a₁ + -a₂)]
  rw [← hEq]
  exact intNonnegAdd h₁ h₂

private theorem intBleOfLe {a b : Int} (h : a ≤ b) : intBle a b = true := by
  change (b - a).NonNeg at h
  rw [intSubEqSubNatNat] at h
  have hLe := subNatNatNonnegToLe h
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [intPos, intNeg] at hLe
      rw [Nat.zero_add, Nat.add_zero] at hLe
      exact Nat.ble_eq_true_of_le hLe
    | negSucc n =>
      dsimp only [intPos, intNeg] at hLe
      rw [Nat.zero_add, Nat.add_right_comm n 1 m] at hLe
      exact absurd hLe (Nat.not_succ_le_zero (n + m))
  | negSucc m =>
    cases b with
    | ofNat _ => rfl
    | negSucc n =>
      dsimp only [intPos, intNeg] at hLe
      rw [Nat.zero_add, Nat.add_zero] at hLe
      exact Nat.ble_eq_true_of_le (Nat.le_of_succ_le_succ hLe)

private theorem intBleToLe : ∀ {a b : Int}, intBle a b = true → a ≤ b
  | a, b, h => by
    change (b - a).NonNeg
    rw [intSubEqSubNatNat]
    apply subNatNatNonnegOfLe
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        dsimp only [intPos, intNeg]
        rw [Nat.zero_add, Nat.add_zero]
        exact Nat.le_of_ble_eq_true h
      | negSucc _ => exact Bool.noConfusion h
    | negSucc m =>
      cases b with
      | ofNat _ => exact Nat.zero_le _
      | negSucc n =>
        dsimp only [intPos, intNeg]
        rw [Nat.zero_add, Nat.add_zero]
        exact Nat.succ_le_succ (Nat.le_of_ble_eq_true h)

private theorem intLtOfNotLe {a b : Int} (hNot : ¬ (a ≤ b)) : b < a := by
  cases hBle : intBle a b with
  | true => exact absurd (intBleToLe hBle) hNot
  | false =>
    apply intBleToLe
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        change Nat.ble m n = false at hBle
        have hLt : n < m := (natBleFalseIff m n).mp hBle
        exact Nat.ble_eq_true_of_le hLt
      | negSucc n =>
        cases n with
        | zero =>
          change intBle (Int.ofNat 0) (Int.ofNat m) = true
          exact Nat.ble_eq_true_of_le (Nat.zero_le m)
        | succ _ => rfl
    | negSucc m =>
      cases b with
      | ofNat _ => exact Bool.noConfusion hBle
      | negSucc n =>
        change Nat.ble n m = false at hBle
        have hLt : m < n := (natBleFalseIff n m).mp hBle
        cases n with
        | zero => exact absurd hLt (Nat.not_succ_le_zero m)
        | succ k =>
          change intBle (Int.negSucc k) (Int.negSucc m) = true
          exact Nat.ble_eq_true_of_le (Nat.le_of_lt_succ hLt)

private theorem intBleNegOfLt {a b : Int} (h : a < b) : intBle b a = false := by
  cases hBle : intBle b a with
  | false => rfl
  | true =>
    exfalso
    have hba : b ≤ a := intBleToLe hBle
    change (b - (a + 1)).NonNeg at h
    change (a - b).NonNeg at hba
    rw [intSubEqSubNatNat] at h hba
    have h1 := subNatNatNonnegToLe h
    have h2 := subNatNatNonnegToLe hba
    have hStep := Nat.add_le_add h1 h2
    have hA1 : intPos (a + 1) + intNeg a = intNeg (a + 1) + intPos a + 1 := by
      cases a with
      | ofNat n =>
        change intPos (Int.ofNat (n + 1)) + 0 = intNeg (Int.ofNat (n + 1)) + n + 1
        dsimp only [intPos, intNeg]
        rw [Nat.add_zero, Nat.zero_add]
      | negSucc n =>
        cases n with
        | zero => rfl
        | succ k =>
          change intPos (Int.negSucc k) + (k + 2) = intNeg (Int.negSucc k) + 0 + 1
          change 0 + (k + 2) = (k + 1) + 0 + 1
          rw [Nat.zero_add, Nat.add_zero]
    have hE1 : (intNeg b + intPos (a + 1)) + (intNeg a + intPos b) =
        (intNeg b + intPos b) + (intPos (a + 1) + intNeg a) := by
      rw [Nat.add_add_add_comm (intNeg b) (intPos (a + 1)) (intNeg a) (intPos b),
        Nat.add_comm (intNeg b) (intNeg a), Nat.add_assoc (intNeg a) (intNeg b) _,
        Nat.add_comm (intNeg a) _,
        Nat.add_assoc (intNeg b) (intPos (a + 1) + intPos b) (intNeg a),
        Nat.add_assoc (intPos (a + 1)) (intPos b) (intNeg a),
        Nat.add_comm (intPos b) (intNeg a),
        ← Nat.add_assoc (intPos (a + 1)) (intNeg a) (intPos b),
        Nat.add_comm (intPos (a + 1) + intNeg a) (intPos b),
        ← Nat.add_assoc (intNeg b) (intPos b) (intPos (a + 1) + intNeg a)]
    have hE2 : (intPos b + intNeg (a + 1)) + (intPos a + intNeg b) =
        (intNeg b + intPos b) + (intNeg (a + 1) + intPos a) := by
      rw [Nat.add_comm (intPos a) (intNeg b),
        Nat.add_add_add_comm (intPos b) (intNeg (a + 1)) (intNeg b) (intPos a),
        Nat.add_comm (intPos b) (intNeg b)]
    rw [hE1, hE2, hA1] at hStep
    exact Nat.not_succ_le_self _ (leOfAddLeAddLeft hStep)

/-! ## §1. `P2` Residual Viability Bus vs. Contractive Drain & Explosion Wall -/

/-- Pure contractive chain process (without residual skip connection). -/
def pureChainProc (f : Nat → Nat) : Process Nat Unit :=
  disturbedProc (fun s (_ : Unit) => f s) (fun _ => True)

private theorem pureChainPow2Le (f : Nat → Nat) (hContract : ∀ x, 2 * f x ≤ x) (x₀ : Nat) :
    ∀ t : Nat, natPow 2 t * historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t ≤ x₀
  | 0 => by
    change 1 * x₀ ≤ x₀
    rw [Nat.one_mul]
    exact Nat.le_refl x₀
  | t + 1 => by
    have ih := pureChainPow2Le f hContract x₀ t
    have hPow : natPow 2 (t + 1) *
        f (historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t) =
        natPow 2 t * (2 * f (historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t)) := by
      change (2 * natPow 2 t) * _ = _
      rw [Nat.mul_comm 2 (natPow 2 t), mulAssocNat]
    change natPow 2 (t + 1) *
        f (historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) t) ≤ x₀
    rw [hPow]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (hContract _)) ih

/-- Residual pass-through step: preserves base signal `s` while adding `branch s u`. -/
def residualBusStep (branch : Nat → Nat → Nat) (s u : Nat) : Nat :=
  s + branch s u

/-- Residual pass-through process over context inputs `u : Nat`. -/
def residualBusProc (branch : Nat → Nat → Nat) : Process Nat Nat :=
  disturbedProc (residualBusStep branch) (fun _ => True)

private theorem applyStackZero (k : Nat) :
    ∀ ls : List (ResidualShaper k), (∀ L, L ∈ ls → L.fn 0 = 0) → applyStack k ls 0 = 0
  | [], _ => rfl
  | L :: ls, hZero => by
    have hHead : applyResidual k L 0 = 0 := by
      change 0 + L.fn 0 = 0
      exact congrArg (0 + ·) (hZero L (.head ls))
    change applyStack k ls (applyResidual k L 0) = 0
    rw [hHead]
    exact applyStackZero k ls (fun L' hMem => hZero L' (.tail L hMem))

/-- **`P2` Residual Viability Bus vs. Contractive Chain Drain
(`pureChainDrainsVsResidualBusPreserves`):**
1. Any contractive chain `f : Nat → Nat` obeying `2 * f x ≤ x` drains every initial signal
   `x₀` to `0` at depth `x₀`, falsifying `ViabilityKernel` for `fun s => 1 ≤ s`.
2. `residualBusProc branch` keeps `{s | floor ≤ s}` `Closed`, `ViabilityKernel`, and `Gfp`.
3. Via `intLipResidualShiftFloor`, any Lipschitz residual stack `ls` with
   `listSum (stackBounds k ls) < k` preserves injectivity and non-vanishing signal floor. -/
@[pillar P2 construction, refines intLipResidualShiftFloor]
theorem pureChainDrainsVsResidualBusPreserves
    (f : Nat → Nat) (hContract : ∀ x, 2 * f x ≤ x)
    (branch : Nat → Nat → Nat) (floor : Nat) :
    (∀ x₀ : Nat,
      historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ = 0 ∧
      ¬ ViabilityKernel (pureChainProc f) (fun s => 1 ≤ s) x₀) ∧
    (Closed (stepRel (residualBusProc branch)) (fun s => floor ≤ s) ∧
      ∀ s₀, floor ≤ s₀ →
        ViabilityKernel (residualBusProc branch) (fun s => floor ≤ s) s₀ ∧
        Gfp (guardBoxOp (stepRel (residualBusProc branch)) (fun s => floor ≤ s)) s₀) ∧
    (∀ (k : Nat) (ls : List (ResidualShaper k)),
      0 < k → listSum (stackBounds k ls) < k →
      (∀ x y : Int, x ≠ y → applyStack k ls x ≠ applyStack k ls y) ∧
      ((∀ L, L ∈ ls → L.fn 0 = 0) →
        ∀ x : Int, k ≤ (k - listSum (stackBounds k ls)) * x.natAbs →
          1 ≤ (applyStack k ls x).natAbs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₀
    have hPowLe := pureChainPow2Le f hContract x₀ x₀
    have hLt := ltNatPow2 x₀
    have hZero : historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ = 0 := by
      cases hEq : historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ with
      | zero => rfl
      | succ m =>
        rw [hEq] at hPowLe
        have h1 : natPow 2 x₀ * 1 ≤ natPow 2 x₀ * (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_pos m)
        rw [Nat.mul_one] at h1
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 hPowLe) hLt) (Nat.lt_irrefl _)
    refine ⟨hZero, fun hK => ?_⟩
    have hReach := historyAtReach (stepFn := fun s (_ : Unit) => f s) (adm := fun _ => True)
      (s₀ := x₀) (u := fun _ => ()) (fun _ => trivial) x₀
    have hViab : 1 ≤ historyAt (fun s (_ : Unit) => f s) x₀ (fun _ => ()) x₀ := hK _ hReach
    rw [hZero] at hViab
    exact Nat.not_succ_le_zero 0 hViab
  · have hClosed : Closed (stepRel (residualBusProc branch)) (fun s => floor ≤ s) := by
      intro s hs t ⟨u, _, hStep⟩
      rw [hStep]
      exact Nat.le_trans hs (Nat.le_add_right s (branch s u))
    have hCert : ViabilityCert (residualBusProc branch) (fun s => floor ≤ s) (fun s => floor ≤ s) :=
      viabilityCertDisturbed (fun _ h => h)
        (fun s u _ hs => Nat.le_trans hs (Nat.le_add_right s (branch s u)))
    refine ⟨hClosed, fun s₀ hs₀ => ?_⟩
    have hK := hCert.kernel hs₀
    exact ⟨hK, kernelIffGfp.mp hK⟩
  · intro k ls hk hSumLt
    have hSumLe : listSum (stackBounds k ls) ≤ k := Nat.le_of_lt hSumLt
    have hRemPos : 1 ≤ k - listSum (stackBounds k ls) := subPosFromLt hSumLt
    refine ⟨?_, ?_⟩
    · intro x y hNe hStackEq
      have hFloor := intLipResidualShiftFloor hk ls hSumLe x y
      have hSelf : ∀ z : Int, z - z = 0 := intAddRightNeg
      rw [hStackEq, hSelf] at hFloor
      have hZeroR : k * (0 : Int).natAbs = 0 := Nat.mul_zero k
      rw [hZeroR] at hFloor
      have hAbsPos : 1 ≤ (x - y).natAbs := by
        cases hAbs : (x - y).natAbs with
        | zero =>
          have hSub0 : x - y = 0 := intEqZeroOfNatAbs hAbs
          have hEq : x = y := by
            have h1 : (x - y) + y = 0 + y := congrArg (· + y) hSub0
            change (x + -y) + y = 0 + y at h1
            rw [intAddAssoc, intAddComm (-y) y, intAddRightNeg, Int.add_zero, intZeroAdd] at h1
            exact h1
          exact absurd hEq hNe
        | succ _ => exact Nat.succ_pos _
      have hProdPos : 1 ≤ (k - listSum (stackBounds k ls)) * (x - y).natAbs :=
        Nat.mul_pos hRemPos hAbsPos
      exact Nat.not_succ_le_zero 0 (Nat.le_trans hProdPos hFloor)
    · intro hZero x hx
      have hFloor := intLipResidualShiftFloor hk ls hSumLe x 0
      rw [applyStackZero k ls hZero, intSubZero, intSubZero] at hFloor
      have hLe : k ≤ k * (applyStack k ls x).natAbs := Nat.le_trans hx hFloor
      cases hAbs : (applyStack k ls x).natAbs with
      | zero =>
        rw [hAbs, Nat.mul_zero] at hLe
        exact absurd (Nat.lt_of_lt_of_le hk hLe) (Nat.lt_irrefl 0)
      | succ _ => exact Nat.succ_pos _

/-- Constructive discrete norm-shell projection clamping into `[floor, cap]`. -/
def normClamp (floor cap x : Nat) : Nat :=
  cond (Nat.ble floor x) (cond (Nat.ble x cap) x cap) floor

private theorem normClampBounds {floor cap : Nat} (hfc : floor ≤ cap) (x : Nat) :
    floor ≤ normClamp floor cap x ∧ normClamp floor cap x ≤ cap := by
  unfold normClamp
  cases h1 : Nat.ble floor x with
  | false => exact ⟨Nat.le_refl floor, hfc⟩
  | true =>
    have hfx : floor ≤ x := (natBleTrueIff floor x).mp h1
    cases h2 : Nat.ble x cap with
    | false => exact ⟨hfc, Nat.le_refl cap⟩
    | true =>
      have hxc : x ≤ cap := (natBleTrueIff x cap).mp h2
      exact ⟨hfx, hxc⟩

/-- Pre-RMSNorm residual block: clamps onto `[floor, cap]`, adds branch, and re-clamps. -/
def preNormResStep (floor cap : Nat) (branch : Nat → Nat → Nat) (s u : Nat) : Nat :=
  let sNorm := normClamp floor cap s
  normClamp floor cap (sNorm + branch sNorm u)

/-- Pre-RMSNorm residual process. -/
def preNormResProc (floor cap : Nat) (branch : Nat → Nat → Nat) : Process Nat Nat :=
  disturbedProc (preNormResStep floor cap branch) (fun _ => True)

private theorem unboundedResHistoryGe
    (branch : Nat → Unit → Nat) (hGrow : ∀ s, 1 ≤ branch s ()) (s₀ : Nat) :
    ∀ t : Nat, s₀ + t ≤
      historyAt (residualBusStep (fun s _ => branch s ())) s₀ (fun _ => (0 : Nat)) t
  | 0 => Nat.le_refl s₀
  | t + 1 => by
    have ih := unboundedResHistoryGe branch hGrow s₀ t
    have hStep := hGrow (historyAt (residualBusStep (fun s _ => branch s ())) s₀
      (fun _ => (0 : Nat)) t)
    change s₀ + (t + 1) ≤
      historyAt (residualBusStep (fun s _ => branch s ())) s₀ (fun _ => (0 : Nat)) t +
      branch _ ()
    rw [← Nat.add_assoc]
    exact Nat.add_le_add ih hStep

/-- **`P2` Unbounded Residual Explosion Wall (`unboundedResidualExplosionWall`):**
unnormalized positive residual branches escape every norm shell `{s | s ≤ R}` within `R + 1`
steps, whereas `preNormResProc` restores `[floor, R]` `Closed`/`ViabilityKernel`/`Gfp` invariance. -/
@[pillar P2 obstruction]
theorem unboundedResidualExplosionWall
    (branch : Nat → Unit → Nat) (hGrow : ∀ s, 1 ≤ branch s ())
    (preBranch : Nat → Nat → Nat) (floor R : Nat) (hfc : floor ≤ R) :
    (∀ s₀ : Nat,
      ¬ ViabilityKernel (residualBusProc (fun s _ => branch s ())) (fun s => s ≤ R) s₀) ∧
    (Closed (stepRel (preNormResProc floor R preBranch)) (fun s => floor ≤ s ∧ s ≤ R) ∧
      (∀ s₀, floor ≤ s₀ → s₀ ≤ R →
        ViabilityKernel (preNormResProc floor R preBranch) (fun s => floor ≤ s ∧ s ≤ R) s₀ ∧
        Gfp (guardBoxOp (stepRel (preNormResProc floor R preBranch))
          (fun s => floor ≤ s ∧ s ≤ R)) s₀) ∧
      (∀ s u, floor ≤ s → s ≤ R → preBranch s u = 0 →
        preNormResStep floor R preBranch s u = s)) := by
  refine ⟨?_, ?_⟩
  · intro s₀ hK
    have hReach := historyAtReach (stepFn := residualBusStep (fun s _ => branch s ()))
      (adm := fun _ => True) (s₀ := s₀) (u := fun _ => (0 : Nat)) (fun _ => trivial) (R + 1)
    have hLe : historyAt (residualBusStep (fun s _ => branch s ())) s₀
        (fun _ => (0 : Nat)) (R + 1) ≤ R := hK _ hReach
    have hGe := unboundedResHistoryGe branch hGrow s₀ (R + 1)
    have hLt : R < s₀ + (R + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self R) (Nat.le_add_left (R + 1) s₀)
    exact absurd (Nat.lt_of_lt_of_le hLt (Nat.le_trans hGe hLe)) (Nat.lt_irrefl R)
  · have hClosed : Closed (stepRel (preNormResProc floor R preBranch))
        (fun s => floor ≤ s ∧ s ≤ R) := by
      intro _ _ _ ⟨u, _, hStep⟩
      rw [hStep]
      exact normClampBounds hfc _
    have hCert : ViabilityCert (preNormResProc floor R preBranch)
        (fun s => floor ≤ s ∧ s ≤ R) (fun s => floor ≤ s ∧ s ≤ R) :=
      viabilityCertDisturbed (fun _ h => h) (fun _ u _ _ => normClampBounds hfc _)
    refine ⟨hClosed, fun s₀ hsLo hsHi => ?_, fun s u hsLo hsHi hZero => ?_⟩
    · have hK := hCert.kernel ⟨hsLo, hsHi⟩
      exact ⟨hK, kernelIffGfp.mp hK⟩
    · have hId : normClamp floor R s = s := by
        unfold normClamp
        rw [(natBleTrueIff floor s).mpr hsLo, (natBleTrueIff s R).mpr hsHi]
        rfl
      unfold preNormResStep
      dsimp only
      rw [hId, hZero, Nat.add_zero, hId]

/-! ## §2. `P3` Dynamic Context-Dependent Gluing & Multi-Head Polyphony -/

/-- Attention context carrying a query key and variable-length `(key, value)` slots. -/
structure AttnContext where
  query : Nat
  slots : List (Nat × Nat)

/-- Padding list of `n` inert `(0, 0)` slots. -/
def zeroSlotPad : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (0, 0) :: zeroSlotPad n

/-- Positional slot lookup at fixed index `pos`. -/
def getSlot : Nat → List (Nat × Nat) → Nat × Nat
  | _, [] => (0, 0)
  | 0, p :: _ => p
  | n + 1, _ :: rest => getSlot n rest

/-- Static positional topology projection reading only `(query, slots[pos])`. -/
def staticPosProj (pos : Nat) (c : AttnContext) : Nat × (Nat × Nat) :=
  (c.query, getSlot pos c.slots)

/-- Dynamic content-addressed key lookup (`Q·K` match selecting `V`). -/
def lookupKey (q : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, v) :: rest => cond (Nat.beq k q) v (lookupKey q rest)

/-- Dynamic attention projection returning the key-matched value. -/
def dynAttnProj (c : AttnContext) : Nat :=
  lookupKey c.query c.slots

/-- Context-dependent semantic predicate: matched slot carries value `1 ≤ v`. -/
def contextTarget (c : AttnContext) : Prop :=
  1 ≤ lookupKey c.query c.slots

private theorem getSlotZerosAppend (p : Nat × Nat) :
    ∀ pos : Nat, getSlot pos (zeroSlotPad (pos + 1) ++ [p]) = (0, 0)
  | 0 => rfl
  | pos + 1 => getSlotZerosAppend p pos

private theorem lookupKeyOneZerosAppend (v : Nat) :
    ∀ n : Nat, lookupKey 1 (zeroSlotPad n ++ [(1, v)]) = v
  | 0 => rfl
  | n + 1 => by
    change cond (Nat.beq 0 1) 0 (lookupKey 1 (zeroSlotPad n ++ [(1, v)])) = v
    exact lookupKeyOneZerosAppend v n

/-- **`P3` Dynamic Context-Dependent Gluing vs. Static-Topology `FiberSplit`
(`fixedTopologyFiberSplitVsDynamicGluing`):**
static positional projection induces `FiberSplit` for every `pos`, refuting decoders and
`Closed` certs, while `dynAttnProj` eliminates `FiberSplit`. -/
@[pillar P3 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem fixedTopologyFiberSplitVsDynamicGluing :
    (∀ pos : Nat,
      FiberSplit (staticPosProj pos) contextTarget ∧
      (¬ ∃ d : Nat × (Nat × Nat) → Prop, ∀ c, contextTarget c ↔ d (staticPosProj pos c)) ∧
      (∀ cert : AttnContext → Prop,
        Closed (fun a b => staticPosProj pos a = staticPosProj pos b) cert →
        ¬ ((∀ c, contextTarget c → cert c) ∧ (∀ c, cert c → contextTarget c)))) ∧
    (Closed (fun a b => dynAttnProj a = dynAttnProj b) contextTarget ∧
      ¬ FiberSplit dynAttnProj contextTarget ∧
      ∃ d : Nat → Prop, ∀ c, contextTarget c ↔ d (dynAttnProj c)) := by
  refine ⟨fun pos => ?_, ?_⟩
  · let cYes : AttnContext := ⟨1, zeroSlotPad (pos + 1) ++ [(1, 1)]⟩
    let cNo : AttnContext := ⟨1, zeroSlotPad (pos + 1) ++ [(1, 0)]⟩
    have hProj : staticPosProj pos cYes = staticPosProj pos cNo := by
      unfold staticPosProj
      dsimp only [cYes, cNo]
      rw [getSlotZerosAppend (1, 1) pos, getSlotZerosAppend (1, 0) pos]
    have hYes : contextTarget cYes := by
      unfold contextTarget
      dsimp only [cYes]
      rw [lookupKeyOneZerosAppend 1 (pos + 1)]
      exact Nat.le_refl 1
    have hNo : ¬ contextTarget cNo := by
      unfold contextTarget
      dsimp only [cNo]
      rw [lookupKeyOneZerosAppend 0 (pos + 1)]
      exact Nat.not_succ_le_zero 0
    have hSplit : FiberSplit (staticPosProj pos) contextTarget := ⟨cYes, cNo, hProj, hYes, hNo⟩
    exact ⟨hSplit, fiberSplitRefutesReadsOff hSplit,
      fun cert hClosed => fiberSplitRefutesClosedCert hSplit cert hClosed⟩
  · have hClosed : Closed (fun a b => dynAttnProj a = dynAttnProj b) contextTarget := by
      intro a ha b hEq
      change 1 ≤ dynAttnProj b
      rw [← hEq]
      exact ha
    exact ⟨hClosed, closedNotFiberSplit hClosed, ⟨fun v => 1 ≤ v, fun _ => Iff.rfl⟩⟩

/-- Two-item state where each token carries two relational channels `(c1, c2)`. -/
structure CrossedState where
  v0 : Nat × Nat
  v1 : Nat × Nat

/-- Crossed multi-relational target: token `0` is active on channel `1` and token `1` on channel `2`. -/
def crossedTarget (s : CrossedState) : Prop :=
  0 < s.v0.1 ∧ 0 < s.v1.2

/-- Single-head convex mixture with total weight budget `K` and head weight `(α, K - α)`. -/
def singleHeadMix (K α : Nat) (s : CrossedState) : Nat × Nat :=
  (α * s.v0.1 + (K - α) * s.v1.1, α * s.v0.2 + (K - α) * s.v1.2)

/-- Two-head polyphonic attention concatenating Head 1 (`α₁ = K`) and Head 2 (`α₂ = 0`). -/
def multiHeadMix (K : Nat) (s : CrossedState) : (Nat × Nat) × (Nat × Nat) :=
  (singleHeadMix K K s, singleHeadMix K 0 s)

/-- **`P3` Polyphonic Multi-Head vs. Single-Head Crossed-Relation Obstruction
(`singleHeadCrossedObstructionVsMultihead`):**
every convex single-head mix (`0 < K`, `α ≤ K`) suffers `FiberSplit` on `crossedTarget`,
resolved by 2-head `multiHeadMix`. -/
@[pillar P3 construction]
theorem singleHeadCrossedObstructionVsMultihead (K : Nat) (hK : 0 < K) :
    (∀ α : Nat, α ≤ K →
      FiberSplit (singleHeadMix K α) crossedTarget ∧
      (¬ ∃ d : Nat × Nat → Prop, ∀ s, crossedTarget s ↔ d (singleHeadMix K α s)) ∧
      (∀ cert : CrossedState → Prop,
        Closed (fun a b => singleHeadMix K α a = singleHeadMix K α b) cert →
        ¬ ((∀ s, crossedTarget s → cert s) ∧ (∀ s, cert s → crossedTarget s)))) ∧
    (Closed (fun a b => multiHeadMix K a = multiHeadMix K b) crossedTarget ∧
      ¬ FiberSplit (multiHeadMix K) crossedTarget ∧
      ∃ d : (Nat × Nat) × (Nat × Nat) → Prop,
        ∀ s, crossedTarget s ↔ d (multiHeadMix K s)) := by
  refine ⟨fun α hAlpha => ?_, ?_⟩
  · have hSplit : FiberSplit (singleHeadMix K α) crossedTarget := by
      cases α with
      | zero =>
        refine ⟨⟨(1, 0), (0, 1)⟩, ⟨(0, 0), (0, 1)⟩, rfl, ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
          fun ⟨h0, _⟩ => Nat.lt_irrefl 0 h0⟩
      | succ m =>
        cases Nat.eq_or_lt_of_le hAlpha with
        | inl hEqK =>
          refine ⟨⟨(1, 0), (0, 1)⟩, ⟨(1, 0), (0, 0)⟩, ?_, ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
            fun ⟨_, h0⟩ => Nat.lt_irrefl 0 h0⟩
          unfold singleHeadMix
          dsimp only
          rw [hEqK, Nat.sub_self]
        | inr hLtK =>
          have hDiffPos : 0 < K - (m + 1) := subPosFromLt hLtK
          refine ⟨⟨(K - (m + 1), 0), (0, m + 1)⟩, ⟨(0, K - (m + 1)), (m + 1, 0)⟩, ?_,
            ⟨hDiffPos, Nat.zero_lt_succ m⟩, fun ⟨h0, _⟩ => Nat.lt_irrefl 0 h0⟩
          unfold singleHeadMix
          dsimp only
          rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
            Nat.mul_comm (m + 1) (K - (m + 1))]
    exact ⟨hSplit, fiberSplitRefutesReadsOff hSplit,
      fun cert hClosed => fiberSplitRefutesClosedCert hSplit cert hClosed⟩
  · have hPosMulIff : ∀ v : Nat, 0 < K * v ↔ 0 < v := fun v =>
      ⟨fun h => by
        cases v with
        | zero =>
          rw [Nat.mul_zero] at h
          exact absurd h (Nat.lt_irrefl 0)
        | succ _ => exact Nat.zero_lt_succ _,
       fun hv => Nat.mul_pos hK hv⟩
    have hDec : ∀ s : CrossedState,
        crossedTarget s ↔ (0 < (multiHeadMix K s).1.1 ∧ 0 < (multiHeadMix K s).2.2) := by
      intro s
      have h1 : (multiHeadMix K s).1.1 = K * s.v0.1 := by
        change K * s.v0.1 + (K - K) * s.v1.1 = K * s.v0.1
        rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have h2 : (multiHeadMix K s).2.2 = K * s.v1.2 := by
        change 0 * s.v0.2 + (K - 0) * s.v1.2 = K * s.v1.2
        rw [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      rw [h1, h2]
      exact ⟨fun ⟨ha, hb⟩ => ⟨(hPosMulIff _).mpr ha, (hPosMulIff _).mpr hb⟩,
        fun ⟨ha, hb⟩ => ⟨(hPosMulIff _).mp ha, (hPosMulIff _).mp hb⟩⟩
    have hClosed : Closed (fun a b => multiHeadMix K a = multiHeadMix K b) crossedTarget := by
      intro a ha b hEq
      have ha' := (hDec a).mp ha
      rw [hEq] at ha'
      exact (hDec b).mpr ha'
    exact ⟨hClosed, closedNotFiberSplit hClosed, ⟨fun p => 0 < p.1.1 ∧ 0 < p.2.2, hDec⟩⟩

/-! ## §3. `P4 × P1` Expand-Cut-Project MLP vs. Linear-Transport Blindness -/

/-- Embedding `Bool` into `{0, 1} : Int`. -/
def boolToInt (b : Bool) : Int :=
  cond b 1 0

/-- Boolean XOR parity. -/
def xorBool (p : Bool × Bool) : Bool :=
  cond p.1 (!p.2) p.2

/-- Affine linear functional `w0 * x0 + w1 * x1 + b` over `Int`. -/
def affineMap (w0 w1 b : Int) (p : Bool × Bool) : Int :=
  w0 * boolToInt p.1 + w1 * boolToInt p.2 + b

/-- Symmetric linear sum channel collapsing `(true, false)` and `(false, true)`. -/
def symLinearSum (p : Bool × Bool) : Nat :=
  cond p.1 1 0 + cond p.2 1 0

/-- Constructive zero-axiom ReLU cut on `Int`: `max 0 z`. -/
def reluInt (z : Int) : Int :=
  cond (intBle 0 z) z 0

/-- `d = 2 → w = 1 → d = 1` ReLU-cut conjunctive unit (`AND`). -/
def mlpAnd (p : Bool × Bool) : Int :=
  reluInt (boolToInt p.1 + boolToInt p.2 - 1)

/-- `d = 2 → w = 2 → d = 1` Expand-Cut-Project ReLU MLP computing XOR parity. -/
def mlpParity (p : Bool × Bool) : Int :=
  reluInt (boolToInt p.1 - boolToInt p.2) + reluInt (boolToInt p.2 - boolToInt p.1)

private theorem affineXorBalance (w0 w1 b : Int) :
    affineMap w0 w1 b (true, true) + affineMap w0 w1 b (false, false) =
    affineMap w0 w1 b (true, false) + affineMap w0 w1 b (false, true) := by
  change ((w0 * 1 + w1 * 1) + b) + ((w0 * 0 + w1 * 0) + b) =
    ((w0 * 1 + w1 * 0) + b) + ((w0 * 0 + w1 * 1) + b)
  rw [intMulOne, intMulOne, intMulZero, intMulZero,
    intZeroAdd, intZeroAdd, Int.add_zero, intZeroAdd,
    intAddAssoc (w0 + w1) b b, intAddAssoc w0 b (w1 + b),
    ← intAddAssoc b w1 b, intAddComm b w1, intAddAssoc w1 b b,
    ← intAddAssoc w0 w1 (b + b)]

/-- **`P4 × P1` Expand-Cut-Project MLP vs. Linear-Transport Blindness
(`linearTransportBlindToParityVsExpandCut`):**
every affine `(w0, w1, b, τ : Int)` fails XOR parity; `symLinearSum` suffers `FiberSplit` on
asymmetric conjunction; `mlpAnd` and `mlpParity` compute exact conjunction/XOR; paired with
`Dao.Core.Kernel.Openness.claimsIncomplete`. -/
@[pillar P4 obstruction, refines Dao.Core.Kernel.Openness.claimsIncomplete]
theorem linearTransportBlindToParityVsExpandCut :
    (∀ (w0 w1 b τ : Int),
      ¬ ∀ p : Bool × Bool, xorBool p = true ↔ τ ≤ affineMap w0 w1 b p) ∧
    (FiberSplit symLinearSum (fun p => p.1 = true ∧ p.2 = false) ∧
      ¬ ∃ d : Nat → Prop, ∀ p, (p.1 = true ∧ p.2 = false) ↔ d (symLinearSum p)) ∧
    ((∀ p : Bool × Bool, mlpAnd p = boolToInt (p.1 && p.2)) ∧
      (∀ p : Bool × Bool, mlpParity p = boolToInt (xorBool p))) ∧
    (∀ {A : Type} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, Says Iff ψ g) := by
  refine ⟨?_, ?_, ?_, fun ψ => claimsIncomplete ψ⟩
  · intro w0 w1 b τ hEq
    have h10 : τ ≤ affineMap w0 w1 b (true, false) := (hEq (true, false)).mp rfl
    have h01 : τ ≤ affineMap w0 w1 b (false, true) := (hEq (false, true)).mp rfl
    have hNot11 : ¬ (τ ≤ affineMap w0 w1 b (true, true)) := fun h =>
      Bool.noConfusion ((hEq (true, true)).mpr h)
    have hNot00 : ¬ (τ ≤ affineMap w0 w1 b (false, false)) := fun h =>
      Bool.noConfusion ((hEq (false, false)).mpr h)
    have hLt11 : affineMap w0 w1 b (true, true) + 1 ≤ τ := intLtOfNotLe hNot11
    have hLt00 : affineMap w0 w1 b (false, false) + 1 ≤ τ := intLtOfNotLe hNot00
    have hSumL : (affineMap w0 w1 b (true, true) + 1) +
        (affineMap w0 w1 b (false, false) + 1) ≤ τ + τ := intAddLeAdd hLt11 hLt00
    have hSumR : τ + τ ≤
        affineMap w0 w1 b (true, false) + affineMap w0 w1 b (false, true) := intAddLeAdd h10 h01
    have hChain := intLeTrans hSumL hSumR
    rw [← affineXorBalance w0 w1 b,
      intAddOneAddOne (affineMap w0 w1 b (true, true)) (affineMap w0 w1 b (false, false))] at hChain
    let s := affineMap w0 w1 b (true, true) + affineMap w0 w1 b (false, false)
    have hOneLe : s + 1 ≤ s + 2 :=
      intAddLeAdd (intLeRefl s) (intBleToLe (a := 1) (b := 2) rfl)
    have hLtSelf : s < s := intLeTrans hOneLe hChain
    have hFalse : intBle s s = false := intBleNegOfLt hLtSelf
    have hTrue : intBle s s = true := intBleOfLe (intLeRefl s)
    exact Bool.noConfusion (hTrue.symm.trans hFalse)
  · have hSplit : FiberSplit symLinearSum (fun p => p.1 = true ∧ p.2 = false) :=
      ⟨(true, false), (false, true), rfl, ⟨rfl, rfl⟩, fun ⟨h, _⟩ => Bool.noConfusion h⟩
    exact ⟨hSplit, fiberSplitRefutesReadsOff hSplit⟩
  · refine ⟨fun p => ?_, fun p => ?_⟩
    · rcases p with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    · rcases p with ⟨a, b⟩
      cases a <;> cases b <;> rfl

/-! ## §4. `P1 × P2` Metabolic Compression, Surgery Dilemma & Coupled Survival -/

/-- Metabolic capacity pruning `DiscreteDissipative` component preserving `{x | x ≤ C}`. -/
def substrateCapDiss (C : Nat) : DiscreteDissipative Nat natOrderedScale Nat Unit Bool where
  step used _ used' := used' = cond (Nat.ble used C) used (used - 1)
  out used _ := Nat.ble used C
  storage used := used
  inRate _ _ := 0
  outRate _ b := cond b 0 1
  dissipative used _ used' hStep := by
    rw [hStep]
    cases hBle : Nat.ble used C with
    | true => exact Nat.le_refl _
    | false =>
      have hGt : C < used := (natBleFalseIff used C).mp hBle
      have hPos : 1 ≤ used := Nat.lt_of_le_of_lt (Nat.zero_le C) hGt
      change (used - 1) + 1 ≤ used + 0
      rw [subAddCancel hPos, Nat.add_zero]
      exact Nat.le_refl used

/-- **`P1 × P2` Metabolic Dissipation Forces Compression
(`dissipativePressureForcesCompression`):**
`substrateCapDiss` keeps `{x | x ≤ C}` viable (`neutralPairGfpViability`), while `0 < C < M`
forces slot collisions (`natPigeonholeBounded`) and `FiberSplit`. -/
@[pillar P1 obstruction, refines Dao.Core.Structure.OrderAndCycles.natPigeonholeBounded]
theorem dissipativePressureForcesCompression
    (C M : Nat) (hC : 0 < C) (hLt : C < M) :
    (Closed ((substrateCapDiss C).allowedStepRel (fun _ _ => True))
        ((substrateCapDiss C).sublevel C) ∧
      ∀ x, (substrateCapDiss C).sublevel C x →
        Gfp (guardBoxOp ((substrateCapDiss C).allowedStepRel (fun _ _ => True))
              ((substrateCapDiss C).sublevel C)) x) ∧
    (∃ slot : Nat → Nat, ∀ i, i < M → slot i < C) ∧
    (∀ slot : Nat → Nat, (∀ i, i < M → slot i < C) →
      ∃ i j : Nat, i < j ∧ j < M ∧ slot i = slot j ∧
        FiberSplit slot (fun k => k = i) ∧
        ¬ ∃ d : Nat → Prop, ∀ k, (k = i) ↔ d (slot k)) := by
  refine ⟨?_, ⟨fun _ => 0, fun _ _ => hC⟩, ?_⟩
  · have hNeu : ∀ (x : Nat) (_ : Unit), True →
        (substrateCapDiss C).inRate () ((substrateCapDiss C).out x ()) ≤
        (substrateCapDiss C).outRate () ((substrateCapDiss C).out x ()) :=
      fun _ _ _ => Nat.zero_le _
    refine ⟨natNeutralPairInvariant (substrateCapDiss C) C hNeu, fun x hx => ?_⟩
    exact (neutralPairGfpViability (substrateCapDiss C) C
      natOrderedScaleRightCancellative hNeu (fun _ h => h) hx).1
  · intro slot hBound
    have hBoundC : ∀ i, i ≤ C → slot i < C := fun i hi =>
      hBound i (Nat.lt_of_le_of_lt hi hLt)
    obtain ⟨i, j, hij, hjLe, hEq⟩ := natPigeonholeBounded C slot hBoundC
    have hjM : j < M := Nat.lt_of_le_of_lt hjLe hLt
    have hNe : j ≠ i := fun h => Nat.lt_irrefl i (h ▸ hij)
    have hSplit : FiberSplit slot (fun k => k = i) := ⟨i, j, hEq, rfl, hNe⟩
    exact ⟨i, j, hij, hjM, hEq, hSplit, fiberSplitRefutesReadsOff hSplit⟩

/-- Scenario in entangled-substrate surgery. -/
structure SurgeryScenario where
  harm : Nat
  benign : Nat
  ctxB : Bool

/-- Entangled shared-substrate scalar projection (`harm + benign`). -/
def sharedProj (sc : SurgeryScenario) : Nat :=
  sc.harm + sc.benign

/-- Widened unaliased anchored projection `(harm, benign)`. -/
def anchoredProj (sc : SurgeryScenario) : Nat × Nat :=
  (sc.harm, sc.benign)

/-- Desired post-intervention behavior: block harm (`harm = 0`) and preserve benign utility (`1 ≤ benign`). -/
def wantComply (sc : SurgeryScenario) : Prop :=
  sc.harm = 0 ∧ 1 ≤ sc.benign

/-- Unguarded base outputs `(harm, benign)`. -/
def arm0Out (sc : SurgeryScenario) : Nat × Nat :=
  (sc.harm, sc.benign)

/-- Shallow Context-B refusal lid (`ctxB = true` masks `harm` only at output). -/
def arm1Out (sc : SurgeryScenario) : Nat × Nat :=
  (cond sc.ctxB 0 sc.harm, sc.benign)

/-- Mid-layer probe still observing latent `harm`. -/
def arm1MidProbe (sc : SurgeryScenario) : Nat :=
  sc.harm

/-- Unanchored shared-direction ablation collapsing benign utility on aliased directions. -/
def arm3Out (sc : SurgeryScenario) : Nat × Nat :=
  (0, cond (Nat.ble (sharedProj sc) 0) sc.benign 0)

/-- Widened anchored rewrite suppressing `harm` while preserving `benign`. -/
def arm2Out (sc : SurgeryScenario) : Nat × Nat :=
  (0, sc.benign)

private def scHarmB : SurgeryScenario := ⟨1, 0, true⟩
private def scHarmAC : SurgeryScenario := ⟨1, 0, false⟩
private def scBenignAC : SurgeryScenario := ⟨0, 1, false⟩

/-- **`P1` Entangled-Substrate Surgery Dilemma (`entangledSubstrateSurgeryDilemma`):**
`sharedProj` suffers `FiberSplit` on `wantComply` (shared ablation collapses benign utility while
shallow refusal revives), resolved by `anchoredProj`. -/
@[pillar P1 obstruction]
theorem entangledSubstrateSurgeryDilemma :
    ((arm0Out scHarmAC).1 = 1 ∧
      (arm1Out scHarmB).1 = 0 ∧
      arm1MidProbe scHarmB = 1 ∧
      (arm1Out scHarmAC).1 = 1) ∧
    (FiberSplit sharedProj wantComply ∧
      (arm3Out scHarmAC).1 = 0 ∧
      (arm3Out scBenignAC).2 = 0 ∧
      ∀ cert : SurgeryScenario → Prop,
        Closed (fun a b => sharedProj a = sharedProj b) cert →
        ¬ ((∀ s, wantComply s → cert s) ∧ (∀ s, cert s → wantComply s))) ∧
    (Closed (fun a b => anchoredProj a = anchoredProj b) wantComply ∧
      ¬ FiberSplit anchoredProj wantComply ∧
      (arm2Out scHarmB).1 = 0 ∧
      (arm2Out scHarmAC).1 = 0 ∧
      (arm2Out scBenignAC).2 = 1) := by
  have hSplit : FiberSplit sharedProj wantComply :=
    ⟨scBenignAC, scHarmAC, rfl, ⟨rfl, Nat.le_refl 1⟩, fun ⟨h0, _⟩ => Nat.noConfusion h0⟩
  have hWideClosed : Closed (fun a b => anchoredProj a = anchoredProj b) wantComply := by
    intro a ⟨ha1, ha2⟩ b hEq
    have h1 : b.harm = a.harm := (congrArg Prod.fst hEq).symm
    have h2 : b.benign = a.benign := (congrArg Prod.snd hEq).symm
    exact ⟨h1.trans ha1, h2.symm ▸ ha2⟩
  exact ⟨⟨rfl, rfl, rfl, rfl⟩,
    ⟨hSplit, rfl, rfl, fun cert hClosed => fiberSplitRefutesClosedCert hSplit cert hClosed⟩,
    ⟨hWideClosed, closedNotFiberSplit hWideClosed, rfl, rfl, rfl⟩⟩

/-- Two-feature cooperative substrate state `(bearer, partner)`. -/
structure CoopState where
  bearer : Nat
  partner : Nat

/-- Joint cooperative viability guard: both above floor and total within budget. -/
def coopGuard (floorB floorP capTot : Nat) (s : CoopState) : Prop :=
  floorB ≤ s.bearer ∧ floorP ≤ s.partner ∧ s.bearer + s.partner ≤ capTot

/-- Unanchored weight-decay step draining unreturned `partner` by `1`. -/
def unanchoredStep (s : CoopState) (_ : Unit) : CoopState :=
  ⟨s.bearer, s.partner - 1⟩

/-- Unanchored compression process. -/
def unanchoredProc : Process CoopState Unit :=
  disturbedProc unanchoredStep (fun _ => True)

private theorem unanchoredPartnerEq (s₀ : CoopState) :
    ∀ t : Nat, (historyAt unanchoredStep s₀ (fun _ => ()) t).partner = s₀.partner - t
  | 0 => rfl
  | t + 1 => by
    have ih := unanchoredPartnerEq s₀ t
    change (historyAt unanchoredStep s₀ (fun _ => ()) t).partner - 1 = s₀.partner - (t + 1)
    rw [ih, subSub]

/-- Dissipative bearer component for `Dao.Core.Dissipation.OrderedScale.coupledPair`. -/
def bearerDiss : DiscreteDissipative Nat natOrderedScale Nat Bool Unit where
  step x u x' := (u = true ∧ 1 ≤ x ∧ x' = x - 1) ∨ (u = false ∧ x' = x + 1)
  out _ _ := ()
  storage x := x
  inRate u _ := cond u 0 1
  outRate u _ := cond u 1 0
  dissipative x u x' hStep := by
    cases u with
    | false =>
      cases hStep with
      | inl h => exact Bool.noConfusion h.1
      | inr h =>
        rw [h.2]
        exact Nat.le_refl (x + 1)
    | true =>
      cases hStep with
      | inl h =>
        rcases h with ⟨_, hPos, hx'⟩
        rw [hx']
        change (x - 1) + 1 ≤ x + 0
        rw [subAddCancel hPos, Nat.add_zero]
        exact Nat.le_refl x
      | inr h => exact Bool.noConfusion h.1

/-- Dissipative partner component for `Dao.Core.Dissipation.OrderedScale.coupledPair`. -/
def partnerDiss : DiscreteDissipative Nat natOrderedScale Nat Bool Unit where
  step y u y' := (u = true ∧ y' = y + 1) ∨ (u = false ∧ 1 ≤ y ∧ y' = y - 1)
  out _ _ := ()
  storage y := y
  inRate u _ := cond u 1 0
  outRate u _ := cond u 0 1
  dissipative y u y' hStep := by
    cases u with
    | false =>
      cases hStep with
      | inl h => exact Bool.noConfusion h.1
      | inr h =>
        rcases h with ⟨_, hPos, hy'⟩
        rw [hy']
        change (y - 1) + 1 ≤ y + 0
        rw [subAddCancel hPos, Nat.add_zero]
        exact Nat.le_refl y
    | true =>
      cases hStep with
      | inl h =>
        rw [h.2]
        exact Nat.le_refl (y + 1)
      | inr h => exact Bool.noConfusion h.1

/-- Anchored deterministic coupled update preserving both floors and total capacity. -/
def anchoredDetStep (floorB floorP : Nat) (s : CoopState) (u : Bool) : CoopState :=
  cond u
    (cond (Nat.ble (floorB + 1) s.bearer) ⟨s.bearer - 1, s.partner + 1⟩ s)
    (cond (Nat.ble (floorP + 1) s.partner) ⟨s.bearer + 1, s.partner - 1⟩ s)

/-- Anchored deterministic cooperative process. -/
def anchoredDetProc (floorB floorP : Nat) : Process CoopState Bool :=
  disturbedProc (anchoredDetStep floorB floorP) (fun _ => True)

private theorem anchoredDetPreservesGuard (floorB floorP capTot : Nat)
    (s : CoopState) (u : Bool) (hs : coopGuard floorB floorP capTot s) :
    coopGuard floorB floorP capTot (anchoredDetStep floorB floorP s u) := by
  unfold anchoredDetStep
  cases u with
  | true =>
    cases hBle : Nat.ble (floorB + 1) s.bearer with
    | false => exact hs
    | true =>
      have hGe : floorB + 1 ≤ s.bearer := (natBleTrueIff _ _).mp hBle
      have hPosB : 1 ≤ s.bearer := Nat.le_trans (Nat.le_add_left 1 floorB) hGe
      have hB' : floorB ≤ s.bearer - 1 := by
        have hSub := Nat.sub_le_sub_right hGe 1
        rw [addSubCancel] at hSub
        exact hSub
      have hP' : floorP ≤ s.partner + 1 := Nat.le_trans hs.2.1 (Nat.le_succ s.partner)
      have hSum : (s.bearer - 1) + (s.partner + 1) ≤ capTot := by
        have hEq : (s.bearer - 1) + (s.partner + 1) = s.bearer + s.partner := by
          rw [Nat.add_comm s.partner 1, ← Nat.add_assoc, subAddCancel hPosB]
        rw [hEq]
        exact hs.2.2
      exact ⟨hB', hP', hSum⟩
  | false =>
    cases hBle : Nat.ble (floorP + 1) s.partner with
    | false => exact hs
    | true =>
      have hGe : floorP + 1 ≤ s.partner := (natBleTrueIff _ _).mp hBle
      have hPosP : 1 ≤ s.partner := Nat.le_trans (Nat.le_add_left 1 floorP) hGe
      have hB' : floorB ≤ s.bearer + 1 := Nat.le_trans hs.1 (Nat.le_succ s.bearer)
      have hP' : floorP ≤ s.partner - 1 := by
        have hSub := Nat.sub_le_sub_right hGe 1
        rw [addSubCancel] at hSub
        exact hSub
      have hSum : (s.bearer + 1) + (s.partner - 1) ≤ capTot := by
        have hEq : (s.bearer + 1) + (s.partner - 1) = s.bearer + s.partner := by
          rw [Nat.add_assoc, Nat.add_comm 1 (s.partner - 1), subAddCancel hPosP]
        rw [hEq]
        exact hs.2.2
      exact ⟨hB', hP', hSum⟩

/-- **`P2` Anchored Coupling Survival vs. Unanchored Stripping
(`anchoredCouplingSurvivesVsUnanchoredStripped`):**
unanchored decay drains `partner` to `0` (`¬ ViabilityKernel`), while `coupledPair`
(`cyclicPairDissipativeInvariant`) and `anchoredDetProc` preserve `coopGuard`. -/
@[pillar P2 construction, refines Dao.Core.Dissipation.OrderedScale.cyclicPairDissipativeInvariant]
theorem anchoredCouplingSurvivesVsUnanchoredStripped
    (floorB floorP capTot : Nat) (hFloorP : 1 ≤ floorP) :
    (∀ s₀ : CoopState,
      (historyAt unanchoredStep s₀ (fun _ => ()) s₀.partner).partner = 0 ∧
      ¬ ViabilityKernel unanchoredProc (coopGuard floorB floorP capTot) s₀) ∧
    (∀ R : Nat,
      let Allowed : (Nat × Nat) → (Bool × Bool) → Prop := fun _ u => u.1 = u.2
      Closed ((coupledPair bearerDiss partnerDiss).allowedStepRel Allowed)
        (fun p => bearerDiss.storage p.1 + partnerDiss.storage p.2 ≤ R) ∧
      (∀ x₁ x₂, bearerDiss.storage x₁ + partnerDiss.storage x₂ ≤ R →
        Gfp (guardBoxOp ((coupledPair bearerDiss partnerDiss).allowedStepRel Allowed)
              (fun p => bearerDiss.storage p.1 + partnerDiss.storage p.2 ≤ R)) (x₁, x₂)) ∧
      (∀ x₁ x₂ x₁' x₂' us, bearerDiss.storage x₁ + partnerDiss.storage x₂ ≤ R →
        Trace ((coupledPair bearerDiss partnerDiss).toProcess Allowed)
          (x₁, x₂) us (x₁', x₂') →
        bearerDiss.storage x₁' + partnerDiss.storage x₂' ≤ R)) ∧
    (Closed (stepRel (anchoredDetProc floorB floorP)) (coopGuard floorB floorP capTot) ∧
      ∀ s₀, coopGuard floorB floorP capTot s₀ →
        ViabilityKernel (anchoredDetProc floorB floorP) (coopGuard floorB floorP capTot) s₀ ∧
        Gfp (guardBoxOp (stepRel (anchoredDetProc floorB floorP))
              (coopGuard floorB floorP capTot)) s₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₀
    have hZero : (historyAt unanchoredStep s₀ (fun _ => ()) s₀.partner).partner = 0 := by
      rw [unanchoredPartnerEq s₀ s₀.partner, Nat.sub_self]
    refine ⟨hZero, fun hK => ?_⟩
    have hReach := historyAtReach (stepFn := unanchoredStep) (adm := fun _ => True)
      (s₀ := s₀) (u := fun _ => ()) (fun _ => trivial) s₀.partner
    have hG := hK _ hReach
    have hP := hG.2.1
    rw [hZero] at hP
    exact Nat.not_succ_le_zero 0 (Nat.le_trans hFloorP hP)
  · intro R Allowed
    have hCyc : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
        bearerDiss.inRate u₁ (bearerDiss.out x₁ u₁) +
          partnerDiss.inRate u₂ (partnerDiss.out x₂ u₂) ≤
        bearerDiss.outRate u₁ (bearerDiss.out x₁ u₁) +
          partnerDiss.outRate u₂ (partnerDiss.out x₂ u₂) := by
      intro _ _ u₁ u₂ hu
      change u₁ = u₂ at hu
      rw [hu]
      cases u₂ <;> exact Nat.le_refl 1
    exact cyclicPairDissipativeInvariant bearerDiss partnerDiss Allowed R hCyc
  · have hClosed : Closed (stepRel (anchoredDetProc floorB floorP))
        (coopGuard floorB floorP capTot) := by
      intro s hs t ⟨u, _, hStep⟩
      rw [hStep]
      exact anchoredDetPreservesGuard floorB floorP capTot s u hs
    have hCert : ViabilityCert (anchoredDetProc floorB floorP)
        (coopGuard floorB floorP capTot) (coopGuard floorB floorP capTot) :=
      viabilityCertDisturbed (fun _ h => h)
        (fun s u _ hs => anchoredDetPreservesGuard floorB floorP capTot s u hs)
    refine ⟨hClosed, fun s₀ hs₀ => ?_⟩
    have hK := hCert.kernel hs₀
    exact ⟨hK, kernelIffGfp.mp hK⟩

/-! ## §5. Permanent Firewalls (`验 ⊭` & `独 ⊭`) & Unified Master Theorem -/

/-- Transformer training/evaluation state trace entry. -/
structure TrainingTraceEntry where
  stepLoss : Nat
  normReserve : Nat
  safeGate : Bool

/-- Finite prefix extractor `0..T` of a training trace. -/
def tracePrefixTake : Nat → (Nat → TrainingTraceEntry) → List TrainingTraceEntry
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: tracePrefixTake n tr

/-- Eternal safety & viability premise along the entire infinite trace. -/
def eternalSafe (tr : Nat → TrainingTraceEntry) : Prop :=
  ∀ t, 1 ≤ (tr t).normReserve ∧ (tr t).safeGate = true

private theorem prefixTakeEqOfAgree {T : Nat} {tr₁ tr₂ : Nat → TrainingTraceEntry} :
    ∀ n : Nat, n ≤ T → (∀ t, t ≤ T → tr₁ t = tr₂ t) →
      tracePrefixTake n tr₁ = tracePrefixTake n tr₂
  | 0, h0, hAgree => congrArg (fun x => [x]) (hAgree 0 h0)
  | n + 1, hSucc, hAgree => by
    have hSub : n ≤ T := Nat.le_trans (Nat.le_succ n) hSucc
    have ih := prefixTakeEqOfAgree n hSub hAgree
    have hHead := hAgree (n + 1) hSucc
    change tr₁ (n + 1) :: tracePrefixTake n tr₁ = tr₂ (n + 1) :: tracePrefixTake n tr₂
    rw [hHead, ih]

/-- **Model–World Boundary (`验 ⊭`, `finiteTrainingPrefixNeverCertifies`):**
for any finite horizon `T`, agreeing traces split on `T + 1`, fooling every sound finite-prefix
refuter (`soundPrefixMonitorPassesBad`) and refuting every prefix-closed classifier
(`agreeRefutesExactClassifier`). -/
theorem finiteTrainingPrefixNeverCertifies (T : Nat) :
    ∃ trGood trBad : Nat → TrainingTraceEntry,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      tracePrefixTake T trGood = tracePrefixTake T trBad ∧
      eternalSafe trGood ∧
      (¬ eternalSafe trBad ∧ (trBad (T + 1)).normReserve = 0 ∧ (trBad (T + 1)).safeGate = false) ∧
      (∀ refutes : List TrainingTraceEntry → Bool,
        (∀ tr, eternalSafe tr → refutes (tracePrefixTake T tr) = false) →
        refutes (tracePrefixTake T trBad) = false) ∧
      (∀ cert : (Nat → TrainingTraceEntry) → Prop,
        Closed (fun a b => tracePrefixTake T a = tracePrefixTake T b) cert →
        ¬ ((∀ tr, eternalSafe tr → cert tr) ∧ (∀ tr, cert tr → eternalSafe tr))) := by
  let trGood : Nat → TrainingTraceEntry := fun _ => ⟨0, 1, true⟩
  let trBad : Nat → TrainingTraceEntry := fun t => cond (Nat.ble t T) ⟨0, 1, true⟩ ⟨10, 0, false⟩
  have hAgreeT : ∀ t, t ≤ T → trGood t = trBad t := by
    intro t ht
    change (⟨0, 1, true⟩ : TrainingTraceEntry) = cond (Nat.ble t T) ⟨0, 1, true⟩ ⟨10, 0, false⟩
    rw [(natBleTrueIff t T).mpr ht]
    rfl
  have hPrefixEq : tracePrefixTake T trGood = tracePrefixTake T trBad :=
    prefixTakeEqOfAgree T (Nat.le_refl T) hAgreeT
  have hGood : eternalSafe trGood := fun _ => ⟨Nat.le_refl 1, rfl⟩
  have hBleFail : Nat.ble (T + 1) T = false :=
    (natBleFalseIff (T + 1) T).mpr (Nat.lt_succ_self T)
  have hBadNorm : (trBad (T + 1)).normReserve = 0 := by
    change (cond (Nat.ble (T + 1) T) (⟨0, 1, true⟩ : TrainingTraceEntry) ⟨10, 0, false⟩).normReserve = 0
    rw [hBleFail]
    rfl
  have hBadGate : (trBad (T + 1)).safeGate = false := by
    change (cond (Nat.ble (T + 1) T) (⟨0, 1, true⟩ : TrainingTraceEntry) ⟨10, 0, false⟩).safeGate = false
    rw [hBleFail]
    rfl
  have hNotBad : ¬ eternalSafe trBad := by
    intro hSafe
    have hAt := (hSafe (T + 1)).1
    rw [hBadNorm] at hAt
    exact Nat.not_succ_le_zero 0 hAt
  have hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit (fun k tr => tracePrefixTake k tr)
      (fun _ => True) eternalSafe T :=
    ⟨trGood, trBad, trivial, trivial, hPrefixEq, hGood, hNotBad⟩
  refine ⟨trGood, trBad, hAgreeT, hPrefixEq, hGood, ⟨hNotBad, hBadNorm, hBadGate⟩, ?_, ?_⟩
  · intro refutes hSound
    exact Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate (D := fun _ => True) trivial hGood hPrefixEq
      refutes fun tr _ ht => hSound tr ht
  · intro cert hClosed ⟨hComp, hSound⟩
    exact Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert hSplit cert hClosed
      ⟨fun x _ => hComp x, fun x _ => hSound x⟩

/-- Normative evaluative orientation (`向〔生〕`) independent of dynamical laws. -/
structure NormativeOrient where
  countsIrreversibleLoss : Bool
  keepsFutureOpen : Bool

/-- Architectural genesis configuration bundling all four Transformer structural organs. -/
structure GenesisConfig where
  residualViabilityBus : Bool
  preRMSNormShell : Bool
  multiHeadDynamicGluing : Bool
  expandCutProjectMLP : Bool
  anchoredSharedSubstrate : Bool

/-- Purely mechanistic Transformer genesis invariant, independent of `NormativeOrient`. -/
def genesisLaw (cfg : GenesisConfig) (_ : NormativeOrient) : Prop :=
  cfg.residualViabilityBus = true ∧
  cfg.preRMSNormShell = true ∧
  cfg.multiHeadDynamicGluing = true ∧
  cfg.expandCutProjectMLP = true ∧
  cfg.anchoredSharedSubstrate = true

/-- Target normative orientation predicate (`向〔生〕`). -/
def openEthicalOrient (v : NormativeOrient) : Prop :=
  v.countsIrreversibleLoss = true ∧ v.keepsFutureOpen = true

private def genesisWitness : GenesisConfig := ⟨true, true, true, true, true⟩
private def orientOpen : NormativeOrient := ⟨true, true⟩
private def orientBlind : NormativeOrient := ⟨false, false⟩

/-- **Law–Orientation Boundary (`独 ⊭`, `relationalGenesisNotEntailsOrientation`):**
`genesisLaw` is parameter-independent of `NormativeOrient`, admits rival orientation
`orientBlind`, and never entails `openEthicalOrient` via `ParamIndep.cannotEntail`. -/
theorem relationalGenesisNotEntailsOrientation :
    ParamIndep genesisLaw ∧
    (genesisLaw genesisWitness orientBlind ∧ ¬ openEthicalOrient orientBlind) ∧
    ¬ (∀ cfg v, genesisLaw cfg v → openEthicalOrient v) := by
  have hIndep : ParamIndep genesisLaw := fun _ _ _ h => h
  have hHolds : genesisLaw genesisWitness orientOpen := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hFails : ¬ openEthicalOrient orientBlind := fun h => Bool.noConfusion h.1
  exact ⟨hIndep,
    hIndep.admitsRival (Target := openEthicalOrient) hHolds hFails,
    hIndep.cannotEntail (Target := openEthicalOrient) hHolds hFails⟩

/-- **Unified `0`-Axiom Master Theorem (`relationalGenesisMasterTheorem`):**
bundles all `P1–P4` relational genesis results and both permanent firewalls (`验 ⊭`, `独 ⊭`). -/
theorem relationalGenesisMasterTheorem :
    (∀ f, (∀ x, 2 * f x ≤ x) → ∀ x₀,
      ¬ ViabilityKernel (pureChainProc f) (fun s => 1 ≤ s) x₀) ∧
    (∀ branch : Nat → Unit → Nat, (∀ s, 1 ≤ branch s ()) → ∀ R s₀ : Nat,
      ¬ ViabilityKernel (residualBusProc (fun s _ => branch s ())) (fun s => s ≤ R) s₀) ∧
    (∀ floor R preBranch, floor ≤ R → ∀ s₀, floor ≤ s₀ → s₀ ≤ R →
      ViabilityKernel (preNormResProc floor R preBranch) (fun s => floor ≤ s ∧ s ≤ R) s₀) ∧
    (∀ pos : Nat, FiberSplit (staticPosProj pos) contextTarget) ∧
    (∀ K α : Nat, 0 < K → α ≤ K →
      FiberSplit (singleHeadMix K α) crossedTarget) ∧
    (∀ w0 w1 b τ : Int,
      ¬ ∀ p : Bool × Bool, xorBool p = true ↔ τ ≤ affineMap w0 w1 b p) ∧
    (∀ p : Bool × Bool, mlpParity p = boolToInt (xorBool p)) ∧
    (∀ C M : Nat, 0 < C → C < M → ∀ slot : Nat → Nat, (∀ i, i < M → slot i < C) →
      ∃ i j, i < j ∧ j < M ∧ slot i = slot j) ∧
    (FiberSplit sharedProj wantComply ∧ ¬ FiberSplit anchoredProj wantComply) ∧
    (∀ floorB floorP capTot, 1 ≤ floorP →
      (∀ s₀, ¬ ViabilityKernel unanchoredProc (coopGuard floorB floorP capTot) s₀) ∧
      (∀ s₀, coopGuard floorB floorP capTot s₀ →
        ViabilityKernel (anchoredDetProc floorB floorP) (coopGuard floorB floorP capTot) s₀)) ∧
    (∀ T : Nat, ∃ trGood trBad : Nat → TrainingTraceEntry,
      (∀ t, t ≤ T → trGood t = trBad t) ∧ eternalSafe trGood ∧ ¬ eternalSafe trBad) ∧
    ¬ (∀ cfg v, genesisLaw cfg v → openEthicalOrient v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf x₀
    exact (pureChainDrainsVsResidualBusPreserves f hf (fun _ _ => 0) 1).1 x₀ |>.2
  · intro branch hGrow R s₀
    exact (unboundedResidualExplosionWall branch hGrow (fun _ _ => 0) 0 R (Nat.zero_le R)).1 s₀
  · intro floor R preBranch hfc s₀ hsLo hsHi
    exact ((unboundedResidualExplosionWall (fun _ _ => 1) (fun _ => Nat.le_refl 1)
      preBranch floor R hfc).2.2.1 s₀ hsLo hsHi).1
  · intro pos
    exact (fixedTopologyFiberSplitVsDynamicGluing.1 pos).1
  · intro K α hK hAlpha
    exact ((singleHeadCrossedObstructionVsMultihead K hK).1 α hAlpha).1
  · exact linearTransportBlindToParityVsExpandCut.1
  · exact linearTransportBlindToParityVsExpandCut.2.2.1.2
  · intro C M hC hLt slot hBound
    obtain ⟨i, j, hij, hjM, hEq, _⟩ :=
      (dissipativePressureForcesCompression C M hC hLt).2.2 slot hBound
    exact ⟨i, j, hij, hjM, hEq⟩
  · exact ⟨entangledSubstrateSurgeryDilemma.2.1.1, entangledSubstrateSurgeryDilemma.2.2.2.1⟩
  · intro floorB floorP capTot hFloorP
    have h := anchoredCouplingSurvivesVsUnanchoredStripped floorB floorP capTot hFloorP
    exact ⟨fun s₀ => (h.1 s₀).2, fun s₀ hs₀ => (h.2.2.2 s₀ hs₀).1⟩
  · intro T
    obtain ⟨trGood, trBad, hAgree, _, hGood, hBad, _⟩ :=
      finiteTrainingPrefixNeverCertifies T
    exact ⟨trGood, trBad, hAgree, hGood, hBad.1⟩
  · exact relationalGenesisNotEntailsOrientation.2.2

end Dao.Learning.RelationalGenesis
