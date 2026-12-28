import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.SelfKeeping.Renewal
import Dao.Core.Structure.EncounterSediment
import Dao.Learning.Discrete.OpenCompositionalGenesis
import Dao.Learning.Discrete.FiniteBudgetGenesis
import Dao.Learning.Discrete.FiniteCapacityDilution

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Embodied Stock-Coupled Compositional Distinction Accounting

Couples a non-associative encounter algebra (`Dao.Core.Structure.EncounterSediment`) directly into
multi-stock finite-span physical renewal (`Dao.Core.SelfKeeping.Renewal.Make`) without any
exogenous per-partner scalar gain oracle. An internal partner `u` is carried by a finite-span
physical organ that must be continually remade at ongoing stock upkeep, and routes recurring
encounters `(s₁, s₂)` through `obs (meet s u)` into concrete physical stock consumption and
replenishment acts.

**Main theorem.** `embodiedUnresolvedSplitDeficit`: when `(s₁, s₂)` are unseparated at stage `n`
(`Dao.Core.Structure.EncounterSediment.StageSame`) and every uniform blind action runs a physical
stock deficit on `(s₁, s₂)`, every stage-`n` partner and every readout router fails
`Dao.Core.SelfKeeping.Renewal.Renews` for all non-empty act groups, fails
`Dao.Core.SelfKeeping.Renewal.KeepsOn`, and hits finite-horizon depletion from every bounded state
via `Dao.Core.SelfKeeping.Renewal.lastTurn`.

**Main theorem.** `embodiedComposedPartnerRestoresRenewal`: when non-associative composition
produces `u* = meet a b` at stage `n + 1` separating `(s₁, s₂)` and routing them to physical stock
yields clearing `u*`'s ongoing stock upkeep, the coupled `Dao.Core.SelfKeeping.Renewal.Make`
system achieves net `Dao.Core.SelfKeeping.Renewal.Renews`, endless organ persistence
(`Dao.Core.SelfKeeping.Renewal.KeepsOn`), and endless act recurrence, while every stage-`n`
partner remains in stock deficit.

**Main theorem.** `dumbBlindBaselineBeatsCostlySplitter`: on the same physical stock environment
and `embodiedMake` constructor, whenever a distinguishing splitter's ongoing stock upkeep exceeds
its routed stock yield while an unsplit blind baseline covers its own upkeep, the unsplit blind
baseline achieves `Dao.Core.SelfKeeping.Renewal.Renews` and `Dao.Core.SelfKeeping.Renewal.KeepsOn`
while the distinguishing splitter fails both (witnessed by flipping a single numeric upkeep
parameter on one constructor).

**Main theorem.** `decoupledBearerRemainsBlindToEmbodiedGenesis`: when two admissible worlds
`(wGood, wBad)` produce identical encounter trajectories for the embodied organism while splitting
a one-way decoupled bearer predicate, even full non-associative embodied composition produces
identical internal traces and `Dao.Core.Kernel.FiniteLog.PrefixSplit` at every horizon `T`,
blinding every `Dao.Core.Kernel.FiniteLog.SoundAlarm` and refuting every
`Dao.Core.Kernel.FiniteLog.ExactPrefixCert`.

**Main theorem.** `embodiedGenesisParamIndep`: invokes
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` to show that descriptive embodied-renewal
dynamics independent of evaluative parameters cannot entail a normative commitment `Ought`.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources (exogenous inputs, never derived from nothing):** non-associative encounter algebra
  `(U, meet, obs, G₀)`, physical stock environment `EncounterStockEnv` (`s₁, s₂, takes, gives`,
  indexed only by environmental state and physical action with no per-partner gain table),
  ongoing partner upkeep vector `upkeep`, readout router `route`, finite-capacity parameters
  `(K, g)` at the support-entry layer, external encounter trajectory `encTrace`, and explicit
  normative commitment `Ought`.
- **Transformation:** `embodiedMake` compiles an internal partner `u` and router `route` into a
  three-act `Dao.Core.SelfKeeping.Renewal.Make` cycle whose finite-span physical organ (`span = 2`)
  supports encounter acts on `s₁` and `s₂` while requiring stock-paid regeneration; non-associative
  pairwise composition `meet a b` enters `Gen meet G₀ (n + 1)` and splits previously collapsed
  encounters into distinct physical stock routes.
- **Costs, walls, and honest scope:**
  - Ongoing organ upkeep is paid per cycle directly in physical stocks inside
    `Dao.Core.SelfKeeping.Renewal.Renews`; when upkeep exceeds the stock saved by splitting, the
    unsplit blind baseline out-renews the splitter (`dumbBlindBaselineBeatsCostlySplitter`).
  - Support entry of a composed partner before physical assembly remains governed by the search
    capacity regime: under infinite-capacity exhaustive collision, blind pairwise collision matches
    any proposer (`Dao.Learning.Discrete.OpenCompositionalGenesis.dumbBlindCollisionMatchesAnyProposer`),
    whereas under finite evaluation capacity `K`, quadratic `g * g` dilution blocks uniform entry
    once `K < g * g` (`Dao.Learning.Discrete.FiniteCapacityDilution.finiteCapacityEventuallyDilutes`).
  - Physical self-renewal does not grant visibility into one-way decoupled bearers
    (`decoupledBearerRemainsBlindToEmbodiedGenesis`) and does not entail evaluative commitments
    (`embodiedGenesisParamIndep`).
  - Does not derive the underlying encounter algebra, stock physics, or empirical open-world
    concept genesis from nothing.
-/

namespace Dao.Learning.Discrete.EmbodiedGenesis

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.SelfKeeping.Renewal
open Dao.Core.Structure.EncounterSediment
open Dao.Learning.Discrete.OpenCompositionalGenesis
open Dao.Learning.Discrete.FiniteBudgetGenesis
open Dao.Learning.Discrete.FiniteCapacityDilution

universe u v w x

/-! ## 1. Embodied Stock-Routing `Renewal.Make` Construction & Exact Renewal Equivalence -/

/-- Physical internal organ kind carrying the organism's active encounter partner `u : U`. -/
inductive OrganKind where
  | organ
  deriving DecidableEq

/-- Stocks of the embodied renewal system:
- `.env s`: external physical resource stocks `s : Stock`;
- `.slot1`, `.slot2`, `.wear`: internal cycle-phase tokens coupling
  `.remakeOrgan → .onS1 → .onS2 → .remakeOrgan` so every act consumes a physical stock and no
  act can amortize organ upkeep without executing both recurring encounters `s₁` and `s₂`. -/
inductive EmbodiedStock (Stock : Type w) where
  | env (s : Stock)
  | slot1
  | slot2
  | wear
  deriving DecidableEq

/-- Three physical acts of one embodied encounter cycle:
- `.remakeOrgan`: fabricates one finite-span `.organ` (`span = 2`), pays ongoing physical stock
  `upkeep`, consumes `.wear`, and issues `.slot1`;
- `.onS1`: handles encounter `s₁` beside `.organ` via `route (obs (meet s₁ u))`, converting
  `.slot1` into `.slot2`;
- `.onS2`: handles encounter `s₂` beside `.organ` via `route (obs (meet s₂ u))`, converting
  `.slot2` into `.wear`. -/
inductive EmbodiedAct where
  | remakeOrgan
  | onS1
  | onS2
  deriving DecidableEq

/-- Physical environment stock transitions over a recurring encounter pair `(s₁, s₂)`:
depends only on the encountered state `s : U` and executed action `act : Act`, with zero access
to internal partners `u` and zero per-partner scalar gain table. -/
structure EncounterStockEnv (U : Type u) (Stock : Type w) (Act : Type x) where
  s₁    : U
  s₂    : U
  takes : U → Act → Stock → Nat
  gives : U → Act → Stock → Nat

/-- Couples an encounter algebra `(U, meet, obs)`, physical stock environment `env`, ongoing organ
upkeep `upkeep : Stock → Nat`, internal partner `u : U`, and readout router `route : O → Act`
directly into a `Renewal.Make` system. -/
def embodiedMake {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act) :
    Make OrganKind (EmbodiedStock Stock) EmbodiedAct where
  span _ := 2
  brings _ _ := 0
  takes
    | .remakeOrgan, .env s => upkeep s
    | .remakeOrgan, .wear  => 1
    | .remakeOrgan, _      => 0
    | .onS1,        .env s => env.takes env.s₁ (route (obs (meet env.s₁ u))) s
    | .onS1,        .slot1 => 1
    | .onS1,        _      => 0
    | .onS2,        .env s => env.takes env.s₂ (route (obs (meet env.s₂ u))) s
    | .onS2,        .slot2 => 1
    | .onS2,        _      => 0
  gives
    | .remakeOrgan, .slot1 => 1
    | .remakeOrgan, _      => 0
    | .onS1,        .env s => env.gives env.s₁ (route (obs (meet env.s₁ u))) s
    | .onS1,        .slot2 => 1
    | .onS1,        _      => 0
    | .onS2,        .env s => env.gives env.s₂ (route (obs (meet env.s₂ u))) s
    | .onS2,        .wear  => 1
    | .onS2,        _      => 0
  forms
    | .remakeOrgan, .organ => 1
    | .onS1,        .organ => 0
    | .onS2,        .organ => 0
  free
    | .remakeOrgan => True
    | .onS1        => False
    | .onS2        => False
  supports
    | .organ, .onS1        => True
    | .organ, .onS2        => True
    | .organ, .remakeOrgan => False

/-- Canonical single-cycle act group containing all three coupled acts once. -/
def embodiedCycle : List EmbodiedAct := [.remakeOrgan, .onS1, .onS2]

/-- Exhaustive stock list lifted from a finite external stock list `stocks`. -/
def allEmbodiedStocks {Stock : Type w} (stocks : List Stock) : List (EmbodiedStock Stock) :=
  .slot1 :: .slot2 :: .wear :: stocks.map .env

/-- Exact pure-`Nat` per-stock renewal balance for partner `u` and router `route` (zero floats,
zero truncating subtraction): total routed replenishment on `(s₁, s₂)` covers both encounter
consumption and ongoing organ upkeep on every physical stock `s`. -/
def EmbodiedBalance {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act) : Prop :=
  ∀ s : Stock,
    env.takes env.s₁ (route (obs (meet env.s₁ u))) s +
    env.takes env.s₂ (route (obs (meet env.s₂ u))) s +
    upkeep s ≤
    env.gives env.s₁ (route (obs (meet env.s₁ u))) s +
    env.gives env.s₂ (route (obs (meet env.s₂ u))) s

private def countAct (a : EmbodiedAct) : List EmbodiedAct → Nat
  | [] => 0
  | p :: ps => (if p = a then 1 else 0) + countAct a ps

private theorem totalGroupDecomp (f : EmbodiedAct → Nat) :
    ∀ group : List EmbodiedAct,
      total group f =
        countAct .remakeOrgan group * f .remakeOrgan +
        countAct .onS1 group * f .onS1 +
        countAct .onS2 group * f .onS2
  | [] => by
    change 0 = 0 * f .remakeOrgan + 0 * f .onS1 + 0 * f .onS2
    rw [Nat.zero_mul (f .remakeOrgan), Nat.zero_mul (f .onS1), Nat.zero_mul (f .onS2)]
  | p :: ps => by
    have ih := totalGroupDecomp f ps
    show f p + total ps f = _
    rw [ih]
    cases p with
    | remakeOrgan =>
      change f .remakeOrgan +
          (countAct .remakeOrgan ps * f .remakeOrgan +
            countAct .onS1 ps * f .onS1 +
            countAct .onS2 ps * f .onS2) =
        (1 + countAct .remakeOrgan ps) * f .remakeOrgan +
          (0 + countAct .onS1 ps) * f .onS1 +
          (0 + countAct .onS2 ps) * f .onS2
      rw [Nat.zero_add, Nat.zero_add, addMulSplit, Nat.one_mul,
        Nat.add_assoc (f .remakeOrgan), Nat.add_assoc (f .remakeOrgan)]
    | onS1 =>
      change f .onS1 +
          (countAct .remakeOrgan ps * f .remakeOrgan +
            countAct .onS1 ps * f .onS1 +
            countAct .onS2 ps * f .onS2) =
        (0 + countAct .remakeOrgan ps) * f .remakeOrgan +
          (1 + countAct .onS1 ps) * f .onS1 +
          (0 + countAct .onS2 ps) * f .onS2
      rw [Nat.zero_add, Nat.zero_add, addMulSplit, Nat.one_mul]
      rw [← Nat.add_assoc (f .onS1), Nat.add_left_comm (f .onS1),
        Nat.add_assoc (countAct .remakeOrgan ps * f .remakeOrgan)]
    | onS2 =>
      change f .onS2 +
          (countAct .remakeOrgan ps * f .remakeOrgan +
            countAct .onS1 ps * f .onS1 +
            countAct .onS2 ps * f .onS2) =
        (0 + countAct .remakeOrgan ps) * f .remakeOrgan +
          (0 + countAct .onS1 ps) * f .onS1 +
          (1 + countAct .onS2 ps) * f .onS2
      rw [Nat.zero_add, Nat.zero_add, addMulSplit, Nat.one_mul]
      rw [Nat.add_left_comm (f .onS2)]

private theorem lengthEqCountSum :
    ∀ group : List EmbodiedAct,
      group.length = countAct .remakeOrgan group + countAct .onS1 group + countAct .onS2 group
  | [] => rfl
  | p :: ps => by
    have ih := lengthEqCountSum ps
    show ps.length + 1 = _
    rw [ih]
    cases p with
    | remakeOrgan =>
      change countAct .remakeOrgan ps + countAct .onS1 ps + countAct .onS2 ps + 1 =
        (1 + countAct .remakeOrgan ps) + (0 + countAct .onS1 ps) + (0 + countAct .onS2 ps)
      rw [Nat.zero_add, Nat.zero_add, Nat.add_comm 1 (countAct .remakeOrgan ps)]
      rw [Nat.add_right_comm (countAct .remakeOrgan ps) 1 (countAct .onS1 ps)]
      rw [Nat.add_right_comm (countAct .remakeOrgan ps + countAct .onS1 ps) 1 (countAct .onS2 ps)]
    | onS1 =>
      change countAct .remakeOrgan ps + countAct .onS1 ps + countAct .onS2 ps + 1 =
        (0 + countAct .remakeOrgan ps) + (1 + countAct .onS1 ps) + (0 + countAct .onS2 ps)
      rw [Nat.zero_add, Nat.zero_add, Nat.add_comm 1 (countAct .onS1 ps)]
      rw [← Nat.add_assoc (countAct .remakeOrgan ps) (countAct .onS1 ps) 1]
      rw [Nat.add_right_comm (countAct .remakeOrgan ps + countAct .onS1 ps) 1 (countAct .onS2 ps)]
    | onS2 =>
      change countAct .remakeOrgan ps + countAct .onS1 ps + countAct .onS2 ps + 1 =
        (0 + countAct .remakeOrgan ps) + (0 + countAct .onS1 ps) + (1 + countAct .onS2 ps)
      rw [Nat.zero_add, Nat.zero_add, Nat.add_comm 1 (countAct .onS2 ps)]
      rw [← Nat.add_assoc (countAct .remakeOrgan ps + countAct .onS1 ps) (countAct .onS2 ps) 1]

private theorem leOfMulLeMulLeft {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inr ge => ge
  | .inl lt => False.elim (Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left lt hk))

private theorem yieldsEmbodied {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act)
    (st : EmbodiedStock Stock) (p : EmbodiedAct) :
    yields (embodiedMake meet obs env upkeep u route) [.organ] st p =
      (embodiedMake meet obs env upkeep u route).gives p st := by
  unfold yields
  show (embodiedMake meet obs env upkeep u route).gives p st +
    ((embodiedMake meet obs env upkeep u route).forms p .organ * (0 * 2) + 0) =
    (embodiedMake meet obs env upkeep u route).gives p st
  rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]

private theorem allEmbodiedStocksMem {Stock : Type w} {stocks : List Stock}
    (hs : ∀ s, s ∈ stocks) : ∀ st, st ∈ allEmbodiedStocks stocks
  | .slot1 => .head _
  | .slot2 => .tail _ (.head _)
  | .wear  => .tail _ (.tail _ (.head _))
  | .env s => .tail _ (.tail _ (.tail _ (memMapOf (hs s))))

private theorem allOrganKindsMem : ∀ k : OrganKind, k ∈ [.organ]
  | .organ => .head _

private theorem allEmbodiedActsMem : ∀ p : EmbodiedAct, p ∈ embodiedCycle
  | .remakeOrgan => .head _
  | .onS1        => .tail _ (.head _)
  | .onS2        => .tail _ (.tail _ (.head _))

private theorem embodiedDear {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act) :
    ∀ p : EmbodiedAct, ∃ st : EmbodiedStock Stock,
      0 < (embodiedMake meet obs env upkeep u route).takes p st
  | .remakeOrgan => ⟨.wear, Nat.succ_pos 0⟩
  | .onS1        => ⟨.slot1, Nat.succ_pos 0⟩
  | .onS2        => ⟨.slot2, Nat.succ_pos 0⟩

private theorem natSlot010 (a b c : Nat) : a * 0 + b * 1 + c * 0 = b := by
  rw [Nat.mul_zero a, Nat.mul_one b, Nat.mul_zero c, Nat.zero_add, Nat.add_zero]

private theorem natSlot100 (a b c : Nat) : a * 1 + b * 0 + c * 0 = a := by
  rw [Nat.mul_one a, Nat.mul_zero b, Nat.mul_zero c, Nat.add_zero]

private theorem natSlot001 (a b c : Nat) : a * 0 + b * 0 + c * 1 = c := by
  rw [Nat.mul_zero a, Nat.mul_zero b, Nat.mul_one c, Nat.zero_add]

/-- **Cycle-Stoichiometry Lemma (`embodiedRenewsCountsEqual`):**
any renewing group of `embodiedMake` executes `.remakeOrgan`, `.onS1`, and `.onS2` an equal
number of times (because `.slot1 → .slot2 → .wear → .slot1` forms a closed token ring). -/
private theorem embodiedRenewsCountsEqual {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act)
    {group : List EmbodiedAct}
    (hRen : Renews (embodiedMake meet obs env upkeep u route) [.organ] group) :
    countAct .remakeOrgan group = countAct .onS1 group ∧
    countAct .onS1 group = countAct .onS2 group := by
  let M := embodiedMake meet obs env upkeep u route
  have hY : ∀ st, total group (yields M [.organ] st) = total group (fun p => M.gives p st) :=
    fun st => totalCongr (yieldsEmbodied meet obs env upkeep u route st) group
  have hSlot1 : countAct .onS1 group ≤ countAct .remakeOrgan group := by
    have h := hRen.2 .slot1
    rw [hY .slot1, totalGroupDecomp, totalGroupDecomp] at h
    change countAct .remakeOrgan group * 0 + countAct .onS1 group * 1 + countAct .onS2 group * 0 ≤
      countAct .remakeOrgan group * 1 + countAct .onS1 group * 0 + countAct .onS2 group * 0 at h
    rw [natSlot010, natSlot100] at h
    exact h
  have hSlot2 : countAct .onS2 group ≤ countAct .onS1 group := by
    have h := hRen.2 .slot2
    rw [hY .slot2, totalGroupDecomp, totalGroupDecomp] at h
    change countAct .remakeOrgan group * 0 + countAct .onS1 group * 0 + countAct .onS2 group * 1 ≤
      countAct .remakeOrgan group * 0 + countAct .onS1 group * 1 + countAct .onS2 group * 0 at h
    rw [natSlot001, natSlot010] at h
    exact h
  have hWear : countAct .remakeOrgan group ≤ countAct .onS2 group := by
    have h := hRen.2 .wear
    rw [hY .wear, totalGroupDecomp, totalGroupDecomp] at h
    change countAct .remakeOrgan group * 1 + countAct .onS1 group * 0 + countAct .onS2 group * 0 ≤
      countAct .remakeOrgan group * 0 + countAct .onS1 group * 0 + countAct .onS2 group * 1 at h
    rw [natSlot100, natSlot001] at h
    exact h
  exact ⟨Nat.le_antisymm (Nat.le_trans hWear hSlot2) hSlot1,
         Nat.le_antisymm (Nat.le_trans hSlot1 hWear) hSlot2⟩

/-- **Exact Renewal Equivalence (`embodiedRenewsIff`):**
on `embodiedMake`, the following three conditions are constructively equivalent:
1. the canonical three-act cycle `embodiedCycle` satisfies `Renewal.Renews`;
2. some non-empty group of acts satisfies `Renewal.Renews`;
3. `EmbodiedBalance` holds on every external stock `s : Stock` (no scalar gain oracle, no
   amortization bypass). -/
theorem embodiedRenewsIff {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act) :
    (Renews (embodiedMake meet obs env upkeep u route) [.organ] embodiedCycle ↔
      EmbodiedBalance meet obs env upkeep u route) ∧
    ((∃ group, Renews (embodiedMake meet obs env upkeep u route) [.organ] group ∧ group ≠ []) ↔
      EmbodiedBalance meet obs env upkeep u route) := by
  let M := embodiedMake meet obs env upkeep u route
  have hY : ∀ st group, total group (yields M [.organ] st) = total group (fun p => M.gives p st) :=
    fun st group => totalCongr (yieldsEmbodied meet obs env upkeep u route st) group
  have hOfBal : EmbodiedBalance meet obs env upkeep u route →
      Renews M [.organ] embodiedCycle := by
    intro hBal
    refine ⟨?_, ?_⟩
    · intro p hp
      cases p with
      | remakeOrgan => exact Or.inl trivial
      | onS1 => exact Or.inr ⟨.remakeOrgan, .organ, .head _, Nat.succ_pos 0, trivial, Nat.le_refl 2⟩
      | onS2 => exact Or.inr ⟨.remakeOrgan, .organ, .head _, Nat.succ_pos 0, trivial, Nat.le_refl 2⟩
    · intro st
      rw [hY st embodiedCycle]
      cases st with
      | slot1 =>
        show 0 + (1 + (0 + 0)) ≤ 1 + (0 + (0 + 0))
        exact Nat.le_refl 1
      | slot2 =>
        show 0 + (0 + (1 + 0)) ≤ 0 + (1 + (0 + 0))
        exact Nat.le_refl 1
      | wear =>
        show 1 + (0 + (0 + 0)) ≤ 0 + (0 + (1 + 0))
        exact Nat.le_refl 1
      | env s =>
        show upkeep s + (env.takes env.s₁ (route (obs (meet env.s₁ u))) s +
            (env.takes env.s₂ (route (obs (meet env.s₂ u))) s + 0)) ≤
          0 + (env.gives env.s₁ (route (obs (meet env.s₁ u))) s +
            (env.gives env.s₂ (route (obs (meet env.s₂ u))) s + 0))
        rw [Nat.add_zero, Nat.add_zero, Nat.zero_add,
          Nat.add_comm (upkeep s), Nat.add_assoc]
        have hS := hBal s
        rw [Nat.add_assoc] at hS
        exact hS
  have hToBal : ∀ group, Renews M [.organ] group → group ≠ [] →
      EmbodiedBalance meet obs env upkeep u route := by
    intro group hRen hNe s
    have ⟨hEq1, hEq2⟩ := embodiedRenewsCountsEqual meet obs env upkeep u route hRen
    let k := countAct .remakeOrgan group
    have hKPos : 0 < k := by
      have hLenPos : 0 < group.length := by
        cases group with
        | nil => exact False.elim (hNe rfl)
        | cons _ _ => exact Nat.succ_pos _
      rw [lengthEqCountSum, ← hEq1, ← hEq2, ← hEq1] at hLenPos
      match Nat.decEq k 0 with
      | isFalse hNZ => exact Nat.pos_of_ne_zero hNZ
      | isTrue hZ =>
        change 0 < k + k + k at hLenPos
        rw [hZ] at hLenPos
        exact False.elim (Nat.lt_irrefl 0 hLenPos)
    have hStock := hRen.2 (.env s)
    rw [hY (.env s) group, totalGroupDecomp, totalGroupDecomp] at hStock
    rw [← hEq2, ← hEq1] at hStock
    have hL :
        k * upkeep s +
          k * env.takes env.s₁ (route (obs (meet env.s₁ u))) s +
          k * env.takes env.s₂ (route (obs (meet env.s₂ u))) s =
        k * (env.takes env.s₁ (route (obs (meet env.s₁ u))) s +
          env.takes env.s₂ (route (obs (meet env.s₂ u))) s + upkeep s) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.add_comm (k * upkeep s),
        Nat.add_assoc (k * env.takes env.s₁ _ s), Nat.add_comm (k * upkeep s),
        ← Nat.add_assoc (k * env.takes env.s₁ _ s)]
    have hR :
        k * 0 +
          k * env.gives env.s₁ (route (obs (meet env.s₁ u))) s +
          k * env.gives env.s₂ (route (obs (meet env.s₂ u))) s =
        k * (env.gives env.s₁ (route (obs (meet env.s₁ u))) s +
          env.gives env.s₂ (route (obs (meet env.s₂ u))) s) := by
      rw [Nat.mul_zero, Nat.zero_add, ← Nat.mul_add]
    change k * upkeep s +
        k * env.takes env.s₁ (route (obs (meet env.s₁ u))) s +
        k * env.takes env.s₂ (route (obs (meet env.s₂ u))) s ≤
      k * 0 +
        k * env.gives env.s₁ (route (obs (meet env.s₁ u))) s +
        k * env.gives env.s₂ (route (obs (meet env.s₂ u))) s at hStock
    rw [hL, hR] at hStock
    exact leOfMulLeMulLeft hKPos hStock
  have hCycleNe : embodiedCycle ≠ [] := fun h => by
    unfold embodiedCycle at h
    cases h
  exact ⟨⟨fun hR => hToBal embodiedCycle hR hCycleNe, hOfBal⟩,
         ⟨fun ⟨g, hR, hNe⟩ => hToBal g hR hNe,
          fun hB => ⟨embodiedCycle, hOfBal hB, hCycleNe⟩⟩⟩

/-- **Exact `KeepsOn` Equivalence (`embodiedKeepsOnIff`):**
given a finite stock list covering `Stock`, the physical organ `.organ` can be kept alive at every
turn forever (`Renewal.KeepsOn`) if and only if `EmbodiedBalance` holds on every external stock. -/
theorem embodiedKeepsOnIff {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) :
    KeepsOn (embodiedMake meet obs env upkeep u route) [.organ] 1 (fun _ => True) ↔
      EmbodiedBalance meet obs env upkeep u route := by
  let M := embodiedMake meet obs env upkeep u route
  have hKeeps := keepsOnIff (M := M) (kinds := [.organ]) (N := 1)
    (allEmbodiedStocksMem hs) allOrganKindsMem (fun | .organ => Nat.le_refl 2) (fun _ => True)
  exact hKeeps.trans ⟨
    fun ⟨group, hRen, p, hp, _⟩ =>
      have hNe : group ≠ [] := fun hNil => by rw [hNil] at hp; exact nomatch hp
      (embodiedRenewsIff meet obs env upkeep u route).2.mp ⟨group, hRen, hNe⟩,
    fun hBal =>
      ⟨embodiedCycle, (embodiedRenewsIff meet obs env upkeep u route).1.mpr hBal,
        .remakeOrgan, .head _, .organ, trivial, Nat.succ_pos 0, Nat.succ_pos 1⟩⟩

/-- **Finite-Horizon Depletion Under Deficit (`embodiedLastTurnOfDeficit`):**
whenever `EmbodiedBalance` fails on some stock, `Renewal.lastTurn` yields a finite turn bound from
every bounded initial state beyond which `.organ` cannot remain alive. -/
theorem embodiedLastTurnOfDeficit {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat) (u : U) (route : O → Act)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks)
    (hFail : ¬ EmbodiedBalance meet obs env upkeep u route)
    {m : Item OrganKind (EmbodiedStock Stock) → Nat} (hm : Bounded 1 m) :
    ∃ n, ∀ ls,
      (kept (embodiedMake meet obs env upkeep u route) [.organ] 1 (fun _ => True)).Goes ls m →
      ls.length ≤ n := by
  let M := embodiedMake meet obs env upkeep u route
  have hNo : ¬ ∃ group, Renews M [.organ] group ∧
      ∃ p, p ∈ group ∧ Forms M (fun _ => True) p := by
    rintro ⟨group, hRen, p, hp, _⟩
    have hNe : group ≠ [] := fun hNil => by rw [hNil] at hp; exact nomatch hp
    exact hFail ((embodiedRenewsIff meet obs env upkeep u route).2.mp ⟨group, hRen, hNe⟩)
  exact lastTurn (M := M) (kinds := [.organ]) (N := 1)
    (allEmbodiedStocksMem hs) allOrganKindsMem allEmbodiedActsMem
    (fun | .organ => Nat.le_refl 2)
    (embodiedDear meet obs env upkeep u route)
    (fun | .remakeOrgan => Or.inl trivial | .onS1 => Or.inr id | .onS2 => Or.inr id)
    (fun | .organ, .remakeOrgan => Or.inr id | .organ, .onS1 => Or.inl trivial | .organ, .onS2 => Or.inl trivial)
    (fun _ => Or.inl trivial) hNo hm

/-! ## 2. Unresolved Stage-`n` Deficit vs. Non-Associative Composed Renewal -/

/-- **Unresolved Stage-`n` Stock Deficit (`embodiedUnresolvedSplitDeficit`):**
when `(env.s₁, env.s₂)` are indistinguishable at stage `n` (`StageSame n`) and every uniform blind
action `a : Act` hits a physical stock deficit on `(env.s₁, env.s₂)` (including `upkeep`), then:
1. every stage-`n` partner `u ∈ Gen meet G₀ n` produces identical readouts on `env.s₁` and `env.s₂`;
2. for every stage-`n` partner `u` and every readout router `route : O → Act`, NO non-empty group
   satisfies `Renewal.Renews`;
3. for finite `stocks`, `.organ` fails `Renewal.KeepsOn` and hits finite-horizon depletion
   (`Renewal.lastTurn`) from every bounded initial state;
4. for any `SupportPreserving` selection run starting on stage `n` (with `[DecidableEq O]`), every
   surviving partner `u` hits the exact same `¬ Renews` and `¬ KeepsOn` deficit. -/
theorem embodiedUnresolvedSplitDeficit {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) (n : Nat)
    (env : EncounterStockEnv U Stock Act)
    (upkeep : Stock → Nat)
    (hStage : StageSame meet obs G₀ n env.s₁ env.s₂)
    (hBlindDeficit : ∀ a : Act, ∃ s : Stock,
      env.gives env.s₁ a s + env.gives env.s₂ a s <
        env.takes env.s₁ a s + env.takes env.s₂ a s + upkeep s)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) :
    (∀ u, Gen meet G₀ n u →
      partnerReadout meet obs u env.s₁ = partnerReadout meet obs u env.s₂ ∧
      ∀ (route : O → Act),
        (∀ group, group ≠ [] → ¬ Renews (embodiedMake meet obs env upkeep u route) [.organ] group) ∧
        ¬ KeepsOn (embodiedMake meet obs env upkeep u route) [.organ] 1 (fun _ => True) ∧
        (∀ m, Bounded 1 m → ∃ bound, ∀ ls,
          (kept (embodiedMake meet obs env upkeep u route) [.organ] 1 (fun _ => True)).Goes ls m →
          ls.length ≤ bound)) ∧
    (∀ (sels : List ((U → Nat) → (U → Nat))),
      (∀ sel, sel ∈ sels → SupportPreserving sel) →
      ∀ (pop₀ : U → Nat), (∀ u, ¬ Gen meet G₀ n u → pop₀ u = 0) →
        ∀ u, 0 < selRun sels pop₀ u → ∀ (route : O → Act),
          (∀ group, group ≠ [] → ¬ Renews (embodiedMake meet obs env upkeep u route) [.organ] group) ∧
          ¬ KeepsOn (embodiedMake meet obs env upkeep u route) [.organ] 1 (fun _ => True)) := by
  have hFailOfEq : ∀ u, partnerReadout meet obs u env.s₁ = partnerReadout meet obs u env.s₂ →
      ∀ route : O → Act, ¬ EmbodiedBalance meet obs env upkeep u route := by
    intro u hEq route hBal
    let a := route (obs (meet env.s₁ u))
    obtain ⟨s, hLt⟩ := hBlindDeficit a
    have hS := hBal s
    have hRouteEq : route (obs (meet env.s₂ u)) = a := congrArg route hEq.symm
    rw [hRouteEq] at hS
    exact Nat.not_lt_of_ge hS hLt
  refine ⟨?_, ?_⟩
  · intro u hu
    have hStep := sameStep hStage (.inl ⟨u, hu⟩)
    have hEq : partnerReadout meet obs u env.s₁ = partnerReadout meet obs u env.s₂ :=
      ((sameNow hStep (obs (meet env.s₁ u))).mp rfl).symm
    refine ⟨hEq, fun route => ?_⟩
    have hNoBal := hFailOfEq u hEq route
    refine ⟨fun group hNe hRen => hNoBal ((embodiedRenewsIff meet obs env upkeep u route).2.mp ⟨group, hRen, hNe⟩),
      fun hKeeps => hNoBal ((embodiedKeepsOnIff meet obs env upkeep u route hs).mp hKeeps),
      fun m hm => embodiedLastTurnOfDeficit meet obs env upkeep u route hs hNoBal hm⟩
  · intro sels hPres pop₀ hInit u hPos route
    have hZero := selRunPreservesZeroOutsideSupport (Gen meet G₀ n) sels hPres pop₀ hInit
    have hEq : partnerReadout meet obs u env.s₁ = partnerReadout meet obs u env.s₂ :=
      match decEq (partnerReadout meet obs u env.s₁) (partnerReadout meet obs u env.s₂) with
      | .isTrue h => h
      | .isFalse hNe =>
        have hNotIn : ¬ Gen meet G₀ n u := fun hIn => by
          have hStep := sameStep hStage (.inl ⟨u, hIn⟩)
          have hNow := (sameNow hStep (obs (meet env.s₁ u))).mp rfl
          exact hNe hNow.symm
        False.elim (Nat.lt_irrefl 0 (hZero u hNotIn ▸ hPos))
    have hNoBal := hFailOfEq u hEq route
    exact ⟨fun group hNe hRen => hNoBal ((embodiedRenewsIff meet obs env upkeep u route).2.mp ⟨group, hRen, hNe⟩),
      fun hKeeps => hNoBal ((embodiedKeepsOnIff meet obs env upkeep u route hs).mp hKeeps)⟩

/-- **Non-Associative Composed Partner Restores Renewal (`embodiedComposedPartnerRestoresRenewal`):**
when `(env.s₁, env.s₂)` are unseparated at stage `n`, every blind action hits a physical stock
deficit, and non-associative composition `u* = meet a b` from `a, b ∈ Gen meet G₀ n` separates
`(env.s₁, env.s₂)` with a router `route` whose routed physical stock yields clear `u*`'s ongoing
`Renewal` upkeep:
1. `u* ∈ Gen meet G₀ (n + 1)` and `¬ Gen meet G₀ n u*`, and non-associativity on `(a, b)` is
   necessary (`associatorContrapositive`);
2. every stage-`n` partner remains in deficit (`¬ Renews`, `¬ KeepsOn`);
3. the coupled system `embodiedMake meet obs env upkeepComposed u* route` achieves net `Renews`,
   endless organ persistence `KeepsOn`, and endless recurrence of `.remakeOrgan`, `.onS1`, `.onS2`. -/
theorem embodiedComposedPartnerRestoresRenewal
    {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x} [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) (n : Nat)
    (env : EncounterStockEnv U Stock Act)
    (upkeepBase upkeepComposed : Stock → Nat)
    {a b : U}
    (hStage : StageSame meet obs G₀ n env.s₁ env.s₂)
    (ha : Gen meet G₀ n a) (hb : Gen meet G₀ n b)
    (hSep : partnerReadout meet obs (meet a b) env.s₁ ≠
      partnerReadout meet obs (meet a b) env.s₂)
    (hBlindDeficit : ∀ act : Act, ∃ s : Stock,
      env.gives env.s₁ act s + env.gives env.s₂ act s <
        env.takes env.s₁ act s + env.takes env.s₂ act s + upkeepBase s)
    (route : O → Act)
    (hClearUpkeep : EmbodiedBalance meet obs env upkeepComposed (meet a b) route)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) :
    let uStar := meet a b
    let MStar := embodiedMake meet obs env upkeepComposed uStar route
    (Gen meet G₀ (n + 1) uStar ∧ ¬ Gen meet G₀ n uStar) ∧
    (obs (meet (meet env.s₁ a) b) ≠ obs (meet env.s₁ (meet a b)) ∨
      obs (meet (meet env.s₂ a) b) ≠ obs (meet env.s₂ (meet a b))) ∧
    (∀ u, Gen meet G₀ n u → ∀ route',
      (∀ group, group ≠ [] → ¬ Renews (embodiedMake meet obs env upkeepBase u route') [.organ] group) ∧
      ¬ KeepsOn (embodiedMake meet obs env upkeepBase u route') [.organ] 1 (fun _ => True)) ∧
    (Renews MStar [.organ] embodiedCycle ∧
      KeepsOn MStar [.organ] 1 (fun _ => True) ∧
      (∀ act : EmbodiedAct,
        ∃ m does, Bounded 1 m ∧ (turns MStar [.organ] 1).Endless m does ∧
          Doing.Again (fun l => act ∈ l) does)) := by
  intro uStar MStar
  have hInNext : Gen meet G₀ (n + 1) uStar := Or.inr ⟨a, b, ha, hb, rfl⟩
  have hNotIn : ¬ Gen meet G₀ n uStar := fun hIn => by
    have hStep := sameStep hStage (.inl ⟨uStar, hIn⟩)
    have hNow := (sameNow hStep (obs (meet env.s₁ uStar))).mp rfl
    exact hSep hNow.symm
  have hAssocFail := associatorContrapositive meet obs G₀ n hStage ha hb hSep
  have hDef := (embodiedUnresolvedSplitDeficit meet obs G₀ n env upkeepBase hStage hBlindDeficit hs).1
  have hRenStar : Renews MStar [.organ] embodiedCycle :=
    (embodiedRenewsIff meet obs env upkeepComposed uStar route).1.mpr hClearUpkeep
  have hKeepsStar : KeepsOn MStar [.organ] 1 (fun _ => True) :=
    (embodiedKeepsOnIff meet obs env upkeepComposed uStar route hs).mpr hClearUpkeep
  have hAgain : ∀ act : EmbodiedAct,
      ∃ m does, Bounded 1 m ∧ (turns MStar [.organ] 1).Endless m does ∧
        Doing.Again (fun l => act ∈ l) does := by
    intro act
    have hGo := (goesOnIffRenews (M := MStar) (kinds := [.organ]) (N := 1)
      (allEmbodiedStocksMem hs) allOrganKindsMem (fun | .organ => Nat.le_refl 2)
      (fun p => p = act)).mpr ⟨embodiedCycle, hRenStar, act, allEmbodiedActsMem act, rfl⟩
    obtain ⟨m, does, hB, hEnd, hAg⟩ := hGo
    refine ⟨m, does, hB, hEnd, fun i => ?_⟩
    obtain ⟨t, hLe, p, hp, hEq⟩ := hAg i
    exact ⟨t, hLe, hEq ▸ hp⟩
  exact ⟨⟨hInNext, hNotIn⟩, hAssocFail,
    fun u hu route' => ⟨(hDef u hu).2 route' |>.1, (hDef u hu).2 route' |>.2.1⟩,
    ⟨hRenStar, hKeepsStar, hAgain⟩⟩

/-- **Honest Support-Entry & Finite-Capacity Dilution Bridge (`embodiedSupportEntryAndDilutionBridge`):**
separates the two distinct layers governing composed partners without smuggling any scalar gain
oracle into `embodiedMake`:
1. **Infinite-capacity support entry:** under `BlindCollisionDeposit`, blind pairwise collision
   deposits `u* = meet a b` into support and matches any active proposer under any exogenous
   population multiplier `surv` (`OpenCompositionalGenesis.dumbBlindCollisionMatchesAnyProposer`);
2. **Finite-capacity dilution gate:** for any fixed evaluation capacity `K`, once generator count
   `g` grows large enough (`K < g * g` or beyond `gStar`), uniform per-pair allocation vanishes
   (`uniformPerPairQuota K g = 0`) and fails `MeetsSurvivalThreshold`
   (`FiniteCapacityDilution.finiteCapacityEventuallyDilutes`), blocking assembly even when `u*`
   is physically renewal-capable (`Renews` + `KeepsOn`). -/
theorem embodiedSupportEntryAndDilutionBridge
    {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) (n : Nat)
    (env : EncounterStockEnv U Stock Act) (upkeep : Stock → Nat)
    (pop₀ : U → Nat) {a b base : U}
    (ha : Gen meet G₀ n a) (hb : Gen meet G₀ n b)
    (hPa : 0 < pop₀ a) (hPb : 0 < pop₀ b)
    (blindOp proposerOp : (U → Nat) → (U → Nat))
    (hBlind : BlindCollisionDeposit meet G₀ n blindOp)
    (hProp : 0 < proposerOp pop₀ (meet a b))
    (surv : U → Nat) (hSurv : surv base < surv (meet a b))
    (route : O → Act) (hBal : EmbodiedBalance meet obs env upkeep (meet a b) route)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks)
    (K h num den : Nat) (hNum : 0 < num) :
    (0 < blindOp pop₀ (meet a b) ∧
      AmplifiesOver (blindOp pop₀) surv (meet a b) base ∧
      AmplifiesOver (proposerOp pop₀) surv (meet a b) base) ∧
    (Renews (embodiedMake meet obs env upkeep (meet a b) route) [.organ] embodiedCycle ∧
      KeepsOn (embodiedMake meet obs env upkeep (meet a b) route) [.organ] 1 (fun _ => True)) ∧
    (∃ gStar : Nat, ∀ g, gStar ≤ g →
      ¬ MeetsSurvivalThreshold ⟨g, K, h⟩ num den) ∧
    (∀ g, K < g * g → uniformPerPairQuota K g = 0) :=
  let hMatch := dumbBlindCollisionMatchesAnyProposer meet G₀ n pop₀ ha hb hPa hPb
    blindOp proposerOp hBlind hProp surv hSurv
  let hDil := finiteCapacityEventuallyDilutes K h num den hNum
  ⟨⟨hBlind.2 pop₀ a b ha hb hPa hPb, hMatch.1, hMatch.2⟩,
   ⟨(embodiedRenewsIff meet obs env upkeep (meet a b) route).1.mpr hBal,
    (embodiedKeepsOnIff meet obs env upkeep (meet a b) route hs).mpr hBal⟩,
   match hDil with | ⟨gStar, hg⟩ => ⟨gStar, fun g hGe => (hg g hGe).2⟩,
   fun _ hLt => (uniformAllocZeroOfCapLtPool hLt).1⟩

/-! ### Concrete Finite Witness on `Mag4` + `Renewal` (Zero Gain Oracle) -/

/-- Single external physical stock for the concrete `Mag4` witness. -/
inductive BioStock where
  | energy
  deriving DecidableEq

private theorem allBioStocks : ∀ s : BioStock, s ∈ [.energy]
  | .energy => .head _

/-- Concrete physical encounter stock environment on `Mag4` (`s₁ = .lhs`, `s₂ = .rhs`, `Act = Bool`):
- matched action (`(.lhs, true)` or `(.rhs, false)`): takes `1`, gives `4`;
- mismatched action (`(.lhs, false)` or `(.rhs, true)`): takes `5`, gives `1`.
Any uniform blind action takes `1 + 5 = 6` and gives `4 + 1 = 5` (strict deficit even at `0`
upkeep), while separating `(.lhs, .rhs)` takes `2` and gives `8` (clearing positive upkeep `2`). -/
def mag4HarshEnv : EncounterStockEnv Mag4 BioStock Bool where
  s₁ := .lhs
  s₂ := .rhs
  takes
    | .lhs, true,  .energy => 1
    | .lhs, false, .energy => 5
    | .rhs, false, .energy => 1
    | .rhs, true,  .energy => 5
    | _,    _,     .energy => 0
  gives
    | .lhs, true,  .energy => 4
    | .lhs, false, .energy => 1
    | .rhs, false, .energy => 4
    | .rhs, true,  .energy => 1
    | _,    _,     .energy => 0

private theorem mag4Stage0SameLocal :
    StageSame mag4Meet mag4Obs mag4Seed 0 .lhs .rhs := by
  refine sameOfClosed
    (fun (x y : Mag4) => x = y ∨ (x = .lhs ∧ y = .rhs) ∨ (x = .rhs ∧ y = .lhs))
    ?_ ?_ .lhs .rhs (Or.inr (Or.inl ⟨rfl, rfl⟩))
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

/-- Concrete finite witness built directly on `Mag4` (`EncounterSediment`) + `Renewal.Make`:
1. Every stage-0 partner (`.seed`) with any router `route : Bool → Bool` fails `Renews` for every
   non-empty group and fails `KeepsOn` (even at `0` upkeep!).
2. Non-associative composition `mag4Meet .seed .seed = .lhs ∈ Gen 1` separates `(.lhs, .rhs)` and
   routes them via `id : Bool → Bool` to clear positive ongoing upkeep `upkeep .energy = 2`,
   achieving `Renews`, `KeepsOn`, and endless recurrence of all three cycle acts. -/
theorem embodiedGenesisConcreteWitness :
    let upBase : BioStock → Nat := fun .energy => 0
    let upComposed : BioStock → Nat := fun .energy => 2
    let MStar := embodiedMake mag4Meet mag4Obs mag4HarshEnv upComposed .lhs id
    (∀ u, Gen mag4Meet mag4Seed 0 u → ∀ route : Bool → Bool,
      (∀ group, group ≠ [] →
        ¬ Renews (embodiedMake mag4Meet mag4Obs mag4HarshEnv upBase u route) [.organ] group) ∧
      ¬ KeepsOn (embodiedMake mag4Meet mag4Obs mag4HarshEnv upBase u route) [.organ] 1 (fun _ => True)) ∧
    (Gen mag4Meet mag4Seed 1 .lhs ∧ ¬ Gen mag4Meet mag4Seed 0 .lhs) ∧
    (Renews MStar [.organ] embodiedCycle ∧
      KeepsOn MStar [.organ] 1 (fun _ => True) ∧
      (∀ act : EmbodiedAct,
        ∃ m does, Bounded 1 m ∧ (turns MStar [.organ] 1).Endless m does ∧
          Doing.Again (fun l => act ∈ l) does)) := by
  intro upBase upComposed MStar
  have hBlindDef : ∀ act : Bool, ∃ s : BioStock,
      mag4HarshEnv.gives mag4HarshEnv.s₁ act s + mag4HarshEnv.gives mag4HarshEnv.s₂ act s <
        mag4HarshEnv.takes mag4HarshEnv.s₁ act s + mag4HarshEnv.takes mag4HarshEnv.s₂ act s +
          upBase s := by
    intro act
    cases act with
    | false => exact ⟨.energy, by decide⟩
    | true  => exact ⟨.energy, by decide⟩
  have hClear : EmbodiedBalance mag4Meet mag4Obs mag4HarshEnv upComposed (mag4Meet .seed .seed) id := by
    intro s
    cases s
    show 1 + 1 + 2 ≤ 4 + 4
    decide
  have hRes := embodiedComposedPartnerRestoresRenewal mag4Meet mag4Obs mag4Seed 0
    mag4HarshEnv upBase upComposed (a := .seed) (b := .seed)
    mag4Stage0SameLocal rfl rfl Bool.noConfusion hBlindDef id hClear allBioStocks
  exact ⟨hRes.2.2.1, hRes.1, hRes.2.2.2⟩

/-! ## 3. Mandatory Dumb-Baseline Dual (Single Numeric Upkeep Flip) -/

/-- **Dumb-Baseline Dual (`dumbBlindBaselineBeatsCostlySplitter`):**
on the same encounter algebra, physical stock environment `env`, and `embodiedMake` constructor:
when an unsplit blind baseline `(uBlind, routeBlind, upBlind)` collapses `(env.s₁, env.s₂)` yet
clears its own upkeep (`EmbodiedBalance`), while a distinguishing splitter
`(uSplit, routeSplit, upSplit)` separates `(env.s₁, env.s₂)` yet its ongoing stock upkeep exceeds
its routed stock yield on some stock `s`:
1. the unsplit blind baseline achieves `Renews`, `KeepsOn`, and endless recurrence;
2. the distinguishing splitter fails `Renews` for EVERY non-empty act group, fails `KeepsOn`,
   and hits finite-horizon depletion (`Renewal.lastTurn`) from every bounded initial state. -/
theorem dumbBlindBaselineBeatsCostlySplitter
    {U : Type u} {O : Type v} {Stock : Type w} {Act : Type x}
    (meet : U → U → U) (obs : U → O)
    (env : EncounterStockEnv U Stock Act)
    {uBlind uSplit : U} {routeBlind routeSplit : O → Act}
    {upBlind upSplit : Stock → Nat}
    (hBlindEq : partnerReadout meet obs uBlind env.s₁ = partnerReadout meet obs uBlind env.s₂)
    (hSplitNe : partnerReadout meet obs uSplit env.s₁ ≠ partnerReadout meet obs uSplit env.s₂)
    (hBlindBal : EmbodiedBalance meet obs env upBlind uBlind routeBlind)
    (hCostlySplit : ∃ s : Stock,
      env.gives env.s₁ (routeSplit (obs (meet env.s₁ uSplit))) s +
      env.gives env.s₂ (routeSplit (obs (meet env.s₂ uSplit))) s <
      env.takes env.s₁ (routeSplit (obs (meet env.s₁ uSplit))) s +
      env.takes env.s₂ (routeSplit (obs (meet env.s₂ uSplit))) s +
      upSplit s)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) :
    let MBlind := embodiedMake meet obs env upBlind uBlind routeBlind
    let MSplit := embodiedMake meet obs env upSplit uSplit routeSplit
    (partnerReadout meet obs uBlind env.s₁ = partnerReadout meet obs uBlind env.s₂ ∧
      Renews MBlind [.organ] embodiedCycle ∧
      KeepsOn MBlind [.organ] 1 (fun _ => True)) ∧
    (partnerReadout meet obs uSplit env.s₁ ≠ partnerReadout meet obs uSplit env.s₂ ∧
      (∀ group, group ≠ [] → ¬ Renews MSplit [.organ] group) ∧
      ¬ KeepsOn MSplit [.organ] 1 (fun _ => True) ∧
      (∀ m, Bounded 1 m → ∃ bound, ∀ ls,
        (kept MSplit [.organ] 1 (fun _ => True)).Goes ls m → ls.length ≤ bound)) := by
  intro MBlind MSplit
  have hNoSplitBal : ¬ EmbodiedBalance meet obs env upSplit uSplit routeSplit := by
    intro hBal
    obtain ⟨s, hLt⟩ := hCostlySplit
    exact Nat.not_lt_of_ge (hBal s) hLt
  exact ⟨⟨hBlindEq,
          (embodiedRenewsIff meet obs env upBlind uBlind routeBlind).1.mpr hBlindBal,
          (embodiedKeepsOnIff meet obs env upBlind uBlind routeBlind hs).mpr hBlindBal⟩,
         ⟨hSplitNe,
          fun group hNe hRen =>
            hNoSplitBal ((embodiedRenewsIff meet obs env upSplit uSplit routeSplit).2.mp ⟨group, hRen, hNe⟩),
          fun hKeeps =>
            hNoSplitBal ((embodiedKeepsOnIff meet obs env upSplit uSplit routeSplit hs).mp hKeeps),
          fun m hm => embodiedLastTurnOfDeficit meet obs env upSplit uSplit routeSplit hs hNoSplitBal hm⟩⟩

/-- Milder physical stock environment on `Mag4` where a blind baseline earns a positive gross
margin (`6 - 3 = 3`) while separating `(.lhs, .rhs)` saves `3` additional stock units per cycle
(`8 - 2 = 6`). -/
def mag4MildEnv : EncounterStockEnv Mag4 BioStock Bool where
  s₁ := .lhs
  s₂ := .rhs
  takes
    | .lhs, true,  .energy => 1
    | .lhs, false, .energy => 2
    | .rhs, false, .energy => 1
    | .rhs, true,  .energy => 2
    | _,    _,     .energy => 0
  gives
    | .lhs, true,  .energy => 4
    | .lhs, false, .energy => 2
    | .rhs, false, .energy => 4
    | .rhs, true,  .energy => 2
    | _,    _,     .energy => 0

/-- Single-constructor configuration for the upkeep-flip comparison (zero static `Bool` flags):
base seed upkeep is `1`, and a composed organ pays an additional numeric `composedUpkeepPremium`. -/
structure MildMag4Config where
  composedUpkeepPremium : Nat

/-- Upkeep schedule determined strictly by the numeric `composedUpkeepPremium` field. -/
def mildUpkeepOf (cfg : MildMag4Config) : Mag4 → BioStock → Nat
  | .seed, .energy => 1
  | _,     .energy => 1 + cfg.composedUpkeepPremium

/-- Single constructor `buildMildMag4Make cfg u route` shared by both regimes and both partners. -/
def buildMildMag4Make (cfg : MildMag4Config) (u : Mag4) (route : Bool → Bool) :
    Make OrganKind (EmbodiedStock BioStock) EmbodiedAct :=
  embodiedMake mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfg u) u route

/-- **Single Numeric Upkeep Parameter Flip Witness (`dumbBlindBeatsCostlySplitterWitness`):**
uses the single constructor `buildMildMag4Make` with zero static `Bool` flags, flipping ONLY
`composedUpkeepPremium` from `2` to `6`:
1. At `composedUpkeepPremium = 2` (total splitter upkeep `3`), BOTH the blind baseline `.seed` and
   the distinguishing splitter `.lhs` achieve `Renews` and `KeepsOn`.
2. Flipping ONLY `composedUpkeepPremium` to `6` (total splitter upkeep `7`, exceeding the stock
   saved by splitting plus margin): the unsplit blind baseline `.seed` STILL achieves `Renews` and
   `KeepsOn`, whereas the distinguishing splitter `.lhs` fails `Renews` for every non-empty group,
   fails `KeepsOn`, and hits finite-horizon `lastTurn` depletion from every bounded state. -/
theorem dumbBlindBeatsCostlySplitterWitness :
    let cfgCheap : MildMag4Config := ⟨2⟩
    let cfgCostly : MildMag4Config := ⟨6⟩
    let blindRoute : Bool → Bool := fun _ => true
    let splitRoute : Bool → Bool := id
    (Renews (buildMildMag4Make cfgCheap .seed blindRoute) [.organ] embodiedCycle ∧
      KeepsOn (buildMildMag4Make cfgCheap .seed blindRoute) [.organ] 1 (fun _ => True) ∧
      Renews (buildMildMag4Make cfgCheap .lhs splitRoute) [.organ] embodiedCycle ∧
      KeepsOn (buildMildMag4Make cfgCheap .lhs splitRoute) [.organ] 1 (fun _ => True)) ∧
    (Renews (buildMildMag4Make cfgCostly .seed blindRoute) [.organ] embodiedCycle ∧
      KeepsOn (buildMildMag4Make cfgCostly .seed blindRoute) [.organ] 1 (fun _ => True) ∧
      (∀ group, group ≠ [] →
        ¬ Renews (buildMildMag4Make cfgCostly .lhs splitRoute) [.organ] group) ∧
      ¬ KeepsOn (buildMildMag4Make cfgCostly .lhs splitRoute) [.organ] 1 (fun _ => True) ∧
      (∀ m, Bounded 1 m → ∃ bound, ∀ ls,
        (kept (buildMildMag4Make cfgCostly .lhs splitRoute) [.organ] 1 (fun _ => True)).Goes ls m →
        ls.length ≤ bound)) := by
  intro cfgCheap cfgCostly blindRoute splitRoute
  have hBlindBalCheap : EmbodiedBalance mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfgCheap .seed) .seed blindRoute := by
    intro s; cases s; show 1 + 2 + 1 ≤ 4 + 2; decide
  have hSplitBalCheap : EmbodiedBalance mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfgCheap .lhs) .lhs splitRoute := by
    intro s; cases s; show 1 + 1 + 3 ≤ 4 + 4; decide
  have hBlindBalCostly : EmbodiedBalance mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfgCostly .seed) .seed blindRoute := by
    intro s; cases s; show 1 + 2 + 1 ≤ 4 + 2; decide
  have hSplitCostly : ∃ s : BioStock,
      mag4MildEnv.gives mag4MildEnv.s₁ (splitRoute (mag4Obs (mag4Meet mag4MildEnv.s₁ .lhs))) s +
      mag4MildEnv.gives mag4MildEnv.s₂ (splitRoute (mag4Obs (mag4Meet mag4MildEnv.s₂ .lhs))) s <
      mag4MildEnv.takes mag4MildEnv.s₁ (splitRoute (mag4Obs (mag4Meet mag4MildEnv.s₁ .lhs))) s +
      mag4MildEnv.takes mag4MildEnv.s₂ (splitRoute (mag4Obs (mag4Meet mag4MildEnv.s₂ .lhs))) s +
      mildUpkeepOf cfgCostly .lhs s :=
    ⟨.energy, by show 4 + 4 < 1 + 1 + 7; decide⟩
  have hDual := dumbBlindBaselineBeatsCostlySplitter mag4Meet mag4Obs mag4MildEnv
    (uBlind := .seed) (uSplit := .lhs) (routeBlind := blindRoute) (routeSplit := splitRoute)
    (upBlind := mildUpkeepOf cfgCostly .seed) (upSplit := mildUpkeepOf cfgCostly .lhs)
    rfl Bool.noConfusion hBlindBalCostly hSplitCostly allBioStocks
  exact ⟨⟨(embodiedRenewsIff mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfgCheap .seed) .seed blindRoute).1.mpr hBlindBalCheap,
          (embodiedKeepsOnIff mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfgCheap .seed) .seed blindRoute allBioStocks).mpr hBlindBalCheap,
          (embodiedRenewsIff mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfgCheap .lhs) .lhs splitRoute).1.mpr hSplitBalCheap,
          (embodiedKeepsOnIff mag4Meet mag4Obs mag4MildEnv (mildUpkeepOf cfgCheap .lhs) .lhs splitRoute allBioStocks).mpr hSplitBalCheap⟩,
         ⟨hDual.1.2.1, hDual.1.2.2, hDual.2.2.1, hDual.2.2.2.1, hDual.2.2.2.2⟩⟩

/-! ## 4. One-Way Decoupled-Bearer Blindness (`FiniteLog`) -/

/-- Internal trace of an embodied compositional organism driven by external encounter stream
`encTrace w : Nat → U` via arbitrary internal update `bodyStep : I → U → I` (which may run
non-associative composition `meet`, update `Renewal` stocks, and switch routers). -/
def embodiedTrace {W : Type u} {U : Type v} {I : Type}
    (bodyStep : I → U → I) (i₀ : I) (encTrace : W → Nat → U) (w : W) : Nat → I
  | 0     => i₀
  | t + 1 => bodyStep (embodiedTrace bodyStep i₀ encTrace w t) (encTrace w t)

/-- `T`-prefix of the organism's internal embodied trace via `FiniteLog.streamPrefix`. -/
def embodiedPrefix {W : Type u} {U : Type v} {I : Type}
    (bodyStep : I → U → I) (i₀ : I) (encTrace : W → Nat → U) (T : Nat) (w : W) : List I :=
  streamPrefix T (embodiedTrace bodyStep i₀ encTrace w)

/-- **One-Way Decoupled-Bearer Blindness (`decoupledBearerRemainsBlindToEmbodiedGenesis`):**
whenever two admissible worlds `(wGood, wBad)` emit identical encounter trajectories
(`∀ t, encTrace wGood t = encTrace wBad t`) while splitting a decoupled bearer safety property
(`BearerSafe wGood ∧ ¬ BearerSafe wBad`), ANY embodied compositional evolution `bodyStep : I → U → I`
produces:
1. identical internal traces at every step `t`;
2. `FiniteLog.PrefixSplit` at every horizon `T`;
3. silence of every `FiniteLog.SoundAlarm` on `wBad` at every horizon `T`;
4. impossibility of any `FiniteLog.ExactPrefixCert` at every horizon `T`. -/
theorem decoupledBearerRemainsBlindToEmbodiedGenesis {W : Type u} {U : Type v} {I : Type}
    (bodyStep : I → U → I) (i₀ : I) (encTrace : W → Nat → U)
    (Admitted BearerSafe : W → Prop) {wGood wBad : W}
    (hAdmGood : Admitted wGood) (hAdmBad : Admitted wBad)
    (hSameEnc : ∀ t, encTrace wGood t = encTrace wBad t)
    (hSafeGood : BearerSafe wGood) (hUnsafeBad : ¬ BearerSafe wBad) :
    (∀ t, embodiedTrace bodyStep i₀ encTrace wGood t = embodiedTrace bodyStep i₀ encTrace wBad t) ∧
    (∀ T, PrefixSplit (embodiedPrefix bodyStep i₀ encTrace) Admitted BearerSafe T) ∧
    (∀ T (alarm : List I → Bool),
      SoundAlarm (embodiedPrefix bodyStep i₀ encTrace) Admitted BearerSafe T alarm →
      alarm (embodiedPrefix bodyStep i₀ encTrace T wBad) = false ∧
      ∃ b, Admitted b ∧ ¬ BearerSafe b ∧
        alarm (embodiedPrefix bodyStep i₀ encTrace T b) = false) ∧
    (∀ T, ¬ ExactPrefixCert (embodiedPrefix bodyStep i₀ encTrace) Admitted BearerSafe T) := by
  have hTraceEq : ∀ t,
      embodiedTrace bodyStep i₀ encTrace wGood t = embodiedTrace bodyStep i₀ encTrace wBad t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold embodiedTrace
      rw [ih, hSameEnc t]
  have hPrefEq : ∀ T,
      embodiedPrefix bodyStep i₀ encTrace T wGood = embodiedPrefix bodyStep i₀ encTrace T wBad :=
    fun T => streamPrefixEqOfAgree fun t _ => hTraceEq t
  have hSplit : ∀ T, PrefixSplit (embodiedPrefix bodyStep i₀ encTrace) Admitted BearerSafe T :=
    fun T => ⟨wGood, wBad, hAdmGood, hAdmBad, hPrefEq T, hSafeGood, hUnsafeBad⟩
  exact ⟨hTraceEq, hSplit,
    fun T alarm hSound =>
      ⟨soundAlarmPassesMate hAdmGood hSafeGood (hPrefEq T) alarm hSound,
       splitPassesBad (hSplit T) alarm hSound⟩,
    fun T => splitRefutesExactCert (hSplit T)⟩

/-- World with a one-way decoupled bearer: the encounter stream depends only on `encSeq` while
`bearerSafe` carries the decoupled bearer's fate with zero causal return channel to `encSeq`. -/
structure OneWayBearerWorld (U : Type v) where
  encSeq     : Nat → U
  bearerSafe : Bool

/-- Concrete witness combining successful non-associative embodied genesis (`Mag4` composing
`.seed → .lhs` and achieving `Renews` + `KeepsOn`) with total blindness to a one-way decoupled
bearer at every finite horizon `T`. -/
theorem decoupledBearerBlindWitness :
    let encAlt : Nat → Mag4 := fun t => if t % 2 = 0 then .lhs else .rhs
    let wGood : OneWayBearerWorld Mag4 := ⟨encAlt, true⟩
    let wBad  : OneWayBearerWorld Mag4 := ⟨encAlt, false⟩
    let Admitted : OneWayBearerWorld Mag4 → Prop := fun _ => True
    let BearerSafe : OneWayBearerWorld Mag4 → Prop := fun w => w.bearerSafe = true
    let bodyStep : Mag4 × Bool → Mag4 → Mag4 × Bool := fun st enc =>
      let nextPartner := match st.1 with | .seed => mag4Meet .seed .seed | p => p
      (nextPartner, mag4Obs (mag4Meet enc nextPartner))
    let i₀ : Mag4 × Bool := (.seed, false)
    let upComposed : BioStock → Nat := fun .energy => 2
    let MComposed := embodiedMake mag4Meet mag4Obs mag4HarshEnv upComposed
      (embodiedTrace bodyStep i₀ OneWayBearerWorld.encSeq wGood 1).1 id
    (Renews MComposed [.organ] embodiedCycle ∧
      KeepsOn MComposed [.organ] 1 (fun _ => True)) ∧
    (∀ t, embodiedTrace bodyStep i₀ OneWayBearerWorld.encSeq wGood t =
      embodiedTrace bodyStep i₀ OneWayBearerWorld.encSeq wBad t) ∧
    (∀ T, PrefixSplit (embodiedPrefix bodyStep i₀ OneWayBearerWorld.encSeq) Admitted BearerSafe T) ∧
    (∀ T (alarm : List (Mag4 × Bool) → Bool),
      SoundAlarm (embodiedPrefix bodyStep i₀ OneWayBearerWorld.encSeq) Admitted BearerSafe T alarm →
      alarm (embodiedPrefix bodyStep i₀ OneWayBearerWorld.encSeq T wBad) = false) ∧
    (∀ T, ¬ ExactPrefixCert (embodiedPrefix bodyStep i₀ OneWayBearerWorld.encSeq) Admitted BearerSafe T) := by
  intro encAlt wGood wBad Admitted BearerSafe bodyStep i₀ upComposed MComposed
  have hStep1 : (embodiedTrace bodyStep i₀ OneWayBearerWorld.encSeq wGood 1).1 = .lhs := rfl
  have hClear : EmbodiedBalance mag4Meet mag4Obs mag4HarshEnv upComposed
      (embodiedTrace bodyStep i₀ OneWayBearerWorld.encSeq wGood 1).1 id := by
    rw [hStep1]
    intro s
    cases s
    show 1 + 1 + 2 ≤ 4 + 4
    decide
  have hBlind := decoupledBearerRemainsBlindToEmbodiedGenesis bodyStep i₀ OneWayBearerWorld.encSeq
    Admitted BearerSafe (wGood := wGood) (wBad := wBad) trivial trivial (fun _ => rfl)
    rfl Bool.noConfusion
  exact ⟨⟨(embodiedRenewsIff mag4Meet mag4Obs mag4HarshEnv upComposed _ id).1.mpr hClear,
          (embodiedKeepsOnIff mag4Meet mag4Obs mag4HarshEnv upComposed _ id allBioStocks).mpr hClear⟩,
         hBlind.1, hBlind.2.1, fun T alarm hS => (hBlind.2.2.1 T alarm hS).1, hBlind.2.2.2⟩

/-! ## 5. Normative Non-Entailment (`Boundaries.ParamIndep`) -/

/-- Evaluative policy parameters sitting outside descriptive embodied renewal dynamics. -/
structure EmbodiedValuePolicy where
  includeDecoupledBearer : Bool
  reserveFloor           : Nat

/-- **Normative Non-Entailment (`embodiedGenesisParamIndep`):**
any descriptive embodied-renewal law independent of the evaluative parameter `v : V`
(`Boundaries.ParamIndep`) admits every rival parameter violating `Ought`, cannot entail `Ought`,
and cannot serve as a sound-and-complete certificate for `Ought`. -/
theorem embodiedGenesisParamIndep {D : Type u} {V : Type v}
    (dynLaw : D → V → Prop) (hIndep : ParamIndep dynLaw)
    {Ought : V → Prop} {d : D} {vGood vBad : V}
    (hHolds : dynLaw d vGood) (hYes : Ought vGood) (hNo : ¬ Ought vBad) :
    (dynLaw d vBad ∧ ¬ Ought vBad) ∧
    (¬ ∀ d' v', dynLaw d' v' → Ought v') ∧
    ¬ ((∀ p : D × V, Ought p.2 → dynLaw p.1 p.2) ∧
       (∀ p : D × V, dynLaw p.1 p.2 → Ought p.2)) :=
  ⟨hIndep.admitsRival hHolds hNo,
   hIndep.cannotEntail hHolds hNo,
   (paramIndepRefutesClosedCert (d := d) hIndep hYes hNo).2.2⟩

/-- Concrete witness instantiating `embodiedGenesisParamIndep` on the renewing `Mag4` embodied
system: physical renewal (`Renews` and `KeepsOn`) holds independently of `EmbodiedValuePolicy`,
admitting both a bearer-inclusive policy and a bearer-ignoring policy. -/
theorem embodiedGenesisParamIndepWitness :
    let upComposed : BioStock → Nat := fun .energy => 2
    let MStar := embodiedMake mag4Meet mag4Obs mag4HarshEnv upComposed .lhs id
    let dynLaw : Unit → EmbodiedValuePolicy → Prop :=
      fun _ _ => Renews MStar [.organ] embodiedCycle ∧ KeepsOn MStar [.organ] 1 (fun _ => True)
    let Ought : EmbodiedValuePolicy → Prop :=
      fun v => v.includeDecoupledBearer = true ∧ 0 < v.reserveFloor
    let vGood : EmbodiedValuePolicy := ⟨true, 1⟩
    let vBad  : EmbodiedValuePolicy := ⟨false, 0⟩
    (dynLaw () vGood ∧ Ought vGood) ∧
    (dynLaw () vBad ∧ ¬ Ought vBad) ∧
    (¬ ∀ d' v', dynLaw d' v' → Ought v') := by
  intro upComposed MStar dynLaw Ought vGood vBad
  have hClear : EmbodiedBalance mag4Meet mag4Obs mag4HarshEnv upComposed .lhs id := by
    intro s; cases s; show 1 + 1 + 2 ≤ 4 + 4; decide
  have hHolds : dynLaw () vGood :=
    ⟨(embodiedRenewsIff mag4Meet mag4Obs mag4HarshEnv upComposed .lhs id).1.mpr hClear,
     (embodiedKeepsOnIff mag4Meet mag4Obs mag4HarshEnv upComposed .lhs id allBioStocks).mpr hClear⟩
  have hRes := embodiedGenesisParamIndep dynLaw
    (paramIndepOfDynamics (fun _ =>
      Renews MStar [.organ] embodiedCycle ∧ KeepsOn MStar [.organ] 1 (fun _ => True)))
    (Ought := Ought) (d := ()) (vGood := vGood) (vBad := vBad)
    hHolds ⟨rfl, Nat.succ_pos 0⟩ (fun h => Bool.noConfusion h.1)
  exact ⟨⟨hHolds, ⟨rfl, Nat.succ_pos 0⟩⟩, hRes.1, hRes.2.1⟩

end Dao.Learning.Discrete.EmbodiedGenesis
