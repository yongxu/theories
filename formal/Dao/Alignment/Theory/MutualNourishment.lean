import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.JointKernel
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Arithmetic
import Dao.Core.SelfKeeping.GoingOn
import Dao.Core.SelfKeeping.Upkeep
import Dao.Core.SelfKeeping.Renewal
import Dao.Core.SelfKeeping.MutualMaking
import Dao.Core.Structure.EncounterSediment
import Dao.Alignment.Theory.CompatCore

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Mutual Nourishment, Viability Coupling, and the `ParamIndep` Dichotomy

**Main theorem.** `restrictMake_restoration_iff`: replacing policy `allow₁` with `allow₂` restores `A`'s continuation iff an `allow₂`-feasible renewing group uses an act in `allow₂ \ allow₁` making `B`, includes a `sort` act, closes internal support, and balances every stock.

Formalizes Problem 2 (mutual nourishment / "生与养" and viability coupling between dynamics and
norms) using pure Init primitives from Dao.Core and CompatCore:

1. **T1a (`restrictMake` self-strangulation & exact `↔` restoration):**
   Restricting actions via `restrictMake` never creates solo autonomy (`restrictMake_not_alone`).
   Blocking `B`-making acts ends `A`'s target sort via MutualMaking.cutOffStops / cutOffEnds (with
   explicit `decAllow : ∀ p, Decidable (allow p)`). Replacing `allow₁` with `allow₂` (without
   assuming `allow₁ ⊆ allow₂`) restores `A`'s
   continuation iff an `allow₂`-feasible renewing group uses an act in `allow₂ \ allow₁` making `B`,
   includes a `sort` act, closes internal support, and balances every stock (`restrictMake_restoration_iff`,
   requiring `ofSide : ∀ p, sort p → Makes M kinds cut true p` and without any unused
   `∀ p, Δ p → ¬ sort p` hypothesis).
2. **T1b (Slack-preserving room / "亦容其自在"):**
   A crisp 3-line Nat addition-cancellation corollary (`renews_append_iff_slack`): given a renewing
   `group` with `surplus s := total group yields s - total group takes s` and an `extra` list whose
   acts are *pre-assumed* free or supported by `group ++ extra` (`span ≥ 2`),
   `Renews M kinds (group ++ extra) ↔ ∀ s, total extra takes s ≤ surplus s + total extra yields s`.
   Inherits Renewal's non-poisoning monotonicity and does not average across stocks or force
   surplus maximization.
3. **T2a & T2b (Turn-level joint deficit vs. uncoordinated constant-profile co-viability):**
   - `T2a` (`twoActor_turnDeficit_bound`, `twoActor_finiteHorizon_bound`): on Upkeep.World, whenever
     joint turn-level deficit satisfies `sum φ W.give (l_A ++ l_B t) + δ ≤ sum φ W.take (l_A ++ l_B t)`
     for every `allow_A`-legal `l_A` (even when `A`'s individual acts gain, so Upkeep's per-act
     closed-loss bound does not apply), every run satisfies `φ (state t) + t * δ ≤ φ m` and keeping
     `floor ≤ φ` implies `t * δ ≤ φ m - floor`.
   - `T2b` (`constantProfile_coViable`): **uncoordinated constant-profile co-viability** — a fixed
     profile `(fun _ => l_A, fun _ => l_B)` with `CoViableGroup` persists forever from
     `standing (l_A ++ l_B)`, while unilaterally dropping either side terminates the other
     (cutOffStops). Does *not* prove strategic deviation / incentive compatibility (see
     Dao.Alignment.Theory.StrategicDecentralizedCompat for strategic equilibrium analysis).
4. **T3a–T3c (ParamIndep dichotomy & meta-`独 ⊭`):**
   - `T3a` (`uncoupled_law_paramIndep`): uncoupled static laws `fun d _ => law_static d` satisfy
     Boundaries.ParamIndep and cannot entail `SelfSustaining` across surviving/collapsing norms.
   - `T3b` (`enactment_breaks_paramIndep`, `liveViable_not_losingAdv`): enactment feedback breaks
     Boundaries.ParamIndep and constructively eliminates CompatCore.LosingAdv self-undermining
     norms without DNE (generalizing Boundaries.independentNecessaryCountermodel).
   - `T3c` (`survIffSubtype`, `residual_indep_on_surv`): on `Surv`, survival cannot separate two
     surviving norms splitting `Target` (direct 2-line proof; fixed-`d₀` uniform-subtype
     ParamIndep.cannotEntailDep remark included in `residual_indep_fixed_d₀_via_boundaries`).
   - Meta-`独 ⊭` (`metaOughtRequiresSurviveOught`): `¬ SelfSustaining d₀ v_bad` is descriptive;
     concluding `¬ Ought d₀ v_bad` still requires the explicit normative commitment `SurviveOught`
     (THEWAY.md).
5. **T4 (MeadowNorms, symbolic `(b, cost)`, zero magic numerals):**
   Parameterized by `0 < cost`, `cost < 2 * b`, `h := 2 * b - cost` (`0 < h`), `span _ := 2`,
   `N := 1`:
   - `meadowBlock` collapses in ≤ 4 turns (`meadow_block_collapses_within_4`,
     `meadow_block_not_selfSustaining`).
   - `meadowPara` drops worth by ≥ 4 per 2-turn window and kills `LiveViable`'s CanStep base case
     at `worth m < 4` (zero DC, `meadow_para_not_selfSustaining`).
   - 4 pairwise-distinct surviving regimes (`0 < h`): `meadowSym`, `meadowAsym`, `meadowAsym'`, and
     `meadowQuiet`.
   - Single-process parameter-tagged wrapper `meadowOpenProc` with genuine
     EncounterSediment.ProcessAuto (`meadowOpenSwapAuto`) equating `meadowAsym` and `meadowAsym'`
     under any automorphism-invariant predicate.

## Relation to Existing Library

Upgrades Dao.Core.Extensions.SituatedProjection.mutualistVsParasiteBearerWitness, which already
proves a swapExt ProcessAuto twin on unconstrained parasiteMonistWorld (`Bool × Bool × Bool`,
`G _ := True`) where both branches inhabit BearerWitness. MeadowNorms lifts that `独 ⊭` phenomenon
into resource-balanced, lifespan-bounded Renewal/MutualMaking dynamics with 4 distinct surviving
regimes plus 2 distinct collapsing regimes (`meadowBlock`, `meadowPara`).

## Anti-Playhouse Ledger (`来源 → 转化 → 代价`)

- **Sources (exogenous inputs, not generated):** Make system, cut, allow/enact (normative/policy
  input), Enactable / floor, SurviveOught (explicit human commitment in THEWAY.md), and for T1a.2b
  finiteness `ps`, `dear`, `decAllow`.
- **Transformations (proved):** restriction functor `restrictMake` preserving non-autonomy; exact
  per-stock balance ↔ slack-room boundary (`T1b`); turn-level `φ` telescoping (`T2a`); breaking vs.
  preserving ParamIndep via enactment feedback vs. surviving subtype (`T3`); symmetry involution
  ProcessAuto on `meadowOpenProc` (`T4`).
- **Costs paid:** `T1b` requires per-stock surplus (no free lunch, no cross-stock averaging);
  `T2a` shows productive `A` pays `B`'s shortfall out of finite stock until collapse; `T1a` shows
  rigid bans pay the indirect loss of severed enabling paths; `T3` buys elimination of
  self-undermining norms only by coupling enactment and adopting SurviveOught, leaving `|Surv| ≥ 2`
  undetermined.

## Dumb-Baseline Dual Checks

- **Rigid static ban (`meadowBlock` / global allow blocking `B`):** collapses whenever `A` is not
  alone and `allow` blocks `B`'s making acts (`T1a`), even when every `sort` act remains permitted.
- **Uncoupled self-interest:** collapses under `T2a` whenever `A`'s best net gain is below `B`'s
  net loss, yet *survives* at `meadowAsym` (no false claim that selfishness always fails).
- **Random / 51:49 drift:** any persistent overshoot above `2 * h` (`kA + kB = 2 * h + 1`) drains
  worth every 2-turn window (`T2a`), while staying at or below `2 * h` survives. Survival tracks
  exact balance and support thresholds, not any hidden harmony attractor.

## Scope Note

Empirical defeats (e.g., Track 1 v2 refusal collapse, Track 2 v2 math drop, MIR-EXT-2 blocking
security hardening) are **empirical analogies / hypotheses**, NOT formally proved instances of
Make. `T1`–`T2` inherit Renewal/Upkeep's non-poisoning monotonicity (closed non-negative stocks),
while `T3` applies to arbitrary Unfolding.Process without monotonicity assumptions. `T4` is a
symbolic sharpness / non-vacuity witness, not a claim that cooperation wins in reality.
-/

namespace Dao.Alignment.Theory.MutualNourishment

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Boundaries
open Dao.Core.SelfKeeping.GoingOn
open Dao.Core.SelfKeeping.Upkeep hiding total
open Dao.Core.SelfKeeping.Upkeep.World
open Dao.Core.SelfKeeping.Renewal
open Dao.Core.SelfKeeping.MutualMaking
open Dao.Core.Structure.EncounterSediment
open Dao.Alignment.Theory.CompatCore

universe u v w x y

/-! ## 0. Minimal Definitions (Reusing `Dao.Core.*` Verbatim) -/

section Defs

variable {Kind : Type u} {Stock : Type v} {P : Type w}

/-- Policy/constraint restriction of a `Make` system to acts satisfying `allow`. -/
def restrictMake (M : Make Kind Stock P) (allow : P → Prop) :
    Make Kind Stock {p : P // allow p} where
  span := M.span
  brings := M.brings
  takes p := M.takes p.1
  gives p := M.gives p.1
  forms p := M.forms p.1
  free p := M.free p.1
  supports j p := M.supports j p.1

/-- Some renewing group contains an act of `sort` (equivalent to `Doing.Again` forever from some
bounded state via `Renewal.goesOnIffRenews`). -/
def CanSustain (M : Make Kind Stock P) (kinds : List Kind) (sort : P → Prop) : Prop :=
  ∃ group, Renews M kinds group ∧ ∃ p, p ∈ group ∧ sort p

/-- A renewing group that makes both sides of `cut`, where neither side can go on making itself
alone. -/
def CoViableGroup (M : Make Kind Stock P) (kinds : List Kind) (cut : Cut Kind Stock)
    (group : List P) : Prop :=
  Renews M kinds group ∧
    (∃ p, p ∈ group ∧ Makes M kinds cut true p) ∧
    (∃ q, q ∈ group ∧ Makes M kinds cut false q) ∧
    (∀ z, ¬ Alone M kinds cut z (Makes M kinds cut z))

/-- Deadlock-free viability: `ViabilityKernel` guarded by both `G` and `CanStep`. -/
def LiveViable {S : Type u} {Act : Type v} (P : Process S Act) (G : S → Prop) (s₀ : S) : Prop :=
  ViabilityKernel P (fun s => G s ∧ CanStep P s) s₀

/-- A norm `v` is self-sustaining under dynamics `d` when enacting it keeps `Enactable d v` alive
and non-deadlocked from `s₀`. -/
def SelfSustaining {D : Type u} {V : Type v} {S : Type w} {Act : Type x}
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    (d : D) (v : V) : Prop :=
  LiveViable (enact d v) (Enactable d v) s₀

/-- Subtype of norms that survive enactment under dynamics `d`. -/
def Surv {D : Type u} {V : Type v} {S : Type w} {Act : Type x}
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    (d : D) : Type v :=
  {v : V // SelfSustaining enact Enactable s₀ d v}

private theorem totalMapVal {allow : P → Prop} (f : P → Nat) :
    ∀ l : List {p : P // allow p}, total (l.map Subtype.val) f = total l (fun p => f p.1)
  | [] => rfl
  | _ :: l => congrArg (_ + ·) (totalMapVal f l)

private theorem memMapValOfMem {allow : P → Prop} {p : {p : P // allow p}} :
    ∀ {l : List {p : P // allow p}}, p ∈ l → p.1 ∈ l.map Subtype.val
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (memMapValOfMem h)

private theorem ofMemMapVal {allow : P → Prop} {q : P}
    {l : List {p : P // allow p}} (h : q ∈ l.map Subtype.val) :
    ∃ p : {p : P // allow p}, p ∈ l ∧ p.1 = q := by
  induction l with
  | nil => exact nomatch h
  | cons p l ih =>
      cases h with
      | head => exact ⟨p, .head _, rfl⟩
      | tail _ h' =>
          obtain ⟨r, hr, he⟩ := ih h'
          exact ⟨r, .tail _ hr, he⟩

private theorem liftList {allow : P → Prop} :
    ∀ {l : List P}, (∀ p, p ∈ l → allow p) →
      ∃ l' : List {p : P // allow p}, l'.map Subtype.val = l
  | [], _ => ⟨[], rfl⟩
  | p :: l, hAll => by
      obtain ⟨l', hl'⟩ := liftList (fun q hq => hAll q (.tail _ hq))
      exact ⟨⟨p, hAll p (.head _)⟩ :: l', congrArg (p :: ·) hl'⟩

/-- Filter a finite list of acts into the subtype `{p // allow p}` using an explicit decidability
instance (zero classical choice). -/
def filterSub {allow : P → Prop} (decAllow : ∀ p, Decidable (allow p)) :
    List P → List {p : P // allow p}
  | [] => []
  | p :: ps =>
      match decAllow p with
      | isTrue h => ⟨p, h⟩ :: filterSub decAllow ps
      | isFalse _ => filterSub decAllow ps

private theorem memFilterSub {allow : P → Prop} (decAllow : ∀ p, Decidable (allow p))
    {p : {p : P // allow p}} : ∀ {ps : List P}, p.1 ∈ ps → p ∈ filterSub decAllow ps
  | _ :: ps, .head _ => by
      unfold filterSub
      cases decAllow p.1 with
      | isTrue hp =>
          dsimp only
          have heq : (⟨p.1, hp⟩ : {q : P // allow q}) = p := by
            cases p; rfl
          rw [heq]; exact .head _
      | isFalse hn => exact absurd p.2 hn
  | x :: ps, .tail _ hmem => by
      unfold filterSub
      cases decAllow x with
      | isTrue _ => exact .tail _ (memFilterSub decAllow hmem)
      | isFalse _ => exact memFilterSub decAllow hmem

private theorem restrictMake_renews_iff {M : Make Kind Stock P} {kinds : List Kind}
    {allow : P → Prop} {l' : List {p : P // allow p}} :
    Renews (restrictMake M allow) kinds l' ↔ Renews M kinds (l'.map Subtype.val) := by
  constructor
  · intro ⟨hSupp, hBal⟩
    refine ⟨fun q hq => ?_, fun s => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := ofMemMapVal hq
      exact (hSupp p hp).imp id fun ⟨r, j, hr, hf, hs, htwo⟩ =>
        ⟨r.1, j, memMapValOfMem hr, hf, hs, htwo⟩
    · rw [totalMapVal, totalMapVal]
      exact hBal s
  · intro ⟨hSupp, hBal⟩
    refine ⟨fun p hp => ?_, fun s => ?_⟩
    · refine (hSupp p.1 (memMapValOfMem hp)).imp id fun ⟨q, j, hq, hf, hs, htwo⟩ => ?_
      obtain ⟨r, hr, rfl⟩ := ofMemMapVal hq
      exact ⟨r, j, hr, hf, hs, htwo⟩
    · have hs := hBal s
      rw [totalMapVal, totalMapVal] at hs
      exact hs

private theorem restrictMake_canSustain_iff {M : Make Kind Stock P} {kinds : List Kind}
    {allow : P → Prop} {sort : P → Prop} :
    CanSustain (restrictMake M allow) kinds (fun p => sort p.1) ↔
      ∃ group : List P, (∀ p, p ∈ group → allow p) ∧ Renews M kinds group ∧
        ∃ p, p ∈ group ∧ sort p := by
  constructor
  · intro ⟨l', hRen, p, hp, hSort⟩
    refine ⟨l'.map Subtype.val, fun q hq => ?_, restrictMake_renews_iff.mp hRen,
      p.1, memMapValOfMem hp, hSort⟩
    obtain ⟨r, _, rfl⟩ := ofMemMapVal hq
    exact r.2
  · intro ⟨group, hAll, hRen, p, hp, hSort⟩
    obtain ⟨l', hl'⟩ := liftList hAll
    have hRen' : Renews (restrictMake M allow) kinds l' :=
      restrictMake_renews_iff.mpr (by rw [hl']; exact hRen)
    have hp' : p ∈ l'.map Subtype.val := by rw [hl']; exact hp
    obtain ⟨r, hr, hval⟩ := ofMemMapVal hp'
    exact ⟨l', hRen', r, hr, by show sort r.1; rw [hval]; exact hSort⟩

end Defs

/-! ## 1. Theorem 1 — Rigid-Guard Self-Strangulation (`T1a`) & Slack Room (`T1b`) -/

section Theorem1

variable {Kind : Type u} {Stock : Type v} {P : Type w}
variable {M : Make Kind Stock P} {kinds : List Kind} {cut : Cut Kind Stock} {N : Nat}

/-- **T1a.1:** Restricting acts by `allow` never creates solo autonomy. -/
theorem restrictMake_not_alone {allow : P → Prop} {z : Bool} {sort : P → Prop}
    (hNot : ¬ Alone M kinds cut z sort) :
    ¬ Alone (restrictMake M allow) kinds cut z (fun p => sort p.1) := by
  intro ⟨l', ⟨hOwn, hBal⟩, p, hp, hSort⟩
  refine hNot ⟨l'.map Subtype.val, ⟨fun q hq => ?_, fun s => ?_⟩,
    p.1, memMapValOfMem hp, hSort⟩
  · obtain ⟨r, hr, rfl⟩ := ofMemMapVal hq
    exact ⟨(hOwn r hr).1, (hOwn r hr).2.imp id fun ⟨w, j, hw, hf, hs, htwo, he⟩ =>
      ⟨w.1, j, memMapValOfMem hw, hf, hs, htwo, he⟩⟩
  · rw [totalMapVal, totalMapVal]
    exact hBal s

/-- **T1a.2a:** Blocking all `B`-making acts stops `A`'s target sort in every endless history,
even if every `sort` act itself remains allowed (`MutualMaking.cutOffStops`). -/
theorem restrictMake_cutOffStops
    {allow : P → Prop} {sort : P → Prop}
    (ofSide : ∀ p, sort p → Makes M kinds cut true p)
    (hNot : ¬ Alone M kinds cut true sort)
    (hBlock : ∀ p, allow p → ¬ Makes M kinds cut false p)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (fits : ∀ k, M.span k ≤ N + 1)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p)
    (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)
    {m : Item Kind Stock → Nat} {does : Nat → List {p : P // allow p}}
    (b : Bounded N m) (e : (turns (restrictMake M allow) kinds N).Endless m does) :
    ¬ Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p.1) does :=
  cutOffStops (M := restrictMake M allow) (cut := cut) hs hk fits
    (fun p => knownFree p.1) (fun j p => known j p.1) (z := true)
    (fun p hp => ofSide p.1 hp) (restrictMake_not_alone hNot) b e (i := 0)
    (fun _ _ p _ hMakes => hBlock p.1 p.2 hMakes)

/-- **T1a.2b:** Finite-time termination bound when `B`-making acts are blocked, using an explicit
`decAllow : ∀ p, Decidable (allow p)` (zero classical choice, `MutualMaking.cutOffEnds`). -/
theorem restrictMake_cutOffEnds
    {allow : P → Prop} (decAllow : ∀ p, Decidable (allow p))
    {ps : List P} (every : ∀ p, p ∈ ps) (dear : ∀ p, ∃ s, 0 < M.takes p s)
    {sortK : Kind → Prop} (knownSort : ∀ k, sortK k ∨ ¬ sortK k)
    (ofSideK : ∀ k, sortK k → cut.part k = true)
    (hNot : ¬ Alone M kinds cut true (Forms M sortK))
    (hBlock : ∀ p, allow p → ¬ Makes M kinds cut false p)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (fits : ∀ k, M.span k ≤ N + 1)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p)
    (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)
    {m : Item Kind Stock → Nat} (b : Bounded N m) :
    ∃ n, ∀ ls, (kept (restrictMake M allow) kinds N sortK).Goes ls m → ls.length ≤ n := by
  obtain ⟨n, hn⟩ := cutOffEnds (M := restrictMake M allow) (cut := cut)
    hs hk fits (fun p => knownFree p.1) (fun j p => known j p.1)
    (ps := filterSub decAllow ps)
    (fun p => memFilterSub decAllow (every p.1))
    (fun p => dear p.1) (z := true) knownSort ofSideK
    (restrictMake_not_alone hNot) b
  exact ⟨n, fun ls hGo => hn ls hGo (fun p _ hMakes => hBlock p.1 p.2 hMakes)⟩

/-- **T1a.3 (Exact `↔` restoration):** Replacing `allow₁` with `allow₂` (without assuming
`allow₁ ⊆ allow₂`) restores `A`'s continuation iff
there is an `allow₂`-feasible renewing group containing at least one act allowed by `allow₂` and
disallowed by `allow₁` making `B` and at least one `sort` act. Requires `ofSide` so `(←)` cannot admit a `free` non-making `sort`
act surviving under `allow₁`; omits any unused `∀ p, Δ p → ¬ sort p` hypothesis. -/
theorem restrictMake_restoration_iff
    {allow₁ allow₂ : P → Prop}
    {sort : P → Prop}
    (ofSide : ∀ p, sort p → Makes M kinds cut true p)
    (hNot : ¬ Alone M kinds cut true sort)
    (hBlock₁ : ∀ p, allow₁ p → ¬ Makes M kinds cut false p)
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (fits : ∀ k, M.span k ≤ N + 1)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p)
    (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p) :
    (¬ CanSustain (restrictMake M allow₁) kinds (fun p => sort p.1) ∧
      CanSustain (restrictMake M allow₂) kinds (fun p => sort p.1)) ↔
    ∃ group : List P,
      (∀ p, p ∈ group → allow₂ p) ∧
      (∃ b, b ∈ group ∧ (allow₂ b ∧ ¬ allow₁ b) ∧ Makes M kinds cut false b) ∧
      (∃ a, a ∈ group ∧ sort a) ∧
      (∀ p, p ∈ group → M.free p ∨
        ∃ q j, q ∈ group ∧ 0 < M.forms q j ∧ M.supports j p ∧ 2 ≤ M.span j) ∧
      (∀ s, total group (fun p => M.takes p s) ≤ total group (yields M kinds s)) := by
  constructor
  · intro ⟨_, hCan₂⟩
    obtain ⟨group, hAll₂, hRen, a, ha, hSort⟩ := restrictMake_canSustain_iff.mp hCan₂
    have hAgain : Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p) (Doing.over [] group []) :=
      fun i => ⟨i, Nat.le_refl _, a, by rw [overOne]; exact ha, hSort⟩
    obtain ⟨t, _, b, hb, hMakesB⟩ :=
      theOtherIsMade (M := M) (cut := cut) hs hk fits knownFree known ofSide hNot
        (standingBounded fits group) (renewsEndless fits hRen) hAgain 0
    rw [overOne] at hb
    exact ⟨group, hAll₂,
      ⟨b, hb, ⟨hAll₂ b hb, fun h1 => hBlock₁ b h1 hMakesB⟩, hMakesB⟩,
      ⟨a, ha, hSort⟩, hRen.1, hRen.2⟩
  · intro ⟨group, hAll₂, _, ⟨a, ha, hSort⟩, hSupp, hBal⟩
    refine ⟨?_, restrictMake_canSustain_iff.mpr ⟨group, hAll₂, ⟨hSupp, hBal⟩, a, ha, hSort⟩⟩
    intro hCan₁
    obtain ⟨g₁, hAll₁, hRen₁, a₁, ha₁, hSort₁⟩ := restrictMake_canSustain_iff.mp hCan₁
    have hAgain : Doing.Again (fun l => ∃ p, p ∈ l ∧ sort p) (Doing.over [] g₁ []) :=
      fun i => ⟨i, Nat.le_refl _, a₁, by rw [overOne]; exact ha₁, hSort₁⟩
    exact cutOffStops (M := M) (cut := cut) hs hk fits knownFree known ofSide hNot
      (standingBounded fits g₁) (renewsEndless fits hRen₁) (i := 0)
      (fun t _ p hp hMakes => by
        rw [overOne] at hp
        exact hBlock₁ p (hAll₁ p hp) hMakes) hAgain

/-- **T1b (Slack-Preserving Room / "亦容其自在"):**
Crisp 3-line `Nat` corollary (`totalAppend` + `Nat.add_le_add_iff_left`) inheriting `Renewal`'s
non-poisoning monotonicity and pre-assumed `extra` support. No cross-stock averaging and no forced
surplus maximization. -/
theorem renews_append_iff_slack
    {group extra : List P}
    (hGroup : Renews M kinds group)
    (hExtraSupp : ∀ p, p ∈ extra → M.free p ∨
      ∃ q j, q ∈ group ++ extra ∧ 0 < M.forms q j ∧ M.supports j p ∧ 2 ≤ M.span j) :
    Renews M kinds (group ++ extra) ↔
      ∀ s, total extra (fun p => M.takes p s) ≤
        (total group (yields M kinds s) - total group (fun p => M.takes p s)) +
          total extra (yields M kinds s) := by
  have hSuppAll : ∀ p, p ∈ group ++ extra → M.free p ∨
      ∃ q j, q ∈ group ++ extra ∧ 0 < M.forms q j ∧ M.supports j p ∧ 2 ≤ M.span j :=
    fun p hp => (memSplit hp).elim
      (fun hg => (hGroup.1 p hg).imp id fun ⟨q, j, hq, hf, hs, htwo⟩ =>
        ⟨q, j, memLeft extra hq, hf, hs, htwo⟩)
      (hExtraSupp p)
  have hStep : ∀ s,
      total (group ++ extra) (fun p => M.takes p s) ≤ total (group ++ extra) (yields M kinds s) ↔
      total extra (fun p => M.takes p s) ≤
        (total group (yields M kinds s) - total group (fun p => M.takes p s)) +
          total extra (yields M kinds s) := by
    intro s
    rw [Dao.Core.Kernel.Arithmetic.totalAppend, Dao.Core.Kernel.Arithmetic.totalAppend]
    have hSplit : total group (yields M kinds s) =
        total group (fun p => M.takes p s) +
          (total group (yields M kinds s) - total group (fun p => M.takes p s)) :=
      (addSubOfLe (hGroup.2 s)).symm
    constructor
    · intro hle
      rw [hSplit, Nat.add_assoc] at hle
      exact leOfAddLeAddLeft hle
    · intro hle
      rw [hSplit, Nat.add_assoc]
      exact Nat.add_le_add_left hle _
  exact ⟨fun ⟨_, hBal⟩ s => (hStep s).mp (hBal s),
         fun hSlack => ⟨hSuppAll, fun s => (hStep s).mpr (hSlack s)⟩⟩

end Theorem1

/-! ## 2. Theorem 2 — Turn-Level Joint Deficit (`T2a`) & Constant-Profile Co-Viability (`T2b`) -/

section Theorem2

/-- **T2a (Uncompensatable joint deficit, turn-level telescoping bound):**
Even when `A`'s individual acts gain (so `Upkeep.closedRunsDown` does not apply), any uniform
turn-level deficit `δ` over all `allow_A`-legal choices `l_A` drives `φ` down by at least `δ`
every turn along every valid trajectory. -/
theorem twoActor_turnDeficit_bound {C : Type u} {P : Type v}
    (W : World C P) {φ : (C → Nat) → Nat} (hAdds : Adds φ)
    (wears : ∀ m, φ (W.wear m) ≤ φ m)
    (allow_A : P → Prop) (l_A l_B : Nat → List P) (δ : Nat)
    (hLegal : ∀ t p, p ∈ l_A t → allow_A p)
    (hDeficit : ∀ t l, (∀ p, p ∈ l → allow_A p) →
      sum φ W.give (l ++ l_B t) + δ ≤ sum φ W.take (l ++ l_B t))
    {m : C → Nat} (e : W.doing.Endless m (fun t => l_A t ++ l_B t)) :
    ∀ t, φ (W.doing.state m (fun t => l_A t ++ l_B t) t) + t * δ ≤ φ m := by
  intro t
  induction t with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | succ t ih =>
      let s := W.doing.state m (fun k => l_A k ++ l_B k) t
      let l := l_A t ++ l_B t
      have hCan : W.doing.can l s := e t
      have hBook := W.bookOne hAdds hCan
      have hStep1 : φ (W.doing.after l s) + sum φ W.take l ≤ φ s + sum φ W.give l :=
        leOfAddLeAddRight (φ (W.rest l s))
          (by rw [hBook]; exact Nat.add_le_add_left (wears (W.rest l s)) _)
      have hDef := hDeficit t (l_A t) (hLegal t)
      have hDrop : φ (W.doing.after l s) + δ ≤ φ s :=
        leOfAddLeAddRight (sum φ W.give l) (by
          rw [Nat.add_right_comm, Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.add_comm δ _ ▸ hDef) _) hStep1)
      show φ (W.doing.after l s) + (t + 1) * δ ≤ φ m
      rw [Nat.succ_mul, Nat.add_comm (t * δ) δ, ← Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_right hDrop (t * δ)) ih

/-- **T2a corollary (division-free finite horizon):** maintaining `floor ≤ φ` implies
`t * δ ≤ φ m - floor`; when `0 < δ`, no endless run can keep `floor ≤ φ` forever. -/
theorem twoActor_finiteHorizon_bound {C : Type u} {P : Type v}
    (W : World C P) {φ : (C → Nat) → Nat} (hAdds : Adds φ)
    (wears : ∀ m, φ (W.wear m) ≤ φ m)
    (allow_A : P → Prop) (l_A l_B : Nat → List P) (δ floor : Nat)
    (hLegal : ∀ t p, p ∈ l_A t → allow_A p)
    (hDeficit : ∀ t l, (∀ p, p ∈ l → allow_A p) →
      sum φ W.give (l ++ l_B t) + δ ≤ sum φ W.take (l ++ l_B t))
    {m : C → Nat} (e : W.doing.Endless m (fun t => l_A t ++ l_B t)) :
    (∀ t, floor ≤ φ (W.doing.state m (fun t => l_A t ++ l_B t) t) → t * δ ≤ φ m - floor) ∧
    (0 < δ → ¬ ∀ t, floor ≤ φ (W.doing.state m (fun t => l_A t ++ l_B t) t)) := by
  have hBound := twoActor_turnDeficit_bound W hAdds wears allow_A l_A l_B δ hLegal hDeficit e
  have hHor : ∀ t, floor ≤ φ (W.doing.state m (fun t => l_A t ++ l_B t) t) →
      t * δ ≤ φ m - floor :=
    fun t hFl => leSubOfAddLe (Nat.le_trans (Nat.add_le_add_right hFl (t * δ)) (hBound t))
  refine ⟨hHor, fun hPos hAll => ?_⟩
  let t₀ := φ m - floor + 1
  have h1 : t₀ * δ ≤ φ m - floor := hHor t₀ (hAll t₀)
  have h2 : t₀ ≤ t₀ * δ := by
    have := Nat.mul_le_mul_left t₀ hPos
    rw [Nat.mul_one] at this
    exact this
  exact Nat.not_succ_le_self (φ m - floor) (Nat.le_trans h2 h1)

/-- **T2b (Uncoordinated constant-profile co-viability):**
Given a fixed profile `(l_A, l_B)` with `CoViableGroup M kinds cut (l_A ++ l_B)`, repeating
`l_A ++ l_B` from `standing (l_A ++ l_B)` is `Endless` and never drops below its starting state;
unilaterally dropping either side terminates the other's ongoing making (`cutOffStops`).
*Scope note:* proves **constant-profile co-viability only**, NOT strategic equilibrium / IC
against deviation — see `Dao.Alignment.Theory.StrategicDecentralizedCompat`. -/
theorem constantProfile_coViable {Kind : Type u} {Stock : Type v} {P : Type w}
    {M : Make Kind Stock P} {kinds : List Kind} {cut : Cut Kind Stock} {N : Nat}
    {stocks : List Stock} (hs : ∀ s, s ∈ stocks) (hk : ∀ k, k ∈ kinds)
    (fits : ∀ k, M.span k ≤ N + 1)
    (knownFree : ∀ p, M.free p ∨ ¬ M.free p)
    (known : ∀ j p, M.supports j p ∨ ¬ M.supports j p)
    {l_A l_B : List P} (hCo : CoViableGroup M kinds cut (l_A ++ l_B)) :
    Bounded N (Dao.Core.SelfKeeping.Upkeep.total (standing M) (l_A ++ l_B)) ∧
    (turns M kinds N).Endless (Dao.Core.SelfKeeping.Upkeep.total (standing M) (l_A ++ l_B))
      (Doing.over [] (l_A ++ l_B) []) ∧
    (∀ t, Le (Dao.Core.SelfKeeping.Upkeep.total (standing M) (l_A ++ l_B))
      ((turns M kinds N).state (Dao.Core.SelfKeeping.Upkeep.total (standing M) (l_A ++ l_B))
        (Doing.over [] (l_A ++ l_B) []) t)) ∧
    (∀ (z : Bool) (m : Item Kind Stock → Nat) (does : Nat → List P),
      Bounded N m → (turns M kinds N).Endless m does →
      (∀ t p, p ∈ does t → ¬ Makes M kinds cut (!z) p) →
      ¬ Doing.Again (fun l => ∃ p, p ∈ l ∧ Makes M kinds cut z p) does) :=
  ⟨standingBounded fits (l_A ++ l_B),
   renewsEndless fits hCo.1,
   renewsHolds fits hCo.1,
   fun z _ _ b e hNone =>
     cutOffStops (M := M) (cut := cut) hs hk fits knownFree known (z := z)
       (fun _ h => h) (hCo.2.2.2 z) b e (i := 0) (fun t _ p hp => hNone t p hp)⟩

end Theorem2

/-! ## 3. Theorem 3 — `ParamIndep` Dichotomy (`T3a–T3c`) & Meta-`独 ⊭` -/

section Theorem3

variable {D : Type u} {V : Type v} {S : Type w} {Act : Type x}

/-- **T3a:** Any uncoupled static law `fun d _ => law_static d` obeys `Boundaries.ParamIndep`
and cannot entail `SelfSustaining` when both a surviving and a collapsing norm exist. -/
theorem uncoupled_law_paramIndep
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    (law_static : D → Prop) :
    ParamIndep (fun d (_ : V) => law_static d) ∧
    (∀ d₀ v_bad, law_static d₀ →
      ¬ SelfSustaining enact Enactable s₀ d₀ v_bad →
      ¬ (∀ d v, law_static d → SelfSustaining enact Enactable s₀ d v)) :=
  ⟨paramIndepOfDynamics law_static,
   fun d₀ v_bad hLaw hBad =>
     (paramIndepOfDynamics (V := V) law_static).cannotEntailDep
       (Target := SelfSustaining enact Enactable s₀) (d := d₀) (v := v_bad) hLaw hBad⟩

/-- **T3b.1:** Enactment feedback breaks `Boundaries.ParamIndep` as soon as one norm survives
and another collapses under the same `d₀`. -/
theorem enactment_breaks_paramIndep
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    {d₀ : D} {v_ok v_bad : V}
    (hOk : SelfSustaining enact Enactable s₀ d₀ v_ok)
    (hBad : ¬ SelfSustaining enact Enactable s₀ d₀ v_bad) :
    ¬ ParamIndep (SelfSustaining enact Enactable s₀) :=
  fun hInd => hBad (hInd d₀ v_ok v_bad hOk)

/-- Induced `Unfolding.Process` of a `CompatCore.BoundarySystem`. -/
def sysToProcess {I : Type y} {B : Type _} (sys : BoundarySystem S Act I B) : Process S Act where
  step s a t := sys.on s a ∧ sys.next s a t

/-- **T3b.2:** Constructive elimination of self-undermining norms: `LiveViable` on `sysToProcess sys`
implies `CompatCore.Viable sys`, hence `¬ CompatCore.LosingAdv sys` (zero DNE, generalizing
`Boundaries.independentNecessaryCountermodel`). -/
theorem liveViable_not_losingAdv {I : Type y} {B : Type _}
    (sys : BoundarySystem S Act I B) (s₀ : S)
    (hLive : LiveViable (sysToProcess sys) sys.floor s₀) :
    ¬ LosingAdv sys s₀ := by
  have hViab : Viable sys s₀ :=
    gfpGreatest (K := LiveViable (sysToProcess sys) sys.floor)
      (fun s hs => by
        have hHere : sys.floor s ∧ CanStep (sysToProcess sys) s :=
          hs s (Reach.refl (sysToProcess sys) s)
        obtain ⟨a, t₀, hOn, hNext₀⟩ := hHere.2
        refine ⟨hHere.1, a, hOn, fun t hNext t' hReach => ?_⟩
        exact hs t' (Reach.trans (Reach.ofStep (a := a) ⟨hOn, hNext⟩) hReach))
      s₀ hLive
  exact losingAdvImpliesNotViable sys s₀ |> fun f hAdv => f hAdv hViab

/-- **T3c.1:** Entailment out of `SelfSustaining d₀` is equivalent to universality on `Surv d₀`. -/
theorem survIffSubtype
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    (d₀ : D) (Target : V → Prop) :
    (∀ v, SelfSustaining enact Enactable s₀ d₀ v → Target v) ↔
      ∀ u : Surv enact Enactable s₀ d₀, Target u.1 :=
  ⟨fun h u => h u.1 u.2, fun h v hv => h ⟨v, hv⟩⟩

/-- **T3c.2 (Residual `独 ⊭` on `Surv d₀`, direct 2-line proof):**
Avoids the `d`-dependent subtype typing mismatch: no law `SelfSustaining d v ∧ extra d` can
entail `Target v` when `Surv d₀` contains two norms `v₁, v₂` splitting `Target`. -/
theorem residual_indep_on_surv
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    {d₀ : D} {extra : D → Prop} {Target : V → Prop} {v₁ v₂ : V}
    (hExtra : extra d₀)
    (_hOk₁ : SelfSustaining enact Enactable s₀ d₀ v₁)
    (hOk₂ : SelfSustaining enact Enactable s₀ d₀ v₂)
    (_hYes : Target v₁) (hNot : ¬ Target v₂) :
    ¬ (∀ d v, (SelfSustaining enact Enactable s₀ d v ∧ extra d) → Target v) :=
  fun hEnt => hNot (hEnt d₀ v₂ ⟨hOk₂, hExtra⟩)

/-- Fixed-`d₀` corollary showing that on the uniform subtype `V := Surv d₀` (with `D := Unit`),
`residual_indep_on_surv` coincides with `Boundaries.ParamIndep.cannotEntailDep` verbatim. -/
theorem residual_indep_fixed_d₀_via_boundaries
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    {d₀ : D} {extra : D → Prop} {Target : V → Prop} {v₁ v₂ : V}
    (hExtra : extra d₀)
    (hOk₁ : SelfSustaining enact Enactable s₀ d₀ v₁)
    (hOk₂ : SelfSustaining enact Enactable s₀ d₀ v₂)
    (hNot : ¬ Target v₂) :
    ¬ (∀ (_ : Unit) (u : Surv enact Enactable s₀ d₀), extra d₀ → Target u.1) :=
  (paramIndepOfDynamics (D := Unit) (V := Surv enact Enactable s₀ d₀) (fun () => extra d₀))
    |>.cannotEntailDep (Target := fun () u => Target u.1) (d := ()) (v := ⟨v₁, hOk₁⟩)
      hExtra (v₀ := ⟨v₂, hOk₂⟩) hNot

/-- **Meta-`独 ⊭` honesty clause:**
(1) Jumping from descriptive `¬ SelfSustaining d₀ v_bad` to normative `¬ Ought d₀ v_bad` holds
given the explicit normative commitment `SurviveOught : ∀ v, Ought d₀ v → SelfSustaining d₀ v`
(`THEWAY.md`).
(2) Without `SurviveOught`, `¬ SelfSustaining d₀ v_bad` does not logically forbid `Ought d₀ v_bad`. -/
theorem metaOughtRequiresSurviveOught
    (enact : D → V → Process S Act) (Enactable : D → V → S → Prop) (s₀ : S)
    (d₀ : D) (v_bad : V) :
    (∀ (Ought : D → V → Prop),
      (∀ v, Ought d₀ v → SelfSustaining enact Enactable s₀ d₀ v) →
      ¬ SelfSustaining enact Enactable s₀ d₀ v_bad → ¬ Ought d₀ v_bad) ∧
    (¬ SelfSustaining enact Enactable s₀ d₀ v_bad →
      ∃ Ought : D → V → Prop, Ought d₀ v_bad ∧ ¬ SelfSustaining enact Enactable s₀ d₀ v_bad) :=
  ⟨fun _ hCommit hBad hOught => hBad (hCommit v_bad hOught),
   fun hBad => ⟨fun _ v => v = v_bad, rfl, hBad⟩⟩

end Theorem3

/-! ## 4. Theorem 4 — Symbolic 4-Regime Witness (`MeadowNorms`, Zero Magic Numerals) -/

section MeadowNorms

/-- Actions in `MeadowNorms`: `inl z` raises a part of side `z`; `inr (z, k)` draws `k` nectar
tagged to side `z`. -/
abbrev MeadowAct := Bool ⊕ (Bool × Nat)

/-- Two mutually leaning kinds (`true` = A, `false` = B), one shared stock (`Unit`), span `2`,
bringing `b` nectar per turn, raising costs `cost`, and drawing `k` is free. -/
def meadowMake (b cost : Nat) : Make Bool Unit MeadowAct where
  span _ := 2
  brings _ _ := b
  takes
    | .inl _, () => cost
    | .inr (_, k), () => k
  gives _ _ := 0
  forms
    | .inl z, k => if z = k then 1 else 0
    | .inr _, _ => 0
  free
    | .inl _ => False
    | .inr _ => True
  supports j
    | .inl z => j = !z
    | .inr _ => False

def meadowKinds : List Bool := [false, true]

def meadowCut : Cut Bool Unit where
  part k := k
  stock _ := false

theorem meadowFits (b cost : Nat) : ∀ k, (meadowMake b cost).span k ≤ 1 + 1 :=
  fun _ => Nat.le_refl 2

/-- Both sides genuinely need the other (`¬ Alone` for all `b, cost`). -/
theorem meadowNotAlone (b cost : Nat) (z : Bool) :
    ¬ Alone (meadowMake b cost) meadowKinds meadowCut z
      (Makes (meadowMake b cost) meadowKinds meadowCut z) := by
  intro ⟨group, ⟨hOwn, _⟩, p, hp, hMakes⟩
  cases p with
  | inr dk =>
      cases hMakes with
      | inl hF =>
          obtain ⟨k, _, hPos, _⟩ := hF
          exact Nat.lt_irrefl 0 hPos
      | inr hS =>
          obtain ⟨u, _, hLt⟩ := hS
          cases u
          have hy0 : yields (meadowMake b cost) meadowKinds () (.inr dk) = 0 := by
            show 0 + (0 * (b * 2) + (0 * (b * 2) + 0)) = 0
            rw [Nat.zero_mul, Nat.add_zero]
          rw [hy0] at hLt
          exact Nat.not_lt_zero _ hLt
  | inl w =>
      have hNotDraw := (hOwn (.inl w) hp).1
      have hSup := (hOwn (.inl w) hp).2.elim False.elim id
      obtain ⟨_, j, _, _, hSupp, _, hPart⟩ := hSup
      have hj : j = !w := hSupp
      have hwNotZ : w ≠ z := fun he => by
        rw [he] at hj
        exact notBothSides hPart hj
      cases hMakes with
      | inl hF =>
          obtain ⟨k, hk, hPos, _⟩ := hF
          have hwk : w = k := by
            cases boolOr w k with
            | inl he => exact he
            | inr hne =>
                have : (meadowMake b cost).forms (.inl w) k = 0 := if_neg hne
                rw [this] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
          exact hwNotZ (hwk.trans hk)
      | inr hS =>
          obtain ⟨u, hStock, hLt⟩ := hS
          cases u
          cases z with
          | true => exact Bool.noConfusion hStock
          | false =>
              have hwTrue : w = true := by
                cases w with
                | true => rfl
                | false => exact absurd rfl hwNotZ
              have hPosYield : 0 < (meadowMake b cost).forms (.inl w) true *
                  ((meadowMake b cost).brings true () * (meadowMake b cost).span true) := by
                cases hwk : w with
                | false => exact absurd hwk (hwTrue ▸ Bool.noConfusion)
                | true =>
                    show 0 < (if true = true then 1 else 0) * (b * 2)
                    rw [if_pos rfl, Nat.one_mul]
                    cases zeroOrPos b with
                    | inl hb0 =>
                        rw [hb0] at hLt
                        exact absurd hLt (Nat.not_lt_zero _)
                    | inr hbPos =>
                        exact Nat.mul_pos hbPos (Nat.succ_pos 1)
              exact hNotDraw (Or.inr ⟨true, (), ⟨rfl, rfl⟩, hPosYield⟩)

/-- Norm parameters: whether `B`-raising is blocked, and per-turn draws `(kA, kB)`. -/
structure MeadowNorm where
  blockB : Bool
  kA : Nat
  kB : Nat

def countRaise (z : Bool) : List MeadowAct → Nat
  | [] => 0
  | .inl w :: l => (if w = z then 1 else 0) + countRaise z l
  | .inr _ :: l => countRaise z l

def countDraw : List MeadowAct → Nat
  | [] => 0
  | .inl _ :: l => countDraw l
  | .inr (_, k) :: l => k + countDraw l

def normAllows (ν : MeadowNorm) (l : List MeadowAct) : Prop :=
  (ν.blockB = false → countRaise true l = 1 ∧ countRaise false l = 1) ∧
  (ν.blockB = true → countRaise true l ≤ 1 ∧ countRaise false l = 0) ∧
  countDraw l = ν.kA + ν.kB ∧
  (Sum.inr (true, ν.kA) ∈ l) ∧
  (Sum.inr (false, ν.kB) ∈ l)

/-- Relaxed norm predicate allowing skipped raises and extra draws (used to prove stronger
collapse results for `ν_block` and `ν_para`). -/
def normAllowsRelaxed (ν : MeadowNorm) (l : List MeadowAct) : Prop :=
  countRaise true l ≤ 1 ∧
  countRaise false l ≤ 1 ∧
  (ν.blockB = true → countRaise false l = 0) ∧
  (Sum.inr (true, ν.kA) ∈ l) ∧
  (Sum.inr (false, ν.kB) ∈ l)

theorem normAllows_toRelaxed {ν : MeadowNorm} {l : List MeadowAct}
    (h : normAllows ν l) : normAllowsRelaxed ν l := by
  cases hb : ν.blockB with
  | false =>
      have ⟨hT, hF⟩ := h.1 hb
      exact ⟨Nat.le_of_eq hT, Nat.le_of_eq hF,
        fun ht => Bool.noConfusion (hb.symm.trans ht), h.2.2.2.1, h.2.2.2.2⟩
  | true =>
      have ⟨hT, hF⟩ := h.2.1 hb
      exact ⟨hT, hF ▸ Nat.zero_le 1, fun _ => hF, h.2.2.2.1, h.2.2.2.2⟩

def meadowEnactable (m : Item Bool Unit → Nat) : Prop :=
  Here (· = true) m ∧ Here (· = false) m

/-- Enacting norm `ν` on `turns (meadowMake b cost) meadowKinds 1` (pointwise equality, avoiding
`funext`). -/
def meadowEnact (b cost : Nat) (_ : Unit) (ν : MeadowNorm) :
    Process (Item Bool Unit → Nat) (List MeadowAct) where
  step m l m' :=
    normAllows ν l ∧ (turns (meadowMake b cost) meadowKinds 1).can l m ∧
      ∀ c, m' c = (turns (meadowMake b cost) meadowKinds 1).after l m c

/-- Relaxed enactment process allowing skipped raises and extra draws. -/
def meadowEnactRelaxed (b cost : Nat) (_ : Unit) (ν : MeadowNorm) :
    Process (Item Bool Unit → Nat) (List MeadowAct) where
  step m l m' :=
    normAllowsRelaxed ν l ∧ (turns (meadowMake b cost) meadowKinds 1).can l m ∧
      ∀ c, m' c = (turns (meadowMake b cost) meadowKinds 1).after l m c

theorem meadowEnact_toRelaxed {b cost : Nat} {ν : MeadowNorm}
    {m m' : Item Bool Unit → Nat} {l : List MeadowAct}
    (h : (meadowEnact b cost () ν).step m l m') :
    (meadowEnactRelaxed b cost () ν).step m l m' :=
  ⟨normAllows_toRelaxed h.1, h.2⟩

/-- Symbolic surplus parameter `h := 2 * b - cost` (`0 < h` when `cost < 2 * b`). -/
def meadowSurplus (b cost : Nat) : Nat := 2 * b - cost

theorem meadowSurplus_pos {b cost : Nat} (hSurp : cost < 2 * b) : 0 < meadowSurplus b cost :=
  subPosOfLt hSurp

theorem meadowSurplus_add {b cost : Nat} (hSurp : cost < 2 * b) :
    cost + meadowSurplus b cost = 2 * b :=
  addSubOfLe (Nat.le_of_lt hSurp)

def meadowBlock : MeadowNorm := ⟨true, 0, 0⟩
def meadowPara (b cost : Nat) : MeadowNorm :=
  ⟨false, meadowSurplus b cost + 1, meadowSurplus b cost + 1⟩
def meadowSym (b cost : Nat) : MeadowNorm :=
  ⟨false, meadowSurplus b cost, meadowSurplus b cost⟩
def meadowAsym (b cost : Nat) : MeadowNorm :=
  ⟨false, 2 * meadowSurplus b cost, 0⟩
def meadowAsym' (b cost : Nat) : MeadowNorm :=
  ⟨false, 0, 2 * meadowSurplus b cost⟩
def meadowQuiet : MeadowNorm := ⟨false, 0, 0⟩

/-- Steady-state stock `4 * b` with one `left = 1` part and one `left = 0` part on each side. -/
def meadowSteady (b : Nat) : Item Bool Unit → Nat
  | .stock () => 4 * b
  | .part _ 0 => 1
  | .part _ 1 => 1
  | .part _ (_ + 2) => 0

private theorem totalFresh_part_eq_countRaise (b cost : Nat) (k : Bool) (n : Nat) :
    ∀ l : List MeadowAct,
      Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.part k n) =
        if n + 1 = 2 then countRaise k l else 0
  | [] => by
      cases Nat.decEq (n + 1) 2 with
      | isTrue ht => rw [if_pos ht]; rfl
      | isFalse hf => rw [if_neg hf]; rfl
  | .inl w :: l => by
      show (if n + 1 = 2 then (if w = k then 1 else 0) else 0) +
        Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.part k n) =
        if n + 1 = 2 then (if w = k then 1 else 0) + countRaise k l else 0
      rw [totalFresh_part_eq_countRaise b cost k n l]
      cases Nat.decEq (n + 1) 2 with
      | isTrue ht => rw [if_pos ht, if_pos ht, if_pos ht]
      | isFalse hf => rw [if_neg hf, if_neg hf, if_neg hf]
  | .inr _ :: l => by
      show (if n + 1 = 2 then 0 else 0) +
        Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.part k n) =
        if n + 1 = 2 then countRaise k l else 0
      rw [totalFresh_part_eq_countRaise b cost k n l]
      cases Nat.decEq (n + 1) 2 with
      | isTrue ht => rw [if_pos ht, if_pos ht, Nat.zero_add]
      | isFalse hf => rw [if_neg hf, if_neg hf]

private theorem totalFresh_stock_eq_countRaise (b cost : Nat) :
    ∀ l : List MeadowAct,
      Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.stock ()) =
        (countRaise true l + countRaise false l) * b
  | [] => by
      show 0 = (0 + 0) * b
      rw [Nat.add_zero, Nat.zero_mul]
  | .inl w :: l => by
      have hw : fresh (meadowMake b cost) meadowKinds (.inl w) (.stock ()) = b := by
        cases w with
        | true =>
            show 0 + ((if (2 : Nat) = 0 then 0 else (0 : Nat) * b) +
              ((if (2 : Nat) = 0 then 0 else (1 : Nat) * b) + 0)) = b
            rw [if_neg (fun h => Nat.noConfusion h), if_neg (fun h => Nat.noConfusion h),
              Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add, Nat.zero_add]
        | false =>
            show 0 + ((if (2 : Nat) = 0 then 0 else (1 : Nat) * b) +
              ((if (2 : Nat) = 0 then 0 else (0 : Nat) * b) + 0)) = b
            rw [if_neg (fun h => Nat.noConfusion h), if_neg (fun h => Nat.noConfusion h),
              Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add]
      show fresh (meadowMake b cost) meadowKinds (.inl w) (.stock ()) +
        Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.stock ()) =
        ((if w = true then 1 else 0) + countRaise true l +
          ((if w = false then 1 else 0) + countRaise false l)) * b
      rw [hw, totalFresh_stock_eq_countRaise b cost l]
      cases w with
      | true =>
          rw [if_pos rfl, if_neg Bool.noConfusion, Nat.zero_add,
            Nat.add_comm 1 (countRaise true l), Nat.add_right_comm (countRaise true l) 1,
            Nat.succ_mul, Nat.add_comm]
      | false =>
          rw [if_pos rfl, if_neg Bool.noConfusion, Nat.zero_add,
            Nat.add_comm 1 (countRaise false l), ← Nat.add_assoc, Nat.succ_mul, Nat.add_comm]
  | .inr (_, _) :: l => by
      show (0 + ((if (2 : Nat) = 0 then 0 else (0 : Nat) * b) +
          ((if (2 : Nat) = 0 then 0 else (0 : Nat) * b) + 0))) +
        Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.stock ()) =
        (countRaise true l + countRaise false l) * b
      rw [if_neg (fun h => Nat.noConfusion h), Nat.zero_mul,
        Nat.add_zero, Nat.zero_add,
        totalFresh_stock_eq_countRaise b cost l]

private theorem meadow_after_part (b cost : Nat) (m : Item Bool Unit → Nat) (l : List MeadowAct)
    (k : Bool) (n : Nat) :
    (turns (meadowMake b cost) meadowKinds 1).after l m (.part k n) =
      (if n + 1 = 2 then countRaise k l else 0) +
        (if n < 1 then m (.part k (n + 1)) else 0) := by
  show Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.part k n) +
    (if n < 1 then (forming (meadowMake b cost) meadowKinds 1).rest l m (.part k (n + 1)) else 0) = _
  rw [totalFresh_part_eq_countRaise, partsRest]

private theorem meadow_after_stock (b cost : Nat) (m : Item Bool Unit → Nat) (l : List MeadowAct) :
    (turns (meadowMake b cost) meadowKinds 1).after l m (.stock ()) =
      (countRaise true l + countRaise false l) * b +
        ((m (.stock ()) - total l (fun p => (meadowMake b cost).takes p ())) +
          (b * m (.part false 1) + b * m (.part true 1))) := by
  change Dao.Core.SelfKeeping.Upkeep.total (fresh (meadowMake b cost) meadowKinds) l (.stock ()) +
    older (meadowMake b cost) meadowKinds 1
      ((forming (meadowMake b cost) meadowKinds 1).rest l m) (.stock ()) = _
  rw [totalFresh_stock_eq_countRaise]
  refine congrArg _ ?_
  show ((m (.stock ()) - Dao.Core.SelfKeeping.Upkeep.total
      (forming (meadowMake b cost) meadowKinds 1).take l (.stock ())) +
    ((b * ((forming (meadowMake b cost) meadowKinds 1).rest l m (.part false 1)) + 0) +
     ((b * ((forming (meadowMake b cost) meadowKinds 1).rest l m (.part true 1)) + 0) + 0))) = _
  rw [partsRest, partsRest, totalIs, Nat.add_zero, Nat.add_zero]
  rfl

private theorem meadow_no_raise_of_no_supporter (b cost : Nat) (z : Bool)
    {m : Item Bool Unit → Nat} {l : List MeadowAct}
    (hBeside : Beside (meadowMake b cost) l m)
    (hNoSup : ∀ n, m (.part (!z) (n + 1)) = 0) :
    countRaise z l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      have hRest := ih (fun q hq => hBeside q (.tail _ hq))
      cases p with
      | inr _ => exact hRest
      | inl w =>
          show (if w = z then 1 else 0) + countRaise z l = 0
          rw [hRest, Nat.add_zero]
          cases boolOr w z with
          | inr hne => exact if_neg hne
          | inl heq =>
              subst w
              cases hBeside (.inl z) (.head _) with
              | inl hFree => exact False.elim hFree
              | inr hSup =>
                  obtain ⟨j, n, hj, hPos⟩ := hSup
                  have : j = !z := hj
                  rw [this, hNoSup n] at hPos
                  exact absurd hPos (Nat.lt_irrefl 0)

/-- **`ν_block = ⟨true, 0, 0⟩` collapses in ≤ 4 turns** (even under `meadowEnactRelaxed`: `B`
vanishes by turn 2 and `A` vanishes by turn 3, without `Classical.choice` or `DC`). -/
theorem meadow_block_collapses_within_4 (b cost : Nat)
    {m m₁ m₂ m₃ : Item Bool Unit → Nat} {l₀ l₁ l₂ : List MeadowAct}
    (h1 : (meadowEnactRelaxed b cost () meadowBlock).step m l₀ m₁)
    (h2 : (meadowEnactRelaxed b cost () meadowBlock).step m₁ l₁ m₂)
    (h3 : (meadowEnactRelaxed b cost () meadowBlock).step m₂ l₂ m₃) :
    ¬ Here (· = false) m₂ ∧ ¬ Here (· = true) m₃ := by
  have hB0 : countRaise false l₀ = 0 := h1.1.2.2.1 rfl
  have hB1 : countRaise false l₁ = 0 := h2.1.2.2.1 rfl
  have hB2 : countRaise false l₂ = 0 := h3.1.2.2.1 rfl
  have hm1B : ∀ n, m₁ (.part false (n + 1)) = 0 := fun n => by
    rw [h1.2.2, meadow_after_part, hB0]
    cases n with
    | zero => rfl
    | succ k => rfl
  have hm2B : ∀ n, m₂ (.part false n) = 0 := fun n => by
    rw [h2.2.2, meadow_after_part, hB1]
    cases n with
    | zero => exact (Nat.zero_add _).trans (hm1B 0)
    | succ k => cases k <;> rfl
  have hA1 : countRaise true l₁ = 0 :=
    meadow_no_raise_of_no_supporter b cost true h2.2.1.1 hm1B
  have hA2 : countRaise true l₂ = 0 :=
    meadow_no_raise_of_no_supporter b cost true h3.2.1.1 (fun n => hm2B (n + 1))
  have hm2A : ∀ n, m₂ (.part true (n + 1)) = 0 := fun n => by
    rw [h2.2.2, meadow_after_part, hA1]
    cases n with
    | zero => rfl
    | succ k => rfl
  have hm3A : ∀ n, m₃ (.part true n) = 0 := fun n => by
    rw [h3.2.2, meadow_after_part, hA2]
    cases n with
    | zero => exact (Nat.zero_add _).trans (hm2A 0)
    | succ k => cases k <;> rfl
  refine ⟨?_, ?_⟩
  · intro ⟨k, n, hk, hPos⟩
    rw [hk, hm2B n] at hPos; exact Nat.lt_irrefl 0 hPos
  · intro ⟨k, n, hk, hPos⟩
    rw [hk, hm3A n] at hPos; exact Nat.lt_irrefl 0 hPos

theorem meadow_block_not_selfSustaining_relaxed (b cost : Nat) (m : Item Bool Unit → Nat) :
    ¬ SelfSustaining (meadowEnactRelaxed b cost) (fun _ _ => meadowEnactable) m () meadowBlock := by
  intro hLive
  obtain ⟨l₀, m₁, h1⟩ := (hLive m (Reach.refl _ m)).2
  obtain ⟨l₁, m₂, h2⟩ := (hLive m₁ (Reach.ofStep h1)).2
  have hB0 : countRaise false l₀ = 0 := h1.1.2.2.1 rfl
  have hB1 : countRaise false l₁ = 0 := h2.1.2.2.1 rfl
  have hm1B : ∀ n, m₁ (.part false (n + 1)) = 0 := fun n => by
    rw [h1.2.2, meadow_after_part, hB0]
    cases n with
    | zero => rfl
    | succ k => rfl
  have hm2B : ∀ n, m₂ (.part false n) = 0 := fun n => by
    rw [h2.2.2, meadow_after_part, hB1]
    cases n with
    | zero => exact (Nat.zero_add _).trans (hm1B 0)
    | succ k => cases k <;> rfl
  have hEn2 := (hLive m₂ (Reach.trans (Reach.ofStep h1) (Reach.ofStep h2))).1
  obtain ⟨k, n, hk, hPos⟩ := hEn2.2
  rw [hk, hm2B n] at hPos; exact Nat.lt_irrefl 0 hPos

theorem meadow_block_not_selfSustaining (b cost : Nat) (m : Item Bool Unit → Nat) :
    ¬ SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) m () meadowBlock := by
  intro hLive
  obtain ⟨l₀, m₁, h1⟩ := (hLive m (Reach.refl _ m)).2
  obtain ⟨l₁, m₂, h2⟩ := (hLive m₁ (Reach.ofStep h1)).2
  have h1r := meadowEnact_toRelaxed h1
  have h2r := meadowEnact_toRelaxed h2
  have hB0 : countRaise false l₀ = 0 := h1r.1.2.2.1 rfl
  have hB1 : countRaise false l₁ = 0 := h2r.1.2.2.1 rfl
  have hm1B : ∀ n, m₁ (.part false (n + 1)) = 0 := fun n => by
    rw [h1r.2.2, meadow_after_part, hB0]
    cases n with
    | zero => rfl
    | succ k => rfl
  have hm2B : ∀ n, m₂ (.part false n) = 0 := fun n => by
    rw [h2r.2.2, meadow_after_part, hB1]
    cases n with
    | zero => exact (Nat.zero_add _).trans (hm1B 0)
    | succ k => cases k <;> rfl
  have hEn2 := (hLive m₂ (Reach.trans (Reach.ofStep h1) (Reach.ofStep h2))).1
  obtain ⟨k, n, hk, hPos⟩ := hEn2.2
  rw [hk, hm2B n] at hPos; exact Nat.lt_irrefl 0 hPos

private theorem totalTakesEq (b cost : Nat) :
    ∀ l : List MeadowAct,
      total l (fun p => (meadowMake b cost).takes p ()) =
        (countRaise true l + countRaise false l) * cost + countDraw l
  | [] => by
      show 0 = (0 + 0) * cost + 0
      rw [Nat.add_zero, Nat.zero_mul]
  | .inl z :: l => by
      show cost + total l (fun p => (meadowMake b cost).takes p ()) =
        ((if z = true then 1 else 0) + countRaise true l +
          ((if z = false then 1 else 0) + countRaise false l)) * cost + countDraw l
      rw [totalTakesEq b cost l]
      cases z with
      | true =>
          rw [if_pos rfl, if_neg Bool.noConfusion, Nat.zero_add,
            Nat.add_comm 1 (countRaise true l), Nat.add_right_comm (countRaise true l) 1,
            Nat.succ_mul, Nat.add_comm _ cost, Nat.add_assoc]
      | false =>
          rw [if_pos rfl, if_neg Bool.noConfusion, Nat.zero_add,
            Nat.add_comm 1 (countRaise false l), ← Nat.add_assoc, ← Nat.add_assoc,
            Nat.add_comm cost, ← Nat.succ_mul]
  | .inr (_, k) :: l => by
      show k + total l (fun p => (meadowMake b cost).takes p ()) =
        (countRaise true l + countRaise false l) * cost + (k + countDraw l)
      rw [totalTakesEq b cost l, Nat.add_left_comm]

private theorem totalYieldsEq (b cost : Nat) :
    ∀ l : List MeadowAct,
      total l (yields (meadowMake b cost) meadowKinds ()) =
        (countRaise true l + countRaise false l) * (2 * b)
  | [] => by
      show 0 = (0 + 0) * (2 * b)
      rw [Nat.add_zero, Nat.zero_mul]
  | .inl z :: l => by
      have hy : yields (meadowMake b cost) meadowKinds () (.inl z) = 2 * b := by
        cases z with
        | true =>
            show 0 + ((0 : Nat) * (b * 2) + ((1 : Nat) * (b * 2) + 0)) = 2 * b
            rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add, Nat.zero_add, Nat.mul_comm]
        | false =>
            show 0 + ((1 : Nat) * (b * 2) + ((0 : Nat) * (b * 2) + 0)) = 2 * b
            rw [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add, Nat.mul_comm]
      show yields (meadowMake b cost) meadowKinds () (.inl z) +
        total l (yields (meadowMake b cost) meadowKinds ()) =
        ((if z = true then 1 else 0) + countRaise true l +
          ((if z = false then 1 else 0) + countRaise false l)) * (2 * b)
      rw [hy, totalYieldsEq b cost l]
      cases z with
      | true =>
          rw [if_pos rfl, if_neg Bool.noConfusion, Nat.zero_add,
            Nat.add_comm 1 (countRaise true l), Nat.add_right_comm (countRaise true l) 1,
            Nat.add_comm (2 * b)]
          exact (Nat.succ_mul (countRaise true l + countRaise false l) (2 * b)).symm
      | false =>
          rw [if_pos rfl, if_neg Bool.noConfusion, Nat.zero_add,
            Nat.add_comm 1 (countRaise false l), ← Nat.add_assoc, Nat.add_comm (2 * b)]
          exact (Nat.succ_mul (countRaise true l + countRaise false l) (2 * b)).symm
  | .inr (_, _) :: l => by
      show (0 + (0 * (b * 2) + (0 * (b * 2) + 0))) +
        total l (yields (meadowMake b cost) meadowKinds ()) =
        (countRaise true l + countRaise false l) * (2 * b)
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add,
        totalYieldsEq b cost l]

private theorem worthCongr (b cost : Nat) {m₁ m₂ : Item Bool Unit → Nat}
    (h : ∀ c, m₁ c = m₂ c) :
    worth (meadowMake b cost) meadowKinds 1 () m₁ =
      worth (meadowMake b cost) meadowKinds 1 () m₂ := by
  show m₁ (.stock ()) + total meadowKinds (fun k => tally 1 _ k m₁) =
    m₂ (.stock ()) + total meadowKinds (fun k => tally 1 _ k m₂)
  rw [h (.stock ())]
  exact congrArg _ (totalCongr (fun k => totalCongr (fun n => congrArg _ (h _)) _) _)

private theorem drawMemLeCountDraw {z : Bool} {k : Nat}
    {l : List MeadowAct} (h : Sum.inr (z, k) ∈ l) : k ≤ countDraw l := by
  induction l with
  | nil => exact nomatch h
  | cons p l ih =>
      cases p with
      | inl _ =>
          cases h with
          | tail _ h' => exact ih h'
      | inr wk =>
          cases wk with
          | mk w j =>
              cases h with
              | head => exact Nat.le_add_right _ _
              | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_add_left _ _)

private theorem twoDrawsLeCountDraw {kA kB : Nat}
    {l : List MeadowAct} (hA : Sum.inr (true, kA) ∈ l) (hB : Sum.inr (false, kB) ∈ l) :
    kA + kB ≤ countDraw l := by
  induction l with
  | nil => exact nomatch hA
  | cons p l ih =>
      cases p with
      | inl _ =>
          cases hA with
          | tail _ hA' =>
              cases hB with
              | tail _ hB' => exact ih hA' hB'
      | inr wk =>
          cases wk with
          | mk w k =>
              show kA + kB ≤ k + countDraw l
              cases hA with
              | head =>
                  cases hB with
                  | tail _ hB' => exact Nat.add_le_add_left (drawMemLeCountDraw hB') kA
              | tail _ hA' =>
                  cases hB with
                  | head =>
                      rw [Nat.add_comm kA kB]
                      exact Nat.add_le_add_left (drawMemLeCountDraw hA') kB
                  | tail _ hB' =>
                      exact Nat.le_trans (ih hA' hB') (Nat.le_add_left _ _)

/-- **T4.2a:** Every single step under `ν_para` (even under `meadowEnactRelaxed`) drops `worth` by
at least `2`, so every 2-turn window drops `worth` by at least `4`. -/
theorem meadow_para_step_drop {b cost : Nat} (hSurp : cost < 2 * b)
    {m m' : Item Bool Unit → Nat} {l : List MeadowAct}
    (hStep : (meadowEnactRelaxed b cost () (meadowPara b cost)).step m l m') :
    worth (meadowMake b cost) meadowKinds 1 () m' + 2 ≤
      worth (meadowMake b cost) meadowKinds 1 () m := by
  let h := meadowSurplus b cost
  let r := countRaise true l + countRaise false l
  have hrLe : r ≤ 2 := Nat.add_le_add hStep.1.1 hStep.1.2.1
  have hDraw : (h + 1) + (h + 1) ≤ countDraw l :=
    twoDrawsLeCountDraw hStep.1.2.2.2.1 hStep.1.2.2.2.2
  have hBook := (forming (meadowMake b cost) meadowKinds 1).bookOne
    (worthAdds (meadowMake b cost) meadowKinds 1 ()) hStep.2.1.2
  rw [sumTaken, sumGiven (meadowFits b cost), totalTakesEq, totalYieldsEq] at hBook
  have hOlder : worth (meadowMake b cost) meadowKinds 1 ()
      ((forming (meadowMake b cost) meadowKinds 1).wear
        ((forming (meadowMake b cost) meadowKinds 1).rest l m)) =
      worth (meadowMake b cost) meadowKinds 1 ()
        ((forming (meadowMake b cost) meadowKinds 1).rest l m) :=
    worthOlder (meadowMake b cost) meadowKinds 1 () _
  rw [hOlder] at hBook
  have hEq : worth (meadowMake b cost) meadowKinds 1 () m' + (r * cost + countDraw l) =
      worth (meadowMake b cost) meadowKinds 1 () m + r * (2 * b) := by
    rw [worthCongr b cost hStep.2.2]
    exact addRightCancel (worth (meadowMake b cost) meadowKinds 1 ()
      ((forming (meadowMake b cost) meadowKinds 1).rest l m)) hBook
  have hYieldSplit : r * (2 * b) = r * cost + r * h := by
    rw [← meadowSurplus_add hSurp, Nat.mul_add]
  rw [hYieldSplit] at hEq
  have hCancel : worth (meadowMake b cost) meadowKinds 1 () m' + countDraw l =
      worth (meadowMake b cost) meadowKinds 1 () m + r * h :=
    addLeftCancel (k := r * cost) (by
      rw [Nat.add_left_comm (r * cost), Nat.add_left_comm (r * cost)]
      exact hEq)
  have hrH : r * h ≤ 2 * h := Nat.mul_le_mul_right h hrLe
  have hIne : worth (meadowMake b cost) meadowKinds 1 () m' + ((h + 1) + (h + 1)) ≤
      worth (meadowMake b cost) meadowKinds 1 () m + 2 * h :=
    Nat.le_trans (Nat.add_le_add_left hDraw _)
      (hCancel ▸ Nat.add_le_add_left hrH _)
  have hTwo : (h + 1) + (h + 1) = 2 * h + 2 := by
    rw [Nat.two_mul, Nat.add_add_add_comm]
  rw [hTwo] at hIne
  exact leOfAddLeAddRight (2 * h) (by
    rw [Nat.add_assoc, Nat.add_comm 2 (2 * h), ← Nat.add_assoc]
    exact hIne)

theorem meadow_para_two_step_drop {b cost : Nat} (hSurp : cost < 2 * b)
    {m m₁ m₂ : Item Bool Unit → Nat} {l₀ l₁ : List MeadowAct}
    (h1 : (meadowEnactRelaxed b cost () (meadowPara b cost)).step m l₀ m₁)
    (h2 : (meadowEnactRelaxed b cost () (meadowPara b cost)).step m₁ l₁ m₂) :
    worth (meadowMake b cost) meadowKinds 1 () m₂ + 4 ≤
      worth (meadowMake b cost) meadowKinds 1 () m := by
  have d1 := meadow_para_step_drop hSurp h1
  have d2 := meadow_para_step_drop hSurp h2
  exact Nat.le_trans (Nat.add_le_add_right d2 2) d1

/-- **T4.2b:** When `worth m < 4`, `ν_para = ⟨false, h + 1, h + 1⟩` cannot take a single step
(`¬ CanStep`), killing `LiveViable`'s base case with zero `DC`. -/
theorem meadow_para_low_worth_not_canStep {b cost : Nat} (hSurp : cost < 2 * b)
    {m : Item Bool Unit → Nat}
    (hLow : worth (meadowMake b cost) meadowKinds 1 () m < 4) :
    ¬ CanStep (meadowEnactRelaxed b cost () (meadowPara b cost)) m := by
  intro ⟨l, _, hStep⟩
  have hPos : 1 ≤ meadowSurplus b cost := meadowSurplus_pos hSurp
  have hFour : 4 ≤ (meadowSurplus b cost + 1) + (meadowSurplus b cost + 1) :=
    Nat.add_le_add (Nat.succ_le_succ hPos) (Nat.succ_le_succ hPos)
  have hDraw : (meadowSurplus b cost + 1) + (meadowSurplus b cost + 1) ≤ countDraw l :=
    twoDrawsLeCountDraw hStep.1.2.2.2.1 hStep.1.2.2.2.2
  have hCan : total l (fun p => (meadowMake b cost).takes p ()) ≤ m (.stock ()) := by
    have := hStep.2.1.2.1 (.stock ())
    rw [totalIs] at this
    exact this
  rw [totalTakesEq] at hCan
  have hStockLeWorth : m (.stock ()) ≤ worth (meadowMake b cost) meadowKinds 1 () m :=
    Nat.le_add_right _ _
  have hGe4 : 4 ≤ worth (meadowMake b cost) meadowKinds 1 () m :=
    Nat.le_trans hFour (Nat.le_trans hDraw
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hCan hStockLeWorth)))
  exact Nat.not_lt_of_ge hGe4 hLow

/-- **`ν_para = ⟨false, h + 1, h + 1⟩` is NOT `SelfSustaining` from ANY state `m`** (even under
`meadowEnactRelaxed`, by direct induction on `k` with `worth m < 4 * k`, zero `DC`). -/
theorem meadow_para_not_selfSustaining_relaxed {b cost : Nat} (hSurp : cost < 2 * b)
    (m : Item Bool Unit → Nat) :
    ¬ SelfSustaining (meadowEnactRelaxed b cost) (fun _ _ => meadowEnactable) m ()
        (meadowPara b cost) := by
  have hAux : ∀ k m, worth (meadowMake b cost) meadowKinds 1 () m < 4 * k →
      ¬ SelfSustaining (meadowEnactRelaxed b cost) (fun _ _ => meadowEnactable) m ()
          (meadowPara b cost) := by
    intro k
    induction k with
    | zero =>
        intro m hm
        exact absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
        intro m hm hLive
        cases k with
        | zero =>
            exact meadow_para_low_worth_not_canStep hSurp hm (hLive m (Reach.refl _ m)).2
        | succ k' =>
            obtain ⟨l₀, m₁, h1⟩ := (hLive m (Reach.refl _ m)).2
            obtain ⟨l₁, m₂, h2⟩ := (hLive m₁ (Reach.ofStep h1)).2
            have hDrop := meadow_para_two_step_drop hSurp h1 h2
            have hLt : worth (meadowMake b cost) meadowKinds 1 () m₂ < 4 * (k' + 1) := by
              have hStep := Nat.lt_of_le_of_lt hDrop hm
              rw [Nat.mul_succ] at hStep
              exact Nat.lt_of_add_lt_add_right hStep
            exact ih m₂ hLt (fun t ht => hLive t (Reach.trans
              (Reach.trans (Reach.ofStep h1) (Reach.ofStep h2)) ht))
  exact hAux (worth (meadowMake b cost) meadowKinds 1 () m + 1) m (by
    have h1 : worth (meadowMake b cost) meadowKinds 1 () m <
        worth (meadowMake b cost) meadowKinds 1 () m + 1 := Nat.lt_succ_self _
    have h2 : worth (meadowMake b cost) meadowKinds 1 () m + 1 ≤
        4 * (worth (meadowMake b cost) meadowKinds 1 () m + 1) := by
      have := Nat.mul_le_mul_right (worth (meadowMake b cost) meadowKinds 1 () m + 1)
        (show 1 ≤ 4 from Nat.succ_le_succ (Nat.zero_le 3))
      rw [Nat.one_mul] at this
      exact this
    exact Nat.lt_of_lt_of_le h1 h2)

theorem meadow_para_not_selfSustaining {b cost : Nat} (hSurp : cost < 2 * b)
    (m : Item Bool Unit → Nat) :
    ¬ SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) m ()
        (meadowPara b cost) := by
  have hAux : ∀ k m, worth (meadowMake b cost) meadowKinds 1 () m < 4 * k →
      ¬ SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) m ()
          (meadowPara b cost) := by
    intro k
    induction k with
    | zero =>
        intro m hm
        exact absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
        intro m hm hLive
        cases k with
        | zero =>
            refine meadow_para_low_worth_not_canStep hSurp hm ?_
            obtain ⟨l, m', hStep⟩ := (hLive m (Reach.refl _ m)).2
            exact ⟨l, m', meadowEnact_toRelaxed hStep⟩
        | succ k' =>
            obtain ⟨l₀, m₁, h1⟩ := (hLive m (Reach.refl _ m)).2
            obtain ⟨l₁, m₂, h2⟩ := (hLive m₁ (Reach.ofStep h1)).2
            have hDrop := meadow_para_two_step_drop hSurp
              (meadowEnact_toRelaxed h1) (meadowEnact_toRelaxed h2)
            have hLt : worth (meadowMake b cost) meadowKinds 1 () m₂ < 4 * (k' + 1) := by
              have hStep := Nat.lt_of_le_of_lt hDrop hm
              rw [Nat.mul_succ] at hStep
              exact Nat.lt_of_add_lt_add_right hStep
            exact ih m₂ hLt (fun t ht => hLive t (Reach.trans
              (Reach.trans (Reach.ofStep h1) (Reach.ofStep h2)) ht))
  exact hAux (worth (meadowMake b cost) meadowKinds 1 () m + 1) m (by
    have h1 : worth (meadowMake b cost) meadowKinds 1 () m <
        worth (meadowMake b cost) meadowKinds 1 () m + 1 := Nat.lt_succ_self _
    have h2 : worth (meadowMake b cost) meadowKinds 1 () m + 1 ≤
        4 * (worth (meadowMake b cost) meadowKinds 1 () m + 1) := by
      have := Nat.mul_le_mul_right (worth (meadowMake b cost) meadowKinds 1 () m + 1)
        (show 1 ≤ 4 from Nat.succ_le_succ (Nat.zero_le 3))
      rw [Nat.one_mul] at this
      exact this
    exact Nat.lt_of_lt_of_le h1 h2)

/-- **T4.3 (Unified survival theorem):** Every unblocked norm with `kA + kB ≤ 2 * h` is
`SelfSustaining` from `meadowSteady b` (`Le (meadowSteady b)` is an inductive invariant inside
`meadowEnactable ∧ CanStep`). -/
theorem meadow_balanced_selfSustaining {b cost : Nat} (hSurp : cost < 2 * b)
    (ν : MeadowNorm) (hOpen : ν.blockB = false)
    (hBal : ν.kA + ν.kB ≤ 2 * meadowSurplus b cost) :
    SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () ν := by
  let lAct : List MeadowAct :=
    [.inl true, .inl false, .inr (true, ν.kA), .inr (false, ν.kB)]
  have hNormAct : normAllows ν lAct :=
    ⟨fun _ => ⟨rfl, rfl⟩,
     fun hTrue => absurd (hOpen.symm.trans hTrue) Bool.noConfusion,
     show ν.kA + (ν.kB + 0) = ν.kA + ν.kB from by rw [Nat.add_zero],
     .tail _ (.tail _ (.head _)),
     .tail _ (.tail _ (.tail _ (.head _)))⟩
  have hTakesLe : ∀ l, normAllows ν l →
      total l (fun p => (meadowMake b cost).takes p ()) ≤ 4 * b := by
    intro l hN
    have ⟨hT, hF⟩ := hN.1 hOpen
    rw [totalTakesEq, hT, hF, hN.2.2.1]
    have h1 : (1 + 1) * cost + (ν.kA + ν.kB) ≤ 2 * cost + 2 * meadowSurplus b cost :=
      Nat.add_le_add_left hBal _
    have h2 : 2 * cost + 2 * meadowSurplus b cost = 4 * b := by
      rw [← Nat.mul_add, meadowSurplus_add hSurp, ← mulAssocNat]
    exact h2 ▸ h1
  have hInv : Invariant (meadowEnact b cost () ν) (Le (meadowSteady b)) := by
    intro m l m' hStep hm c
    have ⟨hT, hF⟩ := hStep.1.1 hOpen
    rw [hStep.2.2]
    cases c with
    | part k n =>
        rw [meadow_after_part]
        cases n with
        | zero =>
            rw [if_neg (fun he => Nat.noConfusion (Nat.succ.inj he)),
                Nat.zero_add, if_pos (Nat.succ_pos 0)]
            exact hm (.part k 1)
        | succ n' =>
            cases n' with
            | zero =>
                rw [if_pos rfl, if_neg (Nat.lt_irrefl 1), Nat.add_zero]
                cases k with
                | true => rw [hT]; exact Nat.le_refl 1
                | false => rw [hF]; exact Nat.le_refl 1
            | succ _ => exact Nat.zero_le _
    | stock u =>
        cases u
        rw [meadow_after_stock, hT, hF]
        have hPartSum : b + b ≤ b * m (.part false 1) + b * m (.part true 1) :=
          Nat.add_le_add
            (by have := Nat.mul_le_mul_left b (hm (.part false 1))
                change b * 1 ≤ b * m (.part false 1) at this
                rw [Nat.mul_one] at this; exact this)
            (by have := Nat.mul_le_mul_left b (hm (.part true 1))
                change b * 1 ≤ b * m (.part true 1) at this
                rw [Nat.mul_one] at this; exact this)
        have h4b : 4 * b = (1 + 1) * b + (b + b) := by
          show 4 * b = 2 * b + (b + b)
          rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.succ_mul 1, Nat.succ_mul 0, Nat.zero_mul,
            Nat.zero_add, Nat.add_assoc]
        show 4 * b ≤ (1 + 1) * b +
          ((m (.stock ()) - total l (fun p => (meadowMake b cost).takes p ())) +
            (b * m (.part false 1) + b * m (.part true 1)))
        rw [h4b]
        exact Nat.add_le_add_left (Nat.le_trans hPartSum (Nat.le_add_left _ _)) _
  intro t ht
  have hLeT : Le (meadowSteady b) t := hInv.reach ht (leRefl _)
  refine ⟨⟨⟨true, 0, rfl, Nat.lt_of_lt_of_le (Nat.succ_pos 0) (hLeT (.part true 0))⟩,
           ⟨false, 0, rfl, Nat.lt_of_lt_of_le (Nat.succ_pos 0) (hLeT (.part false 0))⟩⟩,
          lAct, (turns (meadowMake b cost) meadowKinds 1).after lAct t,
          hNormAct, ?_, fun _ => rfl⟩
  refine ⟨fun p hp => ?_, fun c => ?_, fun _ _ _ => Nat.zero_le _⟩
  · change p ∈ [.inl true, .inl false, .inr (true, ν.kA), .inr (false, ν.kB)] at hp
    cases hp with
    | head => exact Or.inr ⟨false, 0, rfl, Nat.lt_of_lt_of_le (Nat.succ_pos 0) (hLeT (.part false 1))⟩
    | tail _ hp =>
        cases hp with
        | head => exact Or.inr ⟨true, 0, rfl, Nat.lt_of_lt_of_le (Nat.succ_pos 0) (hLeT (.part true 1))⟩
        | tail _ hp =>
            cases hp with
            | head => exact Or.inl trivial
            | tail _ hp =>
                cases hp with
                | head => exact Or.inl trivial
                | tail _ h => exact nomatch h
  · cases c with
    | stock u =>
        cases u
        rw [totalIs]
        exact Nat.le_trans (hTakesLe lAct hNormAct) (hLeT (.stock ()))
    | part k n => rw [partsUntaken]; exact Nat.zero_le _

/-- **T4 summary theorem (`meadowNorms_separation`):** for any symbolic `b, cost` with `cost < 2 * b`,
`h := 2 * b - cost > 0`:
- `ν_block` and `ν_para` fail `SelfSustaining`,
- the 4 regimes `ν_sym`, `ν_asym`, `ν_asym'`, `ν_quiet` all satisfy `SelfSustaining` and are
  pairwise distinct,
- hence `¬ ParamIndep SelfSustaining` (`T3b` fires), while `SelfSustaining` cannot entail
  symmetry (`kA = kB`), `B`-slack (`0 < kB`), or full surplus extraction (`kA + kB = 2 * h`). -/
theorem meadowNorms_separation {b cost : Nat} (hSurp : cost < 2 * b) :
    let h := meadowSurplus b cost
    (¬ SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () meadowBlock) ∧
    (¬ SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () (meadowPara b cost)) ∧
    SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () (meadowSym b cost) ∧
    SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () (meadowAsym b cost) ∧
    SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () (meadowAsym' b cost) ∧
    SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () meadowQuiet ∧
    (meadowSym b cost ≠ meadowAsym b cost ∧ meadowSym b cost ≠ meadowAsym' b cost ∧
     meadowSym b cost ≠ meadowQuiet ∧ meadowAsym b cost ≠ meadowAsym' b cost ∧
     meadowAsym b cost ≠ meadowQuiet ∧ meadowAsym' b cost ≠ meadowQuiet) ∧
    ¬ ParamIndep (SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b)) ∧
    ¬ (∀ ν, SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () ν → ν.kA = ν.kB) ∧
    ¬ (∀ ν, SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () ν → 0 < ν.kB) ∧
    ¬ (∀ ν, SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () ν → ν.kA + ν.kB = 2 * h) := by
  intro h
  have hPos : 0 < h := meadowSurplus_pos hSurp
  have hSym : SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () (meadowSym b cost) :=
    meadow_balanced_selfSustaining hSurp _ rfl (Nat.le_of_eq (Nat.two_mul h).symm)
  have hAsym : SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () (meadowAsym b cost) :=
    meadow_balanced_selfSustaining hSurp _ rfl (Nat.le_of_eq (Nat.add_zero _))
  have hAsym' : SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () (meadowAsym' b cost) :=
    meadow_balanced_selfSustaining hSurp _ rfl (Nat.le_of_eq (Nat.zero_add _))
  have hQuiet : SelfSustaining (meadowEnact b cost) (fun _ _ => meadowEnactable) (meadowSteady b) () meadowQuiet :=
    meadow_balanced_selfSustaining hSurp _ rfl (Nat.zero_le _)
  have hNeH2H : h ≠ 2 * h := fun he => by
    rw [Nat.two_mul] at he
    have hz : 0 = h := addLeftCancel (k := h) (b := h) ((Nat.add_zero h).trans he)
    exact Nat.lt_irrefl 0 (hz ▸ hPos)
  have hNeH0 : h ≠ 0 := fun he => Nat.lt_irrefl 0 (he ▸ hPos)
  have hNe2H0 : 2 * h ≠ 0 := fun he => by
    rw [Nat.two_mul] at he
    exact hNeH0 (leOfAddLeRight (Nat.le_of_eq he) |> fun hle => Nat.le_antisymm hle (Nat.zero_le _))
  exact ⟨meadow_block_not_selfSustaining b cost (meadowSteady b),
         meadow_para_not_selfSustaining hSurp (meadowSteady b),
         hSym, hAsym, hAsym', hQuiet,
         ⟨fun he => hNeH2H (congrArg MeadowNorm.kA he),
          fun he => hNeH2H (congrArg MeadowNorm.kB he),
          fun he => hNeH0 (congrArg MeadowNorm.kA he),
          fun he => hNe2H0 (congrArg MeadowNorm.kA he),
          fun he => hNe2H0 (congrArg MeadowNorm.kA he),
          fun he => hNe2H0 (congrArg MeadowNorm.kB he)⟩,
         enactment_breaks_paramIndep _ _ _ hSym (meadow_block_not_selfSustaining b cost _),
         fun hall => hNe2H0 (hall _ hAsym),
         fun hall => Nat.lt_irrefl 0 (hall _ hAsym),
         fun hall => hNe2H0 (hall _ hQuiet).symm⟩

/-- **T4.4:** Finite bounded-age state representation (`N = 1`) so that `swapMeadowState_invol`
holds by `rfl` with ZERO `funext` / ZERO `Quot.sound` axioms. -/
structure MeadowState where
  stock : Nat
  partF0 : Nat
  partF1 : Nat
  partT0 : Nat
  partT1 : Nat

def MeadowState.toItem (s : MeadowState) : Item Bool Unit → Nat
  | .stock () => s.stock
  | .part false 0 => s.partF0
  | .part false 1 => s.partF1
  | .part false (_ + 2) => 0
  | .part true 0 => s.partT0
  | .part true 1 => s.partT1
  | .part true (_ + 2) => 0

def meadowSteadyState (b : Nat) : MeadowState := ⟨4 * b, 1, 1, 1, 1⟩

/-- Single parameter-tagged process over all unblocked norms `(kA, kB)`. -/
def meadowOpenProc (b cost : Nat) :
    Process ((Nat × Nat) × MeadowState) (List MeadowAct) where
  step s l t :=
    s.1 = t.1 ∧
      (meadowEnact b cost () ⟨false, s.1.1, s.1.2⟩).step s.2.toItem l t.2.toItem

def swapMeadowState (s : MeadowState) : MeadowState :=
  ⟨s.stock, s.partT0, s.partT1, s.partF0, s.partF1⟩

def swapMeadowAct : MeadowAct → MeadowAct
  | .inl z => .inl (!z)
  | .inr (z, k) => .inr (!z, k)

def swapMeadowTag (s : (Nat × Nat) × MeadowState) :
    (Nat × Nat) × MeadowState :=
  ((s.1.2, s.1.1), swapMeadowState s.2)

private theorem swapMeadowState_toItem (s : MeadowState) (c : Item Bool Unit) :
    (swapMeadowState s).toItem c = s.toItem (match c with
      | .stock () => .stock ()
      | .part k n => .part (!k) n) := by
  cases c with
  | stock u => cases u; rfl
  | part k n =>
      cases k <;> cases n with
      | zero => rfl
      | succ n' => cases n' <;> rfl

private theorem swapMeadowAct_invol (a : MeadowAct) :
    swapMeadowAct (swapMeadowAct a) = a := by
  cases a with
  | inl z => cases z <;> rfl
  | inr zk =>
      cases zk with
      | mk z k => cases z <;> rfl

private theorem mapSwapMeadowActInvol (l : List MeadowAct) :
    (l.map swapMeadowAct).map swapMeadowAct = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      show swapMeadowAct (swapMeadowAct a) :: (l.map swapMeadowAct).map swapMeadowAct = a :: l
      rw [swapMeadowAct_invol, ih]

private theorem countRaise_swap (z : Bool) :
    ∀ l : List MeadowAct, countRaise (!z) (l.map swapMeadowAct) = countRaise z l
  | [] => rfl
  | .inl w :: l => by
      show (if (!w) = (!z) then 1 else 0) + countRaise (!z) (l.map swapMeadowAct) =
        (if w = z then 1 else 0) + countRaise z l
      rw [countRaise_swap z l]
      cases w <;> cases z <;> rfl
  | .inr _ :: l => countRaise_swap z l

private theorem countDraw_swap :
    ∀ l : List MeadowAct, countDraw (l.map swapMeadowAct) = countDraw l
  | [] => rfl
  | .inl _ :: l => countDraw_swap l
  | .inr (_, k) :: l => congrArg (k + ·) (countDraw_swap l)

private theorem memMapSwap {a : MeadowAct} :
    ∀ {l : List MeadowAct}, a ∈ l → swapMeadowAct a ∈ l.map swapMeadowAct
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (memMapSwap h)

private theorem normAllows_swap {kA kB : Nat} {l : List MeadowAct} :
    normAllows ⟨false, kB, kA⟩ (l.map swapMeadowAct) ↔ normAllows ⟨false, kA, kB⟩ l := by
  have fwd : ∀ {a b : Nat} {xs : List MeadowAct},
      normAllows ⟨false, a, b⟩ xs → normAllows ⟨false, b, a⟩ (xs.map swapMeadowAct) :=
    fun ⟨hOpen, _, hDraw, hA, hB⟩ =>
      have ⟨hT, hF⟩ := hOpen rfl
      ⟨fun _ =>
         ⟨by rw [show true = !false from rfl, countRaise_swap]; exact hF,
          by rw [show false = !true from rfl, countRaise_swap]; exact hT⟩,
       Bool.noConfusion,
       by rw [countDraw_swap, hDraw, Nat.add_comm],
       memMapSwap hB,
       memMapSwap hA⟩
  exact ⟨fun h => by
      have h' := fwd h
      rw [mapSwapMeadowActInvol] at h'
      exact h',
    fwd⟩

private theorem totalTakesSwap (b cost : Nat) :
    ∀ l : List MeadowAct,
      total (l.map swapMeadowAct) (fun p => (meadowMake b cost).takes p ()) =
      total l (fun p => (meadowMake b cost).takes p ())
  | [] => rfl
  | .inl _ :: l => congrArg (cost + ·) (totalTakesSwap b cost l)
  | .inr (_, k) :: l => congrArg (k + ·) (totalTakesSwap b cost l)

private theorem beside_swap (b cost : Nat) {l : List MeadowAct} {s : MeadowState}
    (h : Beside (meadowMake b cost) l s.toItem) :
    Beside (meadowMake b cost) (l.map swapMeadowAct) (swapMeadowState s).toItem := by
  induction l with
  | nil => intro _ hp; exact nomatch hp
  | cons p l ih =>
      intro q hq
      cases hq with
      | head =>
          cases p with
          | inr _ => exact Or.inl trivial
          | inl z =>
              cases h (.inl z) (.head _) with
              | inl hF => exact False.elim hF
              | inr hSup =>
                  obtain ⟨j, n, hj, hPos⟩ := hSup
                  refine Or.inr ⟨!j, n, ?_, ?_⟩
                  · cases z <;> cases j <;> first | rfl | exact Bool.noConfusion hj
                  · rw [swapMeadowState_toItem]
                    cases j <;> exact hPos
      | tail _ hq' => exact ih (fun x hx => h x (.tail _ hx)) q hq'

private theorem afterSwapPt (b cost : Nat) (l : List MeadowAct) (s : MeadowState)
    (c : Item Bool Unit) :
    (turns (meadowMake b cost) meadowKinds 1).after (l.map swapMeadowAct)
      (swapMeadowState s).toItem c =
    (turns (meadowMake b cost) meadowKinds 1).after l s.toItem (match c with
      | .stock () => .stock ()
      | .part k n => .part (!k) n) := by
  cases c with
  | part k n =>
      rw [meadow_after_part, meadow_after_part]
      have h1 : countRaise k (l.map swapMeadowAct) = countRaise (!k) l := by
        have := countRaise_swap (!k) l
        cases k <;> exact this
      rw [h1]
      cases Nat.decLt n 1 with
      | isFalse hf => rw [if_neg hf, if_neg hf]
      | isTrue ht => rw [if_pos ht, if_pos ht, swapMeadowState_toItem]
  | stock u =>
      cases u
      rw [meadow_after_stock, meadow_after_stock, totalTakesSwap]
      have hT : countRaise true (l.map swapMeadowAct) = countRaise false l :=
        countRaise_swap false l
      have hF : countRaise false (l.map swapMeadowAct) = countRaise true l :=
        countRaise_swap true l
      rw [hT, hF, Nat.add_comm (countRaise false l) (countRaise true l)]
      show _ + ((s.stock - _) + (b * s.partT1 + b * s.partF1)) =
        _ + ((s.stock - _) + (b * s.partF1 + b * s.partT1))
      rw [Nat.add_comm (b * s.partT1) (b * s.partF1)]

/-- Genuine `EncounterSediment.ProcessAuto` witness on the single parameter-tagged process
`meadowOpenProc b cost` (strict zero axioms: `leftInv`/`rightInv` hold by `rfl`). -/
def meadowOpenSwapAuto (b cost : Nat) : ProcessAuto (meadowOpenProc b cost) where
  fwd := swapMeadowTag
  inv := swapMeadowTag
  actFwd := List.map swapMeadowAct
  actInv := List.map swapMeadowAct
  leftInv _ := rfl
  rightInv _ := rfl
  actLeft := mapSwapMeadowActInvol
  actRight := mapSwapMeadowActInvol
  stepIff s l t := by
    have fwd : ∀ s l t, (meadowOpenProc b cost).step s l t →
        (meadowOpenProc b cost).step (swapMeadowTag s) (l.map swapMeadowAct) (swapMeadowTag t) := by
      intro s l t ⟨hTag, hNorm, hCan, hEq⟩
      refine ⟨congrArg (fun p : Nat × Nat => (p.2, p.1)) hTag,
        normAllows_swap.mpr hNorm,
        ⟨beside_swap b cost hCan.1,
         ⟨fun c => by
            cases c with
            | stock u =>
                cases u
                dsimp only [swapMeadowTag]
                rw [totalIs]
                show total (l.map swapMeadowAct) (fun p => (meadowMake b cost).takes p ()) ≤
                  (swapMeadowState s.2).toItem (.stock ())
                rw [totalTakesSwap]
                have := hCan.2.1 (.stock ())
                rw [totalIs] at this
                exact this
            | part k n => rw [partsUntaken]; exact Nat.zero_le _,
          fun _ _ _ => Nat.zero_le _⟩⟩,
        fun c => ?_⟩
      dsimp only [swapMeadowTag]
      rw [swapMeadowState_toItem, afterSwapPt, hEq]
    exact ⟨fun h => by
        have h' := fwd _ _ _ h
        rw [mapSwapMeadowActInvol] at h'
        exact h',
      fwd s l t⟩

/-- **Symmetry-forced `独 ⊭`:** any `ProcessAuto`-invariant predicate on `meadowOpenProc b cost`
must equate `ν_asym = (2 * h, 0)` and `ν_asym' = (0, 2 * h)`. -/
theorem meadow_asym_processAuto_indist (b cost : Nat)
    (Pred : ((Nat × Nat) × MeadowState) → Prop)
    (hInv : ∀ (φ : ProcessAuto (meadowOpenProc b cost)) s, Pred (φ.fwd s) ↔ Pred s) :
    Pred ((2 * meadowSurplus b cost, 0), meadowSteadyState b) ↔
      Pred ((0, 2 * meadowSurplus b cost), swapMeadowState (meadowSteadyState b)) :=
  (hInv (meadowOpenSwapAuto b cost) ((2 * meadowSurplus b cost, 0), meadowSteadyState b)).symm

end MeadowNorms

end Dao.Alignment.Theory.MutualNourishment
