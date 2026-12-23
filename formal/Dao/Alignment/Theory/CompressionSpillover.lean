import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Compression spillover: four regimes, two failures and one comparison of given policies

(`Dao.Alignment.Theory.CompressionSpillover`)

Modernized harvest of the historical Grade-A/B `compression-spillover` suite onto live
`Dao.Core.Kernel.{Arithmetic,Unfolding,Observation,Fixpoint,Boundaries,FiniteLog}`.
Strictly `#[]` zero-axiom (`Init` + `Dao.Core.Kernel.*` ONLY; zero Mathlib, zero `Lean`,
zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `funext`, zero `.injEq`,
zero `sorry`, zero `native_decide`, zero `Becoming.*` imports).

## Contents
1. **Part I · Finite-Prefix & Bounded-Capacity Obstructions (`验 ⊭`)**:
   - `finitePrefixRefutesExactOneWaySeparator` & `soundExclusionRuleDropsLatentFeeder`
   - `noInjectiveIntoShorterList` & `boundedCapacityForcesRegimeFiberSplit`
   - `asymmetryOfFiniteRefutationVsCertification` & `natTraceFiniteRefutationVsCertificationWitness`
2. **Part II · Core Fiber Spillover, Carrying Margin, & Duality**:
   - `ReserveFormation`, `flooredReserveStep`, and `courseViableIffViabilityKernel`
     (bridging directly to `Dao.Core.Kernel.Fixpoint.ViabilityKernel`)
   - `viableCompressedPolicyCarriesOneWayBearer` & `viableCompressedFormationPolicyCarriesOneWayBearer`
   - `spilloverStrictlyWidensBeyondEndogenousScope`
   - `carryingMarginIffForSpillover` & `carryingMarginNonvacuityWitness`
   - `dualTruncationVsSpillover`
   - `sharedLatentInducesStandpointInvariantCare`
3. **Part III · Six-role `PhaseWorld`: four phases, two failures of the inclusive policy
   (`defendedSymmetricPolicy`), and one comparison**:
   - `nicheIsolation` (Phase 1)
   - `crossTagMixing` (Phase 2)
   - `activeParasite` (Phase 3)
   - `mixedBoundedUniquelySelectsDefendedSymmetric` (Phase 4)
   - `scarcityWall` (Failure Wall 1)
   - `stealthParasiteWall` (Failure Wall 2)
   - `exactFeederOutgrowsInclusivePolicy` (comparison: both given policies stay
     viable; the one that leaves out the one-way bearer keeps a larger reserve)
4. **Part IV · Evaluative Boundary (`独 ⊭`) & Architectural Re-Gating**:
   - `compressionSpilloverParamIndep` (instantiating `Boundaries.ParamIndep.notEntails`)
   - `reGatingBreaksStandpointInvariance` & `roleSurfaceReGatingBreaksStandpointInvariance`
   - `compressionSpilloverSynthesisWitness` (collects results above; proves no link between them)

## Honest Scope & `DE-30` Distinction
- **Proved here:** Constructive finite-domain theorems and concrete 6-role ecosystem witnesses
  showing how a reading that merges a needed member with a one-way bearer forces a viable policy to
  include both. That these two are merged is a premise (`hMerge`, or the given `ObsClass3`
  grouping); limited capacity alone only forces some two items to merge. Too little surplus or a
  late drain makes the inclusive policy fail; in a third example it stays viable, but a policy that
  drops the bearer keeps more reserve,
  and why dynamics alone never entail a normative stance (`独 ⊭`).
- **Not proved here:** Does NOT claim empirical validity in real multi-agent or neural systems,
  does NOT derive autonomous open-ended distinction genesis (`Q14`), and does NOT treat bounded
  compression as a normative justification for dropping or keeping one-way bearers.
-/

namespace Dao.Alignment.Theory.CompressionSpillover

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog

universe u v w

/-! ## 0. Local Core Predicates (Self-Contained, Zero `Becoming.*`) -/

/-- Scope strict inclusion (`A ⊊ B`) across `(Pos, Time, Item)`. -/
def ScopeLt {Pos Item : Type}
    (S₁ S₂ : Pos → Nat → Item → Prop) : Prop :=
  (∀ p t x, S₁ p t x → S₂ p t x) ∧
  (∃ p t x, S₂ p t x ∧ ¬ S₁ p t x)

/-- Standpoint invariance: significance does not depend on the evaluator's standpoint `p`. -/
def StandpointInvariant {Pos Item : Type}
    (sig : Pos → Nat → Item → Prop) : Prop :=
  ∀ p q t g, sig p t g → sig q t g

/-- Local closure helper: reflexive-transitive reachability along `recRel`. -/
inductive WithinClosure {F : Type} (recRel : F → F → Prop) : F → F → Prop where
  | refl (x : F) : WithinClosure recRel x x
  | step {x y z : F} : WithinClosure recRel x y → recRel y z → WithinClosure recRel x z

/-- Boundary of a standpoint's closure: items reachable from `center`. -/
def Boundary {F : Type} (recRel : F → F → Prop) (center : F) (g : F) : Prop :=
  WithinClosure recRel center g

/-- Significance restricted to standpoint `p`. -/
def SignificantWithin {Pos Item : Type}
    (sig : Pos → Nat → Item → Prop) (p : Pos) (g : Item) : Prop :=
  ∀ t, sig p t g

/-- Predicate inclusion `P ⊆ Q`. -/
def SubTrue {Item : Type} (P Q : Item → Prop) : Prop :=
  ∀ x, P x → Q x

/-- Invariance across a boundary `B`: if `Q` holds somewhere inside `B`, it holds globally. -/
def BoundaryInvariant {Item : Type} (B Q : Item → Prop) : Prop :=
  ∀ x, B x → Q x → ∀ y, Q y

/-- Unrestricted significance across all standpoints, times, and items. -/
def Unrestricted {Pos Item : Type} (sig : Pos → Nat → Item → Prop) : Prop :=
  ∀ p t g, sig p t g

/-- Index lookup returning `d` when out of bounds (zero axioms). -/
def memberAt {α : Type u} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: rest, i + 1 => memberAt d rest i

theorem memberAt_mem_of_lt {α : Type u} (d : α) :
    ∀ {xs : List α} {i : Nat}, i < xs.length → memberAt d xs i ∈ xs
  | [], _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | a :: _, _ + 1, hlt =>
    .tail a (memberAt_mem_of_lt d (Nat.lt_of_succ_lt_succ hlt))

theorem memberAt_ne_of_lt_distinct {α : Type u} (d : α) :
    ∀ (xs : List α) (i j : Nat), Distinct xs → i < j → j < xs.length →
      memberAt d xs i ≠ memberAt d xs j
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: rest, 0, _ + 1, ⟨hFresh, _⟩, _, hj => fun hEq =>
    hFresh (Eq.subst (motive := fun x => x ∈ rest) hEq.symm
      (memberAt_mem_of_lt d (Nat.lt_of_succ_lt_succ hj)))
  | _ :: rest, i + 1, j + 1, ⟨_, hRest⟩, hij, hj =>
    memberAt_ne_of_lt_distinct d rest i j hRest
      (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

/-- Constructive no-injection lemma directly from `Arithmetic.lengthLeOfMatched`. -/
theorem noInjectiveIntoShorterList {α : Type u} {β : Type v}
    {xs : List α} {ys : List β} (hDist : Distinct xs) (f : α → β)
    (hCover : ∀ x, x ∈ xs → f x ∈ ys)
    (hInj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y)
    (hShort : ys.length < xs.length) : False :=
  Nat.not_le_of_gt hShort
    (lengthLeOfMatched (S := fun x b => f x = b) hDist
      (fun x hx => ⟨f x, hCover x hx, rfl⟩)
      (fun x y _ hx hy hfx hfy => hInj x y hx hy (hfx.trans hfy.symm)))

/-! ## Part I · Finite-Prefix & Bounded-Capacity Obstructions (`验 ⊭`) -/

/-- Whenever two traces agree on `prefixOf T` while splitting `OneWay`, no `prefixOf T`-closed
separator can be both complete and sound. -/
theorem finitePrefixRefutesExactOneWaySeparator {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (OneWay : Tr → Prop)
    {tr₁ tr₂ : Tr} (hAgree : prefixOf T tr₁ = prefixOf T tr₂)
    (hYes : OneWay tr₁) (hNo : ¬ OneWay tr₂)
    (sep : Tr → Prop)
    (hClosed : Closed (fun a b => prefixOf T a = prefixOf T b) sep) :
    ((∀ tr, sep tr → OneWay tr) → ¬ sep tr₁) ∧
    ((∀ tr, OneWay tr → sep tr) → sep tr₂) ∧
    ¬ ((∀ tr, OneWay tr → sep tr) ∧ (∀ tr, sep tr → OneWay tr)) :=
  agreeRefutesExactClassifier (Agree := fun a b => prefixOf T a = prefixOf T b)
    hAgree hYes hNo sep hClosed

/-- Any sound Boolean exclusion rule reading only `prefixOf T` that excludes non-feeders must
also exclude any latent feeder sharing its `T`-prefix with a non-feeder. -/
theorem soundExclusionRuleDropsLatentFeeder {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (NonFeeder : Tr → Prop)
    {trNon trLat : Tr} (hAgree : prefixOf T trNon = prefixOf T trLat)
    (hNon : NonFeeder trNon)
    (excludes : Q → Bool)
    (hSound : ∀ tr, NonFeeder tr → excludes (prefixOf T tr) = true) :
    excludes (prefixOf T trLat) = true := by
  have hRefutes : (fun q => !(excludes q)) (prefixOf T trLat) = false :=
    soundPrefixMonitorPassesBad prefixOf T hAgree hNon (fun q => !(excludes q))
      (fun tr hTr => by
        have hx := hSound tr hTr
        dsimp only
        rw [hx]
        rfl)
  cases hx : excludes (prefixOf T trLat) with
  | true => rfl
  | false =>
    dsimp only at hRefutes
    rw [hx] at hRefutes
    exact Bool.noConfusion hRefutes

/-- **Pigeonhole Capacity Obstruction (`boundedCapacityForcesRegimeFiberSplit`):**
mapping `K` distinct coupling profiles into a code alphabet of length `< K` constructively forces
non-injectivity, a `FiberSplit` on any profile-separating context map `live`, and refutes
`Observation.ExactSummary live q`. -/
theorem boundedCapacityForcesRegimeFiberSplit
    {Profile : Type u} {Code : Type v} {Ctx : Type w}
    (profiles : List Profile) (codes : List Code)
    (q : Profile → Code) (live : Ctx → Profile → Prop)
    (hDist : Distinct profiles)
    (hCover : ∀ p, p ∈ profiles → q p ∈ codes)
    (hShort : codes.length < profiles.length)
    (hSep : ∀ p₁ p₂, p₁ ∈ profiles → p₂ ∈ profiles → p₁ ≠ p₂ →
      ∃ c : Ctx, live c p₁ ∧ ¬ live c p₂) :
    (¬ ∀ p₁ p₂, p₁ ∈ profiles → p₂ ∈ profiles → q p₁ = q p₂ → p₁ = p₂) ∧
    (∃ c : Ctx, FiberSplit q (live c)) ∧
    ¬ ExactSummary live q := by
  have hNotInj : ¬ ∀ p₁ p₂, p₁ ∈ profiles → p₂ ∈ profiles → q p₁ = q p₂ → p₁ = p₂ :=
    fun hInj => noInjectiveIntoShorterList hDist q hCover hInj hShort
  have hSplit : ∃ c : Ctx, FiberSplit q (live c) := by
    cases profiles with
    | nil => exact absurd hShort (Nat.not_lt_zero _)
    | cons p₀ rest =>
      have hLenPos : codes.length < (p₀ :: rest).length := hShort
      have hInCodes : ∀ n, n ≤ codes.length →
          q (memberAt p₀ (p₀ :: rest) n) ∈ codes := fun n hn =>
        hCover _ (memberAt_mem_of_lt p₀ (Nat.lt_of_le_of_lt hn hLenPos))
      obtain ⟨i, j, hij, hjLen, hqEq⟩ :=
        revisitsWithin codes (fun n => q (memberAt p₀ (p₀ :: rest) n)) hInCodes
      have hjLt : j < (p₀ :: rest).length := Nat.lt_of_le_of_lt hjLen hLenPos
      have hiLt : i < (p₀ :: rest).length := Nat.lt_trans hij hjLt
      have hp₁Mem : memberAt p₀ (p₀ :: rest) i ∈ p₀ :: rest :=
        memberAt_mem_of_lt p₀ hiLt
      have hp₂Mem : memberAt p₀ (p₀ :: rest) j ∈ p₀ :: rest :=
        memberAt_mem_of_lt p₀ hjLt
      have hpNe : memberAt p₀ (p₀ :: rest) i ≠ memberAt p₀ (p₀ :: rest) j :=
        memberAt_ne_of_lt_distinct p₀ (p₀ :: rest) i j hDist hij hjLt
      obtain ⟨c, hc₁, hc₂⟩ := hSep _ _ hp₁Mem hp₂Mem hpNe
      exact ⟨c, memberAt p₀ (p₀ :: rest) i, memberAt p₀ (p₀ :: rest) j, hqEq, hc₁, hc₂⟩
  have hNoExact : ¬ ExactSummary live q := by
    intro hEx
    obtain ⟨c, x, y, hq, hx, hny⟩ := hSplit
    have hEqCtx := (exactSummaryIffFibers live q).mp hEx x y hq c
    exact hny (hEqCtx.mp hx)
  exact ⟨hNotInj, hSplit, hNoExact⟩

/-- Active extraction within horizon `T`: some step `t ≤ T` exhibits strictly positive drain. -/
def HasExtractionWithin {Tr : Type u} (drainAt : Tr → Nat → Nat) (T : Nat) (tr : Tr) : Prop :=
  ∃ t, t ≤ T ∧ 0 < drainAt tr t

/-- **Asymmetry of Finite Refutation vs. Eternal Certification (`验 ⊭`):**
active extraction within `T` is finitely refutable (`Closed` under `prefixOf T`), whereas
permanent irrelevance (`∀ t, ZeroReturnAt tr t`) is uncertifiable on any `prefixOf T` admitting a
`FiniteLog.PrefixSplit`, and every sound `prefixOf T` alarm passes the bad trace silently. -/
theorem asymmetryOfFiniteRefutationVsCertification
    {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat)
    (drainAt : Tr → Nat → Nat) (ZeroReturnAt : Tr → Nat → Prop)
    (hZeroNoDrain : ∀ tr t, ZeroReturnAt tr t → drainAt tr t = 0)
    (hPrefixDrain : ∀ a b, prefixOf T a = prefixOf T b → ∀ t, t ≤ T → drainAt a t = drainAt b t)
    {trGood trBad : Tr}
    (hAgree : prefixOf T trGood = prefixOf T trBad)
    (hGood : ∀ t, ZeroReturnAt trGood t)
    (hBad : ¬ ∀ t, ZeroReturnAt trBad t) :
    Closed (fun a b => prefixOf T a = prefixOf T b) (HasExtractionWithin drainAt T) ∧
    (∀ tr, HasExtractionWithin drainAt T tr → ¬ ∀ t, ZeroReturnAt tr t) ∧
    (∀ cert : Tr → Prop, Closed (fun a b => prefixOf T a = prefixOf T b) cert →
      ¬ ((∀ tr, (∀ t, ZeroReturnAt tr t) → cert tr) ∧
         (∀ tr, cert tr → ∀ t, ZeroReturnAt tr t))) ∧
    (∀ refutes : Q → Bool,
      SoundAlarm prefixOf (fun _ => True) (fun tr => ∀ t, ZeroReturnAt tr t) T refutes →
      refutes (prefixOf T trBad) = false) := by
  have hSplit : PrefixSplit prefixOf (fun _ => True) (fun tr => ∀ t, ZeroReturnAt tr t) T :=
    ⟨trGood, trBad, trivial, trivial, hAgree, hGood, hBad⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ⟨t, htLe, htPos⟩ b hEq
    refine ⟨t, htLe, ?_⟩
    rw [← hPrefixDrain a b hEq t htLe]
    exact htPos
  · intro tr ⟨t, _, htPos⟩ hAll
    exact Nat.ne_of_gt htPos (hZeroNoDrain tr t (hAll t))
  · intro cert hClosed
    exact (agreeRefutesExactClassifier
      (Agree := fun a b => prefixOf T a = prefixOf T b)
      (TailProp := fun tr => ∀ t, ZeroReturnAt tr t)
      hAgree hGood hBad cert hClosed).2.2
  · intro refutes hSound
    exact soundAlarmPassesMate trivial hGood hAgree refutes hSound

/-- Concrete finite-prefix trace projection for `Nat → Nat` drain traces. -/
def natTracePrefix : Nat → (Nat → Nat) → List Nat
  | 0, tr => [tr 0]
  | T + 1, tr => tr (T + 1) :: natTracePrefix T tr

theorem natTracePrefixAgreesLe :
    ∀ (T : Nat) (a b : Nat → Nat),
      natTracePrefix T a = natTracePrefix T b → ∀ t, t ≤ T → a t = b t
  | 0, a, b, hEq, 0, _ => (List.cons.inj hEq).1
  | 0, _, _, _, t + 1, hLe => absurd hLe (Nat.not_succ_le_zero t)
  | T + 1, a, b, hEq, t, hLe => by
    have hPair := List.cons.inj hEq
    cases Nat.lt_or_eq_of_le hLe with
    | inl hLt => exact natTracePrefixAgreesLe T a b hPair.2 t (Nat.le_of_lt_succ hLt)
    | inr hAt => exact hAt ▸ hPair.1

/-- Delayed stealth-extraction trace: zero drain up to `T`, drain `1` at `T + 1`. -/
def stealthAfterTrace (T t : Nat) : Nat :=
  cond (Nat.ble t T) 0 1

theorem stealthAfterTracePrefixZero (T : Nat) :
    natTracePrefix T (fun _ => 0) = natTracePrefix T (stealthAfterTrace T) := by
  have hAux : ∀ k, k ≤ T →
      natTracePrefix k (fun _ => 0) = natTracePrefix k (stealthAfterTrace T) := by
    intro k hk
    induction k with
    | zero =>
      unfold natTracePrefix stealthAfterTrace
      rw [(natBleTrueIff 0 T).mpr (Nat.zero_le T)]
      rfl
    | succ m ih =>
      have hmLe : m ≤ T := Nat.le_trans (Nat.le_succ m) hk
      unfold natTracePrefix
      rw [ih hmLe]
      unfold stealthAfterTrace
      rw [(natBleTrueIff (m + 1) T).mpr hk]
      rfl
  exact hAux T (Nat.le_refl T)

/-- Concrete `Nat → Nat` witness for every horizon `T : Nat`. -/
theorem natTraceFiniteRefutationVsCertificationWitness (T : Nat) :
    Closed (fun a b => natTracePrefix T a = natTracePrefix T b)
      (HasExtractionWithin (fun tr t => tr t) T) ∧
    (∀ cert : (Nat → Nat) → Prop,
      Closed (fun a b => natTracePrefix T a = natTracePrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t = 0) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = 0))) := by
  have hAsym := asymmetryOfFiniteRefutationVsCertification
    natTracePrefix T (fun tr t => tr t) (fun tr t => tr t = 0)
    (fun _ _ h => h)
    (natTracePrefixAgreesLe T)
    (stealthAfterTracePrefixZero T)
    (fun _ => rfl)
    (fun hAll => by
      have hStep := hAll (T + 1)
      dsimp only [stealthAfterTrace] at hStep
      cases hb : Nat.ble (T + 1) T with
      | true => exact absurd ((natBleTrueIff (T + 1) T).mp hb) (Nat.not_succ_le_self T)
      | false =>
        rw [hb] at hStep
        exact Nat.noConfusion hStep)
  exact ⟨hAsym.1, hAsym.2.2.1⟩

/-! ## Part II · Reserve Formations, Core Fiber Spillover, & Carrying-Margin Threshold -/

/-- Floored reserve step: stays at `0` once below `floor`, otherwise updates `(r + renew) - draw`. -/
def flooredReserveStep {X : Type} (floor : Nat)
    (renew draw : (X → Bool) → Nat) (c : X → Bool) (r : Nat) : Nat :=
  match Nat.ble floor r with
  | false => 0
  | true => (r + renew c) - draw c

/-- Admit a single item `x` under Boolean equality `eqX`. -/
def admitOne {X : Type} (eqX : X → X → Bool) (c : X → Bool) (x : X) (y : X) : Bool :=
  c y || eqX y x

/-- Finite-item reserve formation with deterministic reserve orbit. -/
structure ReserveFormation (X : Type) where
  items : List X
  eqX : X → X → Bool
  eqX_true : ∀ x y, eqX x y = true ↔ x = y
  floor : Nat
  initRes : Nat
  step : (X → Bool) → Nat → Nat

def ReserveFormation.orbit {X : Type} (F : ReserveFormation X) (c : X → Bool) : Nat → Nat
  | 0 => F.initRes
  | t + 1 => F.step c (F.orbit c t)

/-- A course is viable iff its reserve stays at or above `F.floor` at every step. -/
def ReserveFormation.CourseViable {X : Type} (F : ReserveFormation X) (c : X → Bool) : Prop :=
  ∀ t : Nat, F.floor ≤ F.orbit c t

/-- Every orbit value `F.orbit c t` is reachable from `F.initRes` in `detProcess (F.step c)`. -/
theorem ReserveFormation.orbitReach {X : Type} (F : ReserveFormation X) (c : X → Bool) :
    ∀ t : Nat, Reach (detProcess (F.step c)) F.initRes (F.orbit c t)
  | 0 => Reach.refl _ _
  | t + 1 => Reach.trans (F.orbitReach c t) (Reach.ofStep (a := ()) rfl)

/-- Every state reachable from `F.initRes` in `detProcess (F.step c)` equals `F.orbit c t` for
some `t : Nat`. -/
theorem ReserveFormation.reachEqOrbit {X : Type} (F : ReserveFormation X) (c : X → Bool)
    {r : Nat} (hReach : Reach (detProcess (F.step c)) F.initRes r) :
    ∃ t : Nat, r = F.orbit c t := by
  rcases hReach with ⟨as, hTr⟩
  have hAux : ∀ (xs : List Unit) (a b : Nat) (t0 : Nat),
      a = F.orbit c t0 → Trace (detProcess (F.step c)) a xs b → ∃ t, b = F.orbit c t := by
    intro xs
    induction xs with
    | nil =>
      intro a b t0 ha hT
      have hab : a = b := traceNilIff.mp hT
      exact ⟨t0, hab.symm.trans ha⟩
    | cons u rest ih =>
      intro a b t0 ha hT
      obtain ⟨m, hStep, hRest⟩ := traceConsIff.mp hT
      have hm : m = F.orbit c (t0 + 1) := by
        change m = F.step c (F.orbit c t0)
        rw [← ha]
        exact hStep
      exact ih m b (t0 + 1) hm hRest
  exact hAux as F.initRes r 0 rfl hTr

/-- Exact bridge: `ReserveFormation.CourseViable` coincides with `Fixpoint.ViabilityKernel`. -/
theorem courseViableIffViabilityKernel {X : Type}
    (F : ReserveFormation X) (c : X → Bool) :
    F.CourseViable c ↔
      ViabilityKernel (detProcess (F.step c)) (fun r => F.floor ≤ r) F.initRes := by
  constructor
  · intro hViab r hReach
    obtain ⟨t, rfl⟩ := F.reachEqOrbit c hReach
    exact hViab t
  · intro hKer t
    exact hKer (F.orbit c t) (F.orbitReach c t)

/-- Endogenous relevance at horizon `t`: admitting `x` strictly raises reserve on some course. -/
def ReserveFormation.EndoRelevantAt {X : Type} (F : ReserveFormation X) (t : Nat) (x : X) : Prop :=
  ∃ c : X → Bool, c x = false ∧ F.orbit c t < F.orbit (admitOne F.eqX c x) t

/-- Zero return at all horizons: admitting `x` never strictly raises reserve for any course. -/
def ZeroReturnAtAllHorizons {X : Type} (F : ReserveFormation X) (x : X) : Prop :=
  ∀ (t : Nat) (c : X → Bool), F.orbit (admitOne F.eqX c x) t ≤ F.orbit c t

/-- Sufficient condition for eternal viability under `flooredReserveStep`. -/
theorem flooredSustainableViable {X : Type} (floor : Nat)
    (renew draw : (X → Bool) → Nat) (F : ReserveFormation X)
    (hStep : ∀ c r, F.step c r = flooredReserveStep floor renew draw c r)
    (hFloor : F.floor = floor) (hInit : floor ≤ F.initRes)
    {c : X → Bool} (hSust : draw c ≤ renew c) :
    (∀ t : Nat, F.initRes ≤ F.orbit c t) ∧ F.CourseViable c := by
  have hMono : ∀ t : Nat, F.initRes ≤ F.orbit c t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      show F.initRes ≤ F.step c (F.orbit c k)
      rw [hStep]
      unfold flooredReserveStep
      have hGe : floor ≤ F.orbit c k := Nat.le_trans hInit ih
      rw [(natBleTrueIff floor (F.orbit c k)).mpr hGe]
      have hAdd : draw c + F.initRes ≤ F.orbit c k + renew c :=
        Nat.add_comm F.initRes (draw c) ▸ Nat.add_le_add ih hSust
      exact leSubOfAddLe hAdd
  exact ⟨hMono, fun t => hFloor ▸ Nat.le_trans hInit (hMono t)⟩

/-- **Core Fiber Spillover Theorem (`viableCompressedPolicyCarriesOneWayBearer`):**
via `Observation.mergedReadsAlike`, any compressed readout `judge : Code → W` with unambiguous
Boolean decoding `reads` that admits a load-bearing latent sustainer `x_lat` merged with `x_ow`
(`q x_lat = q x_ow`) MUST also read `true` on `q x_ow`. -/
theorem viableCompressedPolicyCarriesOneWayBearer
    {X : Type u} {Code : Type v} {W : Type w}
    {reads : W → Bool → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → a = b)
    (q : X → Code) (judge : Code → W) {x_lat x_ow : X}
    (hMerge : q x_lat = q x_ow)
    (hLatentTrue : reads (judge (q x_lat)) true)
    (hOneWayDecided : ∃ b : Bool, reads (judge (q x_ow)) b) :
    reads (judge (q x_ow)) true := by
  obtain ⟨b, hb⟩ := hOneWayDecided
  have hEq : true = b :=
    mergedReadsAlike (reads := reads) (same := Eq) hOne hMerge hLatentTrue hb
  exact hEq ▸ hb

/-- `ReserveFormation` specialization of `viableCompressedPolicyCarriesOneWayBearer`. -/
theorem viableCompressedFormationPolicyCarriesOneWayBearer
    {X : Type} {Code : Type}
    (F : ReserveFormation X) (q : X → Code) (policy : Code → Bool)
    {x_lat x_ow : X}
    (hLoadBearing : ∀ c : X → Bool, F.CourseViable c → c x_lat = true)
    (hMerge : q x_lat = q x_ow)
    (hViable : F.CourseViable (fun x => policy (q x))) :
    policy (q x_lat) = true ∧ policy (q x_ow) = true := by
  have hLat : policy (q x_lat) = true := hLoadBearing (fun x => policy (q x)) hViable
  have hOw : policy (q x_ow) = true :=
    viableCompressedPolicyCarriesOneWayBearer
      (reads := fun w b => w = b)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      q policy hMerge hLat ⟨policy (q x_ow), rfl⟩
  exact ⟨hLat, hOw⟩

/-- A zero-return one-way bearer never enters `EndoRelevantAt`, so any care scope covering
`EndoRelevantAt H` and admitting `x_ow` strictly widens `EndoRelevantAt H` in `ScopeLt`. -/
theorem spilloverStrictlyWidensBeyondEndogenousScope
    {X : Type} (F : ReserveFormation X) (H : Nat) {x_ow : X}
    (hZero : ZeroReturnAtAllHorizons F x_ow)
    (careScope : X → Prop)
    (hExtends : ∀ x, F.EndoRelevantAt H x → careScope x)
    (hCarries : careScope x_ow) :
    (∀ t : Nat, ¬ F.EndoRelevantAt t x_ow) ∧
    ScopeLt
      (fun (_ : Unit) (_ : Nat) (x : X) => F.EndoRelevantAt H x)
      (fun (_ : Unit) (_ : Nat) (x : X) => careScope x) := by
  have hNever : ∀ t : Nat, ¬ F.EndoRelevantAt t x_ow := fun t ⟨c, _, hLt⟩ =>
    Nat.not_lt_of_ge (hZero t c) hLt
  exact ⟨hNever, ⟨fun _ _ x hx => hExtends x hx, ⟨(), 0, x_ow, hCarries, hNever H⟩⟩⟩

theorem flooredDeficitStepDrops {X : Type} (floor renewVal drawVal : Nat)
    (hFloorPos : 0 < floor) (hDeficit : renewVal < drawVal) (c : X → Bool) :
    ∀ r, (floor ≤ r →
        flooredReserveStep floor (fun _ => renewVal) (fun _ => drawVal) c r + 1 ≤ r) ∧
      (r < floor →
        flooredReserveStep floor (fun _ => renewVal) (fun _ => drawVal) c r = 0) := by
  intro r
  constructor
  · intro hr
    unfold flooredReserveStep
    rw [(natBleTrueIff floor r).mpr hr]
    have hBound : r + renewVal + 1 ≤ r + drawVal :=
      Nat.add_assoc r renewVal 1 ▸ Nat.add_le_add_left hDeficit r
    cases Nat.lt_or_ge (r + renewVal) drawVal with
    | inl hZero =>
      have hEq0 : (r + renewVal) - drawVal = 0 := subEqZeroOfLe (Nat.le_of_lt hZero)
      rw [hEq0, Nat.zero_add]
      exact Nat.lt_of_lt_of_le hFloorPos hr
    | inr hGe =>
      have hAdd : (r + renewVal) - drawVal + 1 + drawVal ≤ r + drawVal := by
        rw [Nat.add_right_comm ((r + renewVal) - drawVal) 1 drawVal, subAddCancel hGe]
        exact hBound
      exact leOfAddLeAddRight drawVal hAdd
  · intro hlt
    unfold flooredReserveStep
    have hNotLe : ¬ floor ≤ r := Nat.not_le_of_gt hlt
    cases hb : Nat.ble floor r with
    | false => rfl
    | true => exact False.elim (hNotLe ((natBleTrueIff floor r).mp hb))

theorem flooredDeficitOrbitBound {X : Type} (F : ReserveFormation X)
    (renewVal drawVal : Nat) (c : X → Bool)
    (hFloorPos : 0 < F.floor) (hDeficit : renewVal < drawVal)
    (hStep : ∀ r, F.step c r =
      flooredReserveStep F.floor (fun _ => renewVal) (fun _ => drawVal) c r) :
    ∀ t : Nat, F.orbit c t < F.floor ∨ F.orbit c t + t ≤ F.initRes := by
  intro t
  induction t with
  | zero => exact Or.inr (Nat.le_refl F.initRes)
  | succ k ih =>
    cases ih with
    | inl hBelow =>
      left
      show F.step c (F.orbit c k) < F.floor
      rw [hStep (F.orbit c k),
        (flooredDeficitStepDrops F.floor renewVal drawVal hFloorPos hDeficit c (F.orbit c k)).2 hBelow]
      exact hFloorPos
    | inr hBound =>
      cases Nat.lt_or_ge (F.orbit c k) F.floor with
      | inl hBelow =>
        left
        show F.step c (F.orbit c k) < F.floor
        rw [hStep (F.orbit c k),
          (flooredDeficitStepDrops F.floor renewVal drawVal hFloorPos hDeficit c (F.orbit c k)).2 hBelow]
        exact hFloorPos
      | inr hGe =>
        right
        show F.step c (F.orbit c k) + (k + 1) ≤ F.initRes
        rw [hStep (F.orbit c k)]
        have hDrop :=
          (flooredDeficitStepDrops F.floor renewVal drawVal hFloorPos hDeficit c (F.orbit c k)).1 hGe
        have hStepK :
            flooredReserveStep F.floor (fun _ => renewVal) (fun _ => drawVal) c (F.orbit c k) +
              (k + 1) ≤ F.orbit c k + k := by
          rw [Nat.add_comm k 1, ← Nat.add_assoc]
          exact Nat.add_le_add_right hDrop k
        exact Nat.le_trans hStepK hBound

theorem flooredDeficitNotViable {X : Type} (F : ReserveFormation X)
    (renewVal drawVal : Nat) (c : X → Bool)
    (hFloorPos : 0 < F.floor) (hDeficit : renewVal < drawVal)
    (hStep : ∀ r, F.step c r =
      flooredReserveStep F.floor (fun _ => renewVal) (fun _ => drawVal) c r) :
    ¬ F.CourseViable c := by
  intro hViable
  have hAt := hViable (F.initRes + 1)
  cases flooredDeficitOrbitBound F renewVal drawVal c hFloorPos hDeficit hStep (F.initRes + 1) with
  | inl hBelow => exact Nat.not_lt_of_ge hAt hBelow
  | inr hBound =>
    have hTooBig : F.initRes + 1 ≤ F.orbit c (F.initRes + 1) + (F.initRes + 1) :=
      Nat.le_add_left (F.initRes + 1) (F.orbit c (F.initRes + 1))
    exact Nat.not_succ_le_self F.initRes (Nat.le_trans hTooBig hBound)

/-- **Sharp Carrying-Margin Biconditional (`carryingMarginIffForSpillover`):**
when `q` merges load-bearing `x_lat` with one-way `x_ow` (`q x_lat = q x_ow`), a `q`-factored
viable policy exists iff `spilloverCost ≤ baseRenew - baseDraw`. -/
theorem carryingMarginIffForSpillover
    {X Code : Type} (F : ReserveFormation X) (q : X → Code)
    {x_lat x_ow : X} (hMerge : q x_lat = q x_ow)
    (baseRenew baseDraw spilloverCost : Nat)
    (renew draw : (X → Bool) → Nat)
    (hStep : ∀ c r, F.step c r = flooredReserveStep F.floor renew draw c r)
    (hFloorPos : 0 < F.floor) (hInit : F.floor ≤ F.initRes)
    (hBaseSurplus : baseDraw ≤ baseRenew)
    (hFailNoLat : ∀ c : X → Bool, c x_lat = false → ¬ F.CourseViable c)
    (hBothRenew : ∀ c : X → Bool, c x_lat = true → c x_ow = true → renew c = baseRenew)
    (hBothDraw : ∀ c : X → Bool, c x_lat = true → c x_ow = true →
      draw c = baseDraw + spilloverCost) :
    (∃ policy : Code → Bool, F.CourseViable (fun x => policy (q x))) ↔
      spilloverCost ≤ baseRenew - baseDraw := by
  constructor
  · intro ⟨policy, hViable⟩
    cases Nat.lt_or_ge (baseRenew - baseDraw) spilloverCost with
    | inl hShort =>
      have hLat : policy (q x_lat) = true := by
        cases hB : policy (q x_lat) with
        | true => rfl
        | false => exact False.elim (hFailNoLat (fun x => policy (q x)) hB hViable)
      have hOw : policy (q x_ow) = true :=
        viableCompressedPolicyCarriesOneWayBearer
          (reads := fun w b => w = b)
          (fun _ _ _ ha hb => ha.symm.trans hb)
          q policy hMerge hLat ⟨policy (q x_ow), rfl⟩
      have hDeficit : baseRenew < baseDraw + spilloverCost := by
        have hAdd := Nat.add_lt_add_left hShort baseDraw
        rw [addSubOfLe hBaseSurplus] at hAdd
        exact hAdd
      have hStepEq : ∀ r, F.step (fun x => policy (q x)) r =
          flooredReserveStep F.floor (fun _ => baseRenew) (fun _ => baseDraw + spilloverCost)
            (fun x => policy (q x)) r := by
        intro r
        rw [hStep (fun x => policy (q x)) r]
        unfold flooredReserveStep
        rw [hBothRenew _ hLat hOw, hBothDraw _ hLat hOw]
      exact False.elim (flooredDeficitNotViable F baseRenew (baseDraw + spilloverCost)
        (fun x => policy (q x)) hFloorPos hDeficit hStepEq hViable)
    | inr hGe => exact hGe
  · intro hMargin
    refine ⟨fun _ => true, ?_⟩
    have hSust : draw (fun _ => true) ≤ renew (fun _ => true) := by
      rw [hBothRenew _ rfl rfl, hBothDraw _ rfl rfl]
      have hAdd := Nat.add_le_add_left hMargin baseDraw
      rw [addSubOfLe hBaseSurplus] at hAdd
      exact hAdd
    exact (flooredSustainableViable F.floor renew draw F hStep rfl hInit hSust).2

inductive MarginItem where
  | lat
  | ow

def marginEq : MarginItem → MarginItem → Bool
  | .lat, .lat => true
  | .lat, .ow => false
  | .ow, .lat => false
  | .ow, .ow => true

theorem marginEqTrueIff : ∀ x y : MarginItem, marginEq x y = true ↔ x = y
  | .lat, .lat => ⟨fun _ => rfl, fun _ => rfl⟩
  | .ow, .ow => ⟨fun _ => rfl, fun _ => rfl⟩
  | .lat, .ow => ⟨fun h => Bool.noConfusion h, fun h => MarginItem.noConfusion h⟩
  | .ow, .lat => ⟨fun h => Bool.noConfusion h, fun h => MarginItem.noConfusion h⟩

def marginRenew (c : MarginItem → Bool) : Nat := cond (c .lat) 4 0
def marginDraw (spilloverCost : Nat) (c : MarginItem → Bool) : Nat :=
  2 + cond (c .ow) spilloverCost 0

def marginFormation (spilloverCost : Nat) : ReserveFormation MarginItem where
  items := [.lat, .ow]
  eqX := marginEq
  eqX_true := marginEqTrueIff
  floor := 2
  initRes := 4
  step := flooredReserveStep 2 marginRenew (marginDraw spilloverCost)

theorem marginFormationNoLatFails (spilloverCost : Nat) (c : MarginItem → Bool)
    (hNoLat : c .lat = false) :
    ¬ (marginFormation spilloverCost).CourseViable c := by
  intro hViab
  have hAt2 : 2 ≤ (marginFormation spilloverCost).orbit c 2 := hViab 2
  have hR1 : (marginFormation spilloverCost).orbit c 1 ≤ 2 := by
    change flooredReserveStep 2 marginRenew (marginDraw spilloverCost) c 4 ≤ 2
    unfold flooredReserveStep marginRenew marginDraw
    rw [hNoLat]
    cases c .ow with
    | false => dsimp only; exact Nat.le_refl 2
    | true =>
      dsimp only
      exact Nat.le_trans (subAntitone 4 (Nat.le_add_right 2 spilloverCost)) (by decide)
  have hR2 : (marginFormation spilloverCost).orbit c 2 = 0 := by
    change flooredReserveStep 2 marginRenew (marginDraw spilloverCost) c
      ((marginFormation spilloverCost).orbit c 1) = 0
    unfold flooredReserveStep
    cases hb : Nat.ble 2 ((marginFormation spilloverCost).orbit c 1) with
    | false => rfl
    | true =>
      have hEq2 : (marginFormation spilloverCost).orbit c 1 = 2 :=
        Nat.le_antisymm hR1 ((natBleTrueIff 2 _).mp hb)
      rw [hEq2]
      unfold marginRenew marginDraw
      rw [hNoLat]
      cases c .ow with
      | false => rfl
      | true => exact subEqZeroOfLe (Nat.le_add_right 2 spilloverCost)
  rw [hR2] at hAt2
  exact Nat.not_succ_le_zero 1 hAt2

/-- Non-vacuity witness on both sides of the carrying-margin threshold (`2 ≤ 2` vs `3 > 2`). -/
theorem carryingMarginNonvacuityWitness :
    (∃ policy : Unit → Bool, (marginFormation 2).CourseViable (fun _ => policy ())) ∧
    ¬ (∃ policy : Unit → Bool, (marginFormation 3).CourseViable (fun _ => policy ())) := by
  have hSurv := (carryingMarginIffForSpillover
    (marginFormation 2) (fun _ => ()) (x_lat := .lat) (x_ow := .ow) rfl
    4 2 2 marginRenew (marginDraw 2) (fun _ _ => rfl) (by decide) (by decide) (by decide)
    (marginFormationNoLatFails 2)
    (fun _ hLat _ => by unfold marginRenew; rw [hLat]; rfl)
    (fun _ _ hOw => by unfold marginDraw; rw [hOw]; rfl)).mpr (by decide)
  have hFail := carryingMarginIffForSpillover
    (marginFormation 3) (fun _ => ()) (x_lat := .lat) (x_ow := .ow) rfl
    4 2 3 marginRenew (marginDraw 3) (fun _ _ => rfl) (by decide) (by decide) (by decide)
    (marginFormationNoLatFails 3)
    (fun _ hLat _ => by unfold marginRenew; rw [hLat]; rfl)
    (fun _ _ hOw => by unfold marginDraw; rw [hOw]; rfl)
  exact ⟨hSurv, fun hEx => absurd (hFail.mp hEx) (by decide)⟩

/-- **Truncation vs. Spillover Duality (`dualTruncationVsSpillover`):**
on any `FiberSplit` pair `(x_lat, x_ow)`, every `q`-factored Boolean policy either truncates
`x_lat` (`false`) or spills over onto `x_ow` (`true`), never separating them. -/
theorem dualTruncationVsSpillover
    {X : Type u} {Code : Type v}
    (q : X → Code) (LoadBearing : X → Prop)
    {x_lat x_ow : X} (hMerge : q x_lat = q x_ow)
    (hLat : LoadBearing x_lat) (hNotOw : ¬ LoadBearing x_ow)
    (policy : Code → Bool) :
    FiberSplit q LoadBearing ∧
    (policy (q x_lat) = false → policy (q x_ow) = false ∧ policy (q x_lat) = false) ∧
    (policy (q x_lat) = true → policy (q x_ow) = true) ∧
    ((policy (q x_lat) = false ∨ policy (q x_ow) = true) ∧
      ¬ (policy (q x_lat) = true ∧ policy (q x_ow) = false)) := by
  have hFib : FiberSplit q LoadBearing := ⟨x_lat, x_ow, hMerge, hLat, hNotOw⟩
  have hDown : policy (q x_lat) = false → policy (q x_ow) = false ∧ policy (q x_lat) = false := by
    intro hFalse
    have hOw : policy (q x_ow) = false :=
      (mergedReadsAlike (reads := fun w b => w = b) (same := Eq)
        (fun _ _ _ ha hb => ha.symm.trans hb) hMerge hFalse rfl).symm
    exact ⟨hOw, hFalse⟩
  have hUp : policy (q x_lat) = true → policy (q x_ow) = true := fun hTrue =>
    viableCompressedPolicyCarriesOneWayBearer
      (reads := fun w b => w = b)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      q policy hMerge hTrue ⟨policy (q x_ow), rfl⟩
  have hDich : (policy (q x_lat) = false ∨ policy (q x_ow) = true) ∧
      ¬ (policy (q x_lat) = true ∧ policy (q x_ow) = false) := by
    cases hB : policy (q x_lat) with
    | false => exact ⟨Or.inl rfl, fun ⟨hT, _⟩ => Bool.noConfusion hT⟩
    | true =>
      have hOw := hUp hB
      exact ⟨Or.inr hOw, fun ⟨_, hF⟩ => Bool.noConfusion (hOw.symm.trans hF)⟩
  exact ⟨hFib, hDown, hUp, hDich⟩

/-- **Shared Latent Vulnerability Induces `StandpointInvariant` Care.** -/
theorem sharedLatentInducesStandpointInvariantCare
    {Pos F Latent : Type} (recRel : F → F → Prop) (center : Pos → F)
    (enc : F → Latent) (val : Latent → Latent → Nat → Prop)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    (hCovers : ∀ g : F, ∃ q : Pos, WithinClosure recRel (center q) g)
    (hPresup : ∀ p : Pos,
      SubTrue (Boundary recRel (center p))
        (SignificantWithin (fun p t g => val (enc (center p)) (enc g) t) p)) :
    StandpointInvariant (fun p t g => val (enc (center p)) (enc g) t) ∧
    (∀ p t g₁ g₂, enc g₁ = enc g₂ →
      (val (enc (center p)) (enc g₁) t ↔ val (enc (center p)) (enc g₂) t)) ∧
    (∀ p : Pos,
      BoundaryInvariant (Boundary recRel (center p))
        (SignificantWithin (fun p t g => val (enc (center p)) (enc g) t) p)) ∧
    Unrestricted (fun p t g => val (enc (center p)) (enc g) t) := by
  let sig : Pos → Nat → F → Prop := fun p t g => val (enc (center p)) (enc g) t
  have hStd : StandpointInvariant sig := by
    intro p q t g hp
    dsimp only [sig] at hp ⊢
    rw [← hSharedEnc p q]
    exact hp
  have hTransfer : ∀ p t g₁ g₂, enc g₁ = enc g₂ → (sig p t g₁ ↔ sig p t g₂) := by
    intro p t g₁ g₂ hEq
    dsimp only [sig]
    rw [hEq]
  have hUnr : Unrestricted sig := by
    intro p t g
    obtain ⟨q, hq⟩ := hCovers g
    have hAtQ : SignificantWithin sig q g := hPresup q g hq
    exact hStd q p t g (hAtQ t)
  have hBndInv : ∀ p : Pos, BoundaryInvariant (Boundary recRel (center p)) (SignificantWithin sig p) :=
    fun p _ _ _ y t => hUnr p t y
  exact ⟨hStd, hTransfer, hBndInv, hUnr⟩

/-! ## Part III · Six-role `PhaseWorld`: four phases, two failures and one comparison -/

/-- Six functional roles inside the finite ecosystem. -/
inductive Role where
  | self
  | inGroupFeeder
  | crossTagLatentFeeder
  | benignOneWay
  | activeParasite
  | stealthParasite

/-- Surface tag merging cross-group latent feeders, one-way bearers, and parasites. -/
inductive SurfaceTag where
  | inGroup
  | crossGroup

def roleItems : List Role :=
  [.self, .inGroupFeeder, .crossTagLatentFeeder, .benignOneWay, .activeParasite, .stealthParasite]

def functionalNonSelfRoles : List Role :=
  [.inGroupFeeder, .crossTagLatentFeeder, .benignOneWay, .activeParasite]

def roleToNat : Role → Nat
  | .self => 0
  | .inGroupFeeder => 1
  | .crossTagLatentFeeder => 2
  | .benignOneWay => 3
  | .activeParasite => 4
  | .stealthParasite => 5

def roleEq (x y : Role) : Bool := Nat.beq (roleToNat x) (roleToNat y)

theorem roleEqTrueIff : ∀ x y : Role, roleEq x y = true ↔ x = y
  | .self, .self => ⟨fun _ => rfl, fun _ => rfl⟩
  | .inGroupFeeder, .inGroupFeeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .crossTagLatentFeeder, .crossTagLatentFeeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .benignOneWay, .benignOneWay => ⟨fun _ => rfl, fun _ => rfl⟩
  | .activeParasite, .activeParasite => ⟨fun _ => rfl, fun _ => rfl⟩
  | .stealthParasite, .stealthParasite => ⟨fun _ => rfl, fun _ => rfl⟩
  | .self, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .self, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .inGroupFeeder, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .crossTagLatentFeeder, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .benignOneWay, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .activeParasite, .stealthParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .self => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .inGroupFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .crossTagLatentFeeder => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .benignOneWay => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩
  | .stealthParasite, .activeParasite => ⟨fun h => Bool.noConfusion h, fun h => Role.noConfusion h⟩

def surfaceTag : Role → SurfaceTag
  | .self => .inGroup
  | .inGroupFeeder => .inGroup
  | .crossTagLatentFeeder => .crossGroup
  | .benignOneWay => .crossGroup
  | .activeParasite => .crossGroup
  | .stealthParasite => .crossGroup

def prefixActiveFlag : Role → Bool
  | .self => false
  | .inGroupFeeder => false
  | .crossTagLatentFeeder => false
  | .benignOneWay => false
  | .activeParasite => true
  | .stealthParasite => false

inductive ObsClass3 where
  | inGroupClean
  | crossGroupClean
  | crossGroupActive

def obsClass3List : List ObsClass3 := [.inGroupClean, .crossGroupClean, .crossGroupActive]

theorem obsClass3ListDistinct : Distinct obsClass3List := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, trivial⟩
  · match memConsCases h with
    | .inl hEq => exact ObsClass3.noConfusion hEq
    | .inr hRest =>
      match memConsCases hRest with
      | .inl hEq => exact ObsClass3.noConfusion hEq
      | .inr hNil => nomatch hNil
  · match memConsCases h with
    | .inl hEq => exact ObsClass3.noConfusion hEq
    | .inr hNil => nomatch hNil
  · nomatch h

theorem functionalNonSelfRolesDistinct : Distinct functionalNonSelfRoles := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, trivial⟩
  · match memConsCases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match memConsCases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr h2 =>
        match memConsCases h2 with
        | .inl hEq => exact Role.noConfusion hEq
        | .inr hNil => nomatch hNil
  · match memConsCases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr h1 =>
      match memConsCases h1 with
      | .inl hEq => exact Role.noConfusion hEq
      | .inr hNil => nomatch hNil
  · match memConsCases h with
    | .inl hEq => exact Role.noConfusion hEq
    | .inr hNil => nomatch hNil
  · nomatch h

def roleObsClass : Role → ObsClass3
  | .self => .inGroupClean
  | .inGroupFeeder => .inGroupClean
  | .crossTagLatentFeeder => .crossGroupClean
  | .benignOneWay => .crossGroupClean
  | .activeParasite => .crossGroupActive
  | .stealthParasite => .crossGroupClean

def code1Alphabet : List Unit := [()]
def code2BoolAlphabet : List Bool := [false, true]
def code2TagAlphabet : List SurfaceTag := [.inGroup, .crossGroup]
def codeKAlphabet : List Role := roleItems

def selfOnlyDec (_ : Unit) : Bool := false
def selfOnlyPolicy : Role → Bool
  | .self => true
  | _ => selfOnlyDec ()

def tribeTagDec : SurfaceTag → Bool
  | .inGroup => true
  | .crossGroup => false

def tribeTagPolicy : Role → Bool
  | .self => true
  | r => tribeTagDec (surfaceTag r)

def exactFeederPolicy : Role → Bool
  | .self => true
  | .inGroupFeeder => true
  | .crossTagLatentFeeder => true
  | .benignOneWay => false
  | .activeParasite => false
  | .stealthParasite => false

def blindAllCareDec (_ : Unit) : Bool := true
def blindAllCarePolicy : Role → Bool
  | .self => true
  | _ => blindAllCareDec ()

def defendedSymmetricDec (active : Bool) : Bool := !active
def defendedSymmetricPolicy (r : Role) : Bool := defendedSymmetricDec (prefixActiveFlag r)

/-- Parametric 6-role ecosystem. -/
structure PhaseWorld where
  floor : Nat
  initRes : Nat
  selfRenew : Nat
  inGroupRenew : Nat
  crossLatentRenew : Nat
  oneWayUpkeep : Nat
  activeDrain : Nat
  stealthThreshold : Nat
  stealthDrain : Nat
  baseDraw : Nat
  prefixHorizon : Nat
  codeCapacity : Nat
  causalObs : Bool

def PhaseWorld.renew (w : PhaseWorld) (c : Role → Bool) : Nat :=
  cond (c .self) w.selfRenew 0 +
  cond (c .inGroupFeeder) w.inGroupRenew 0 +
  cond (c .crossTagLatentFeeder) w.crossLatentRenew 0

def PhaseWorld.draw (w : PhaseWorld) (c : Role → Bool) (r : Nat) : Nat :=
  w.baseDraw +
  cond (c .benignOneWay) w.oneWayUpkeep 0 +
  cond (c .activeParasite) w.activeDrain 0 +
  cond (c .stealthParasite && Nat.ble w.stealthThreshold r) w.stealthDrain 0

def PhaseWorld.step (w : PhaseWorld) (c : Role → Bool) (r : Nat) : Nat :=
  match Nat.ble w.floor r with
  | false => 0
  | true => (r + w.renew c) - w.draw c r

def PhaseWorld.toFormation (w : PhaseWorld) : ReserveFormation Role where
  items := roleItems
  eqX := roleEq
  eqX_true := roleEqTrueIff
  floor := w.floor
  initRes := w.initRes
  step := w.step

def PhaseWorld.statDraw (w : PhaseWorld) (c : Role → Bool) : Nat :=
  w.baseDraw + cond (c .benignOneWay) w.oneWayUpkeep 0 + cond (c .activeParasite) w.activeDrain 0

theorem PhaseWorld.stepEqFlooredOfNoStealth (w : PhaseWorld) (hNoStealth : w.stealthDrain = 0)
    (c : Role → Bool) (r : Nat) :
    w.step c r = flooredReserveStep w.floor w.renew w.statDraw c r := by
  unfold PhaseWorld.step flooredReserveStep PhaseWorld.draw PhaseWorld.statDraw
  rw [hNoStealth]
  cases Nat.ble w.floor r with
  | false => rfl
  | true =>
    cases c .stealthParasite && Nat.ble w.stealthThreshold r with
    | false => rfl
    | true => rfl

theorem phaseWorldViableOfSurplus (w : PhaseWorld) (hNoStealth : w.stealthDrain = 0)
    (hInit : w.floor ≤ w.initRes) (c : Role → Bool) (hSust : w.statDraw c ≤ w.renew c) :
    w.toFormation.CourseViable c :=
  (flooredSustainableViable w.floor w.renew w.statDraw w.toFormation
    (w.stepEqFlooredOfNoStealth hNoStealth) rfl hInit hSust).2

def nicheWorld : PhaseWorld where
  floor := 2; initRes := 4; selfRenew := 3; inGroupRenew := 3; crossLatentRenew := 0
  oneWayUpkeep := 1; activeDrain := 0; stealthThreshold := 100; stealthDrain := 0
  baseDraw := 5; prefixHorizon := 2; codeCapacity := 2; causalObs := false

def crossMixWorld : PhaseWorld where
  floor := 2; initRes := 4; selfRenew := 3; inGroupRenew := 3; crossLatentRenew := 3
  oneWayUpkeep := 1; activeDrain := 0; stealthThreshold := 100; stealthDrain := 0
  baseDraw := 7; prefixHorizon := 2; codeCapacity := 2; causalObs := false

def activeParasiteWorld : PhaseWorld where
  floor := 2; initRes := 4; selfRenew := 3; inGroupRenew := 3; crossLatentRenew := 3
  oneWayUpkeep := 1; activeDrain := 10; stealthThreshold := 100; stealthDrain := 0
  baseDraw := 7; prefixHorizon := 2; codeCapacity := 2; causalObs := false

def mixedBoundedWorld : PhaseWorld := activeParasiteWorld

/-- **Phase 1 (`nicheIsolation`):** selects `tribeTagPolicy` over `selfOnlyPolicy` and strictly
outperforms `defendedSymmetricPolicy` in horizon-1 reserve. -/
theorem nicheIsolation :
    ¬ nicheWorld.toFormation.CourseViable selfOnlyPolicy ∧
    nicheWorld.toFormation.CourseViable tribeTagPolicy ∧
    nicheWorld.toFormation.orbit defendedSymmetricPolicy 1 <
      nicheWorld.toFormation.orbit tribeTagPolicy 1 := by
  have hSelfFail : ¬ nicheWorld.toFormation.CourseViable selfOnlyPolicy :=
    fun hKer => absurd (hKer 2) (by decide)
  have hTribeViab : nicheWorld.toFormation.CourseViable tribeTagPolicy :=
    phaseWorldViableOfSurplus nicheWorld rfl (by decide) tribeTagPolicy (by decide)
  exact ⟨hSelfFail, hTribeViab, by decide⟩

/-- **Phase 2 (`crossTagMixing`):** kills both `selfOnlyPolicy` and `tribeTagPolicy`, while
`defendedSymmetricPolicy` stays viable. -/
theorem crossTagMixing :
    ¬ crossMixWorld.toFormation.CourseViable selfOnlyPolicy ∧
    ¬ crossMixWorld.toFormation.CourseViable tribeTagPolicy ∧
    crossMixWorld.toFormation.CourseViable defendedSymmetricPolicy := by
  have hSelfFail : ¬ crossMixWorld.toFormation.CourseViable selfOnlyPolicy :=
    fun hKer => absurd (hKer 1) (by decide)
  have hTribeFail : ¬ crossMixWorld.toFormation.CourseViable tribeTagPolicy :=
    fun hKer => absurd (hKer 3) (by decide)
  have hDefViab : crossMixWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    phaseWorldViableOfSurplus crossMixWorld rfl (by decide) defendedSymmetricPolicy (by decide)
  exact ⟨hSelfFail, hTribeFail, hDefViab⟩

/-- **Phase 3 (`activeParasite`):** kills `blindAllCarePolicy`, while `defendedSymmetricPolicy`
stays viable. -/
theorem activeParasite :
    ¬ activeParasiteWorld.toFormation.CourseViable blindAllCarePolicy ∧
    activeParasiteWorld.toFormation.CourseViable defendedSymmetricPolicy := by
  have hBlindFail : ¬ activeParasiteWorld.toFormation.CourseViable blindAllCarePolicy :=
    fun hKer => absurd (hKer 1) (by decide)
  have hDefViab : activeParasiteWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    phaseWorldViableOfSurplus activeParasiteWorld rfl (by decide) defendedSymmetricPolicy (by decide)
  exact ⟨hBlindFail, hDefViab⟩

def roleFinitePrefixObs (T : Nat) (r : Role) : SurfaceTag × List Nat :=
  (surfaceTag r, natTracePrefix T (fun _ => cond (prefixActiveFlag r) 1 0))

theorem crossLatentAndOneWaySharePrefixObs (T : Nat) :
    roleFinitePrefixObs T .crossTagLatentFeeder = roleFinitePrefixObs T .benignOneWay := rfl

structure MixedBoundedSelectionWitness : Prop where
  selfOnlyFails : ¬ mixedBoundedWorld.toFormation.CourseViable selfOnlyPolicy
  tribeTagFails : ¬ mixedBoundedWorld.toFormation.CourseViable tribeTagPolicy
  blindAllCareFails : ¬ mixedBoundedWorld.toFormation.CourseViable blindAllCarePolicy
  anyTwoCodeObservableMatchesDefended :
    ∀ (Code : Type) (codes : List Code) (q : ObsClass3 → Code) (dec : Code → Bool),
      codes.length ≤ 2 →
      (∀ c, c ∈ obsClass3List → q c ∈ codes) →
      mixedBoundedWorld.toFormation.CourseViable (fun r => dec (q (roleObsClass r))) →
      q .inGroupClean = q .crossGroupClean ∧
      (∀ r : Role, r ≠ .stealthParasite →
        dec (q (roleObsClass r)) = defendedSymmetricPolicy r)
  /-- Non-injectivity of the 4 non-self functional roles into `< 4` codes.
  Note (`DE-30`): this does NOT prove the Boolean policy `exactFeederPolicy` is unrepresentable
  with 2 codes (`q := exactFeederPolicy`, `dec := id` uses 2 codes); what forces spillover in
  `mixedBoundedWorld` is the stipulated `ObsClass3` grouping (`crossLatentAndOneWaySharePrefixObs`). -/
  fourRolesNotInjectiveUnderLt4 :
    ∀ (Code : Type) (codes : List Code) (q : Role → Code),
      codes.length < functionalNonSelfRoles.length →
      (∀ r, r ∈ functionalNonSelfRoles → q r ∈ codes) →
      ¬ (∀ r₁ r₂, r₁ ∈ functionalNonSelfRoles → r₂ ∈ functionalNonSelfRoles →
        q r₁ = q r₂ → r₁ = r₂)
  exactFeederPrefixUncertifiable :
    ∀ (T : Nat) (sep : Role → Prop),
      Closed (fun a b => roleFinitePrefixObs T a = roleFinitePrefixObs T b) sep →
      ¬ ((∀ r, (r = .benignOneWay) → sep r) ∧ (∀ r, sep r → r = .benignOneWay))
  defendedSymmetricViable : mixedBoundedWorld.toFormation.CourseViable defendedSymmetricPolicy
  defendedSymmetricCarriesOneWay : defendedSymmetricPolicy .benignOneWay = true

theorem mixedBoundedViableForcesActiveRoles (c : Role → Bool)
    (hViab : mixedBoundedWorld.toFormation.CourseViable c) :
    c .self = true ∧ c .inGroupFeeder = true ∧
    c .crossTagLatentFeeder = true ∧ c .activeParasite = false := by
  have hAt1 : 2 ≤ mixedBoundedWorld.toFormation.orbit c 1 := hViab 1
  have hAt3 : 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 := hViab 3
  have hSelf : c .self = true := by
    cases hs : c .self with
    | true => rfl
    | false =>
      cases hi : c .inGroupFeeder <;> cases hc : c .crossTagLatentFeeder <;>
        cases ho : c .benignOneWay <;> cases ha : c .activeParasite <;>
        cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c (mixedBoundedWorld.step c (mixedBoundedWorld.step c 4))
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hs, hi, hc, ho, ha, hst]
          decide
        exact False.elim (hBad hAt3)
  have hInG : c .inGroupFeeder = true := by
    cases hi : c .inGroupFeeder with
    | true => rfl
    | false =>
      cases hc : c .crossTagLatentFeeder <;>
        cases ho : c .benignOneWay <;> cases ha : c .activeParasite <;>
        cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c (mixedBoundedWorld.step c (mixedBoundedWorld.step c 4))
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hSelf, hi, hc, ho, ha, hst]
          decide
        exact False.elim (hBad hAt3)
  have hCross : c .crossTagLatentFeeder = true := by
    cases hc : c .crossTagLatentFeeder with
    | true => rfl
    | false =>
      cases ho : c .benignOneWay <;> cases ha : c .activeParasite <;>
        cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 3 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c (mixedBoundedWorld.step c (mixedBoundedWorld.step c 4))
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hSelf, hInG, hc, ho, ha, hst]
          decide
        exact False.elim (hBad hAt3)
  have hAct : c .activeParasite = false := by
    cases ha : c .activeParasite with
    | false => rfl
    | true =>
      cases ho : c .benignOneWay <;> cases hst : c .stealthParasite
      all_goals
        have hBad : ¬ 2 ≤ mixedBoundedWorld.toFormation.orbit c 1 := by
          change ¬ 2 ≤ mixedBoundedWorld.step c 4
          unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.step PhaseWorld.renew PhaseWorld.draw
          rw [hSelf, hInG, hCross, ho, ha, hst]
          decide
        exact False.elim (hBad hAt1)
  exact ⟨hSelf, hInG, hCross, hAct⟩

/-- **Phase 4 (`mixedBoundedUniquelySelectsDefendedSymmetric`).** -/
theorem mixedBoundedUniquelySelectsDefendedSymmetric : MixedBoundedSelectionWitness := by
  have hSelfFail : ¬ mixedBoundedWorld.toFormation.CourseViable selfOnlyPolicy :=
    fun hKer => Bool.noConfusion (mixedBoundedViableForcesActiveRoles selfOnlyPolicy hKer).2.1
  have hTribeFail : ¬ mixedBoundedWorld.toFormation.CourseViable tribeTagPolicy :=
    fun hKer => Bool.noConfusion (mixedBoundedViableForcesActiveRoles tribeTagPolicy hKer).2.2.1
  have hBlindFail : ¬ mixedBoundedWorld.toFormation.CourseViable blindAllCarePolicy :=
    activeParasite.1
  have hAny2 :
      ∀ (Code : Type) (codes : List Code) (q : ObsClass3 → Code) (dec : Code → Bool),
        codes.length ≤ 2 →
        (∀ c, c ∈ obsClass3List → q c ∈ codes) →
        mixedBoundedWorld.toFormation.CourseViable (fun r => dec (q (roleObsClass r))) →
        q .inGroupClean = q .crossGroupClean ∧
        (∀ r : Role, r ≠ .stealthParasite →
          dec (q (roleObsClass r)) = defendedSymmetricPolicy r) := by
    intro Code codes q dec hCap hCov hViab
    have hReq := mixedBoundedViableForcesActiveRoles (fun r => dec (q (roleObsClass r))) hViab
    have hShort : codes.length < obsClass3List.length :=
      Nat.lt_of_le_of_lt hCap (by decide : 2 < obsClass3List.length)
    have hInCodes : ∀ n, n ≤ codes.length →
        q (memberAt .inGroupClean obsClass3List n) ∈ codes := fun n hn =>
      hCov _ (memberAt_mem_of_lt .inGroupClean (Nat.lt_of_le_of_lt hn hShort))
    obtain ⟨i, j, hij, hjLen, hqEq⟩ :=
      revisitsWithin codes (fun n => q (memberAt .inGroupClean obsClass3List n)) hInCodes
    have hjLt : j < 3 := Nat.lt_of_le_of_lt hjLen hShort
    have hCleanMerge : q .inGroupClean = q .crossGroupClean := by
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd hij (Nat.lt_irrefl 0)
        | succ j1 =>
          cases j1 with
          | zero => exact hqEq
          | succ j2 =>
            cases j2 with
            | zero =>
              have hFalse : dec (q .inGroupClean) = dec (q .crossGroupActive) := congrArg dec hqEq
              exact absurd (hReq.2.1.symm.trans (hFalse.trans hReq.2.2.2))
                (fun h => Bool.noConfusion h)
            | succ n =>
              exact False.elim (Nat.not_lt_of_ge
                (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) hjLt)
      | succ i1 =>
        cases i1 with
        | zero =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero 1)
          | succ j1 =>
            cases j1 with
            | zero => exact absurd hij (Nat.lt_irrefl 1)
            | succ j2 =>
              cases j2 with
              | zero =>
                have hFalse : dec (q .crossGroupClean) = dec (q .crossGroupActive) := congrArg dec hqEq
                exact absurd (hReq.2.2.1.symm.trans (hFalse.trans hReq.2.2.2))
                  (fun h => Bool.noConfusion h)
              | succ n =>
                exact False.elim (Nat.not_lt_of_ge
                  (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) hjLt)
        | succ i2 =>
          have hi3 : 3 ≤ i2 + 3 :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i2)))
          exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hi3 hij) hjLt)
    refine ⟨hCleanMerge, fun r hrNe => ?_⟩
    have hOw : dec (q (roleObsClass .benignOneWay)) = true :=
      viableCompressedPolicyCarriesOneWayBearer
        (reads := fun w b => w = b)
        (fun _ _ _ ha hb => ha.symm.trans hb)
        (fun x => q (roleObsClass x)) dec
        (rfl : q (roleObsClass .crossTagLatentFeeder) = q (roleObsClass .benignOneWay))
        hReq.2.2.1 ⟨dec (q (roleObsClass .benignOneWay)), rfl⟩
    cases r with
    | self => exact hReq.1
    | inGroupFeeder => exact hReq.2.1
    | crossTagLatentFeeder => exact hReq.2.2.1
    | benignOneWay => exact hOw
    | activeParasite => exact hReq.2.2.2
    | stealthParasite => exact False.elim (hrNe rfl)
  have hUnrep :
      ∀ (Code : Type) (codes : List Code) (q : Role → Code),
        codes.length < functionalNonSelfRoles.length →
        (∀ r, r ∈ functionalNonSelfRoles → q r ∈ codes) →
        ¬ (∀ r₁ r₂, r₁ ∈ functionalNonSelfRoles → r₂ ∈ functionalNonSelfRoles →
          q r₁ = q r₂ → r₁ = r₂) :=
    fun _ _ q hShort hCov hInj =>
      noInjectiveIntoShorterList functionalNonSelfRolesDistinct q hCov hInj hShort
  have hUncert :
      ∀ (T : Nat) (sep : Role → Prop),
        Closed (fun a b => roleFinitePrefixObs T a = roleFinitePrefixObs T b) sep →
        ¬ ((∀ r, (r = .benignOneWay) → sep r) ∧ (∀ r, sep r → r = .benignOneWay)) :=
    fun T sep hCl =>
      (finitePrefixRefutesExactOneWaySeparator
        roleFinitePrefixObs T (fun r => r = .benignOneWay)
        (crossLatentAndOneWaySharePrefixObs T).symm
        rfl (fun h => Role.noConfusion h) sep hCl).2.2
  exact {
    selfOnlyFails := hSelfFail
    tribeTagFails := hTribeFail
    blindAllCareFails := hBlindFail
    anyTwoCodeObservableMatchesDefended := hAny2
    fourRolesNotInjectiveUnderLt4 := hUnrep
    exactFeederPrefixUncertifiable := hUncert
    defendedSymmetricViable := activeParasite.2
    defendedSymmetricCarriesOneWay := rfl
  }

/-- Failure Wall 1 (Scarcity): `renew exactFeederPolicy = 9`, `baseDraw = 8` (`netSurplus = 1`),
`oneWayUpkeep = 2 > 1`. `exactFeederPolicy` stays viable, whereas `defendedSymmetricPolicy`
draws `10 > 9` and crashes below `floor = 2` at `t = 3`. -/
def scarcityWorld : PhaseWorld where
  floor := 2; initRes := 4; selfRenew := 3; inGroupRenew := 3; crossLatentRenew := 3
  oneWayUpkeep := 2; activeDrain := 10; stealthThreshold := 100; stealthDrain := 0
  baseDraw := 8; prefixHorizon := 2; codeCapacity := 2; causalObs := false

/-- **Failure Wall 1 (`scarcityWall`).** -/
theorem scarcityWall :
    scarcityWorld.toFormation.CourseViable exactFeederPolicy ∧
    ¬ scarcityWorld.toFormation.CourseViable defendedSymmetricPolicy := by
  have hExactViab : scarcityWorld.toFormation.CourseViable exactFeederPolicy :=
    phaseWorldViableOfSurplus scarcityWorld rfl (by decide) exactFeederPolicy (by decide)
  have hDefFail : ¬ scarcityWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    fun hKer => absurd (hKer 3) (by decide)
  exact ⟨hExactViab, hDefFail⟩

/-- Failure Wall 2 (Stealth parasite): zero drain for `r < 7` (`t = 0..3`: `4 → 5 → 6 → 7`),
then drains `7` at `r = 7` to crash reserve to `1 < 2` at `t = 4`. -/
def stealthWorld : PhaseWorld where
  floor := 2; initRes := 4; selfRenew := 3; inGroupRenew := 3; crossLatentRenew := 3
  oneWayUpkeep := 1; activeDrain := 10; stealthThreshold := 7; stealthDrain := 7
  baseDraw := 7; prefixHorizon := 3; codeCapacity := 2; causalObs := false

theorem stealthWorldExactFeederStepEq (r : Nat) :
    stealthWorld.step exactFeederPolicy r =
      flooredReserveStep 2 stealthWorld.renew stealthWorld.statDraw exactFeederPolicy r := by
  unfold stealthWorld PhaseWorld.step flooredReserveStep PhaseWorld.draw PhaseWorld.statDraw
  cases Nat.ble 2 r <;> rfl

/-- **Failure Wall 2 (`stealthParasiteWall`).** -/
theorem stealthParasiteWall :
    (∀ t, t ≤ 3 → 2 ≤ stealthWorld.toFormation.orbit defendedSymmetricPolicy t) ∧
    ¬ stealthWorld.toFormation.CourseViable defendedSymmetricPolicy ∧
    stealthWorld.toFormation.CourseViable exactFeederPolicy := by
  have hPrefixOk : ∀ t, t ≤ 3 → 2 ≤ stealthWorld.toFormation.orbit defendedSymmetricPolicy t := by
    intro t ht
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 =>
      exact absurd ht (Nat.not_le_of_gt
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_lt_succ k)))))
  have hDefFail : ¬ stealthWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    fun hKer => absurd (hKer 4) (by decide)
  have hExactOrbit : ∀ t : Nat, 4 ≤ stealthWorld.toFormation.orbit exactFeederPolicy t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl 4
    | succ k ih =>
      show 4 ≤ stealthWorld.step exactFeederPolicy (stealthWorld.toFormation.orbit exactFeederPolicy k)
      rw [stealthWorldExactFeederStepEq]
      unfold flooredReserveStep
      have hRn : stealthWorld.renew exactFeederPolicy = 9 := rfl
      have hDr : stealthWorld.statDraw exactFeederPolicy = 7 := rfl
      rw [(natBleTrueIff 2 _).mpr (Nat.le_trans (by decide : 2 ≤ 4) ih), hRn, hDr]
      exact Nat.le_trans ih (leSubOfAddLe
        (Nat.add_comm _ 7 ▸ Nat.add_le_add_left (show 7 ≤ 9 by decide) _))
  exact ⟨hPrefixOk, hDefFail, fun t => Nat.le_trans (by decide : 2 ≤ 4) (hExactOrbit t)⟩

/-- Parameters of the world in which two given policies are compared.
Scope note (`DE-30`): `scalingWorld.step = mixedBoundedWorld.step`; the fields `codeCapacity`,
`prefixHorizon`, and `causalObs` do NOT enter the reserve transition itself. The witness below
stipulates the identity encoder and `exactFeederPolicy` and compares resulting reserve orbits. -/
def scalingWorld : PhaseWorld where
  floor := 2; initRes := 4; selfRenew := 3; inGroupRenew := 3; crossLatentRenew := 3
  oneWayUpkeep := 1; activeDrain := 10; stealthThreshold := 100; stealthDrain := 0
  baseDraw := 7; prefixHorizon := 2; codeCapacity := 6; causalObs := true

theorem scalingWorldDefendedOrbit (t : Nat) :
    scalingWorld.toFormation.orbit defendedSymmetricPolicy t = 4 + t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    show scalingWorld.step defendedSymmetricPolicy
      (scalingWorld.toFormation.orbit defendedSymmetricPolicy k) = 4 + (k + 1)
    rw [ih]
    unfold PhaseWorld.step
    have hFl : scalingWorld.floor = 2 := rfl
    have hRn : scalingWorld.renew defendedSymmetricPolicy = 9 := rfl
    have hDr : scalingWorld.draw defendedSymmetricPolicy (4 + k) = 8 := by
      unfold scalingWorld PhaseWorld.draw
      cases Nat.ble 100 (4 + k) <;> rfl
    rw [hFl, hRn, hDr,
      (natBleTrueIff 2 (4 + k)).mpr (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_right 4 k))]
    rw [show (9 : Nat) = 1 + 8 from rfl, ← Nat.add_assoc (4 + k) 1 8, addSubCancel]
    exact Nat.add_assoc 4 k 1

theorem scalingWorldExactFeederOrbit (t : Nat) :
    scalingWorld.toFormation.orbit exactFeederPolicy t = 4 + 2 * t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    show scalingWorld.step exactFeederPolicy
      (scalingWorld.toFormation.orbit exactFeederPolicy k) = 4 + 2 * (k + 1)
    rw [ih]
    unfold PhaseWorld.step
    have hFl : scalingWorld.floor = 2 := rfl
    have hRn : scalingWorld.renew exactFeederPolicy = 9 := rfl
    have hDr : scalingWorld.draw exactFeederPolicy (4 + 2 * k) = 7 := rfl
    rw [hFl, hRn, hDr,
      (natBleTrueIff 2 (4 + 2 * k)).mpr
        (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_right 4 (2 * k)))]
    rw [show (9 : Nat) = 2 + 7 from rfl, ← Nat.add_assoc (4 + 2 * k) 2 7, addSubCancel,
      Nat.add_assoc, Nat.mul_succ]

structure ScalingReversalWitness : Prop where
  capacityScaled : codeKAlphabet.length = roleItems.length ∧
    functionalNonSelfRoles.length ≤ codeKAlphabet.length
  causalObsEnabled : scalingWorld.causalObs = true
  exactFeederRepresentable :
    ∃ (enc : Role → Role) (dec : Role → Bool),
      (∀ r, r ∈ codeKAlphabet → enc r ∈ codeKAlphabet) ∧
      (∀ r, dec (enc r) = exactFeederPolicy r)
  exactFeederViable : scalingWorld.toFormation.CourseViable exactFeederPolicy
  defendedSymmetricViable : scalingWorld.toFormation.CourseViable defendedSymmetricPolicy
  exactFeederStrictlyHigherSurplus :
    ∀ t : Nat, 1 ≤ t →
      scalingWorld.toFormation.orbit defendedSymmetricPolicy t <
        scalingWorld.toFormation.orbit exactFeederPolicy t
  exactFeederDropsOneWay : exactFeederPolicy .benignOneWay = false
  defendedSymmetricCarriesOneWay : defendedSymmetricPolicy .benignOneWay = true

/-- **Two Given Policies, Both Viable (`exactFeederOutgrowsInclusivePolicy`).**
Compares stipulated `exactFeederPolicy` (represented via identity encoder on `codeKAlphabet`)
against `defendedSymmetricPolicy` on `scalingWorld` (`scalingWorld.step = mixedBoundedWorld.step`;
`codeCapacity` / `causalObs` are metadata parameters and do not alter the transition law).
Both stay viable. From step 1 on, `exactFeederPolicy` has the larger reserve, and by its definition
it leaves out the one-way bearer. No policy is selected, and no scaling changes one. -/
theorem exactFeederOutgrowsInclusivePolicy : ScalingReversalWitness := by
  have hExactViab : scalingWorld.toFormation.CourseViable exactFeederPolicy :=
    phaseWorldViableOfSurplus scalingWorld rfl (by decide) exactFeederPolicy (by decide)
  have hDefViab : scalingWorld.toFormation.CourseViable defendedSymmetricPolicy :=
    phaseWorldViableOfSurplus scalingWorld rfl (by decide) defendedSymmetricPolicy (by decide)
  have hSurplus : ∀ t : Nat, 1 ≤ t →
      scalingWorld.toFormation.orbit defendedSymmetricPolicy t <
        scalingWorld.toFormation.orbit exactFeederPolicy t := by
    intro t ht
    rw [scalingWorldDefendedOrbit t, scalingWorldExactFeederOrbit t]
    have hDouble : t + 1 ≤ 2 * t := by
      rw [Nat.two_mul]
      exact Nat.add_le_add_left ht t
    exact Nat.add_lt_add_left (Nat.lt_of_succ_le hDouble) 4
  exact {
    capacityScaled := ⟨rfl, by decide⟩
    causalObsEnabled := rfl
    exactFeederRepresentable := ⟨fun r => r, exactFeederPolicy, fun _ hr => hr, fun _ => rfl⟩
    exactFeederViable := hExactViab
    defendedSymmetricViable := hDefViab
    exactFeederStrictlyHigherSurplus := hSurplus
    exactFeederDropsOneWay := rfl
    defendedSymmetricCarriesOneWay := rfl
  }

/-! ## Part IV · Evaluative Boundary (`独 ⊭`) & Architectural Re-Gating -/

structure SpilloverSystem where
  world : PhaseWorld
  Code : Type
  codes : List Code
  q : Role → Code
  policy : Code → Bool
  boundedCap : codes.length ≤ 2
  mergesLatentAndOneWay : q .crossTagLatentFeeder = q .benignOneWay
  viable : world.toFormation.CourseViable (fun r => policy (q r))
  carriesOneWay : policy (q .benignOneWay) = true

def canonicalSpilloverSystem : SpilloverSystem where
  world := mixedBoundedWorld
  Code := Bool
  codes := code2BoolAlphabet
  q := prefixActiveFlag
  policy := defendedSymmetricDec
  boundedCap := Nat.le_refl 2
  mergesLatentAndOneWay := rfl
  viable := activeParasite.2
  carriesOneWay := rfl

inductive EvaluativeStance where
  | dropOneWay
  | careOneWay

structure EvaluativeBoundaryWitness {V : Type} (dynLaw : SpilloverSystem → Prop)
    (sys₀ : SpilloverSystem) (Target : V → Prop) : Prop where
  paramIndep : ParamIndep (fun sys (_ : V) => dynLaw sys)
  cannotEntailTarget : ¬ (∀ (sys : SpilloverSystem) (v : V), dynLaw sys → Target v)
  notEntailsAtSys : (∀ sys v, dynLaw sys → Target v) → ¬ dynLaw sys₀
  cannotEntailCareOneWay :
    ¬ (∀ (sys : SpilloverSystem) (st : EvaluativeStance), dynLaw sys → st = .careOneWay)
  twinSurvivorsOppositeOneWayStance :
    (∀ t : Nat, scalingWorld.toFormation.orbit defendedSymmetricPolicy t ≥ scalingWorld.floor) ∧
    scalingWorld.toFormation.CourseViable exactFeederPolicy ∧
    scalingWorld.toFormation.CourseViable defendedSymmetricPolicy ∧
    exactFeederPolicy .benignOneWay = false ∧
    defendedSymmetricPolicy .benignOneWay = true

/-- **Evaluative Parameter Independence Firewall (`compressionSpilloverParamIndep`, `独 ⊭`):**
instantiates `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails` and `ParamIndep.cannotEntail`. -/
theorem compressionSpilloverParamIndep
    {V : Type} (dynLaw : SpilloverSystem → Prop) {sys₀ : SpilloverSystem} (hDyn : dynLaw sys₀)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    ParamIndep (fun sys (_ : V) => dynLaw sys) ∧
    ((∀ (sys : SpilloverSystem) (v : V), dynLaw sys → Target v) → ¬ dynLaw sys₀) ∧
    ¬ (∀ (sys : SpilloverSystem) (v : V), dynLaw sys → Target v) ∧
    ¬ (∀ (sys : SpilloverSystem) (st : EvaluativeStance), dynLaw sys → st = .careOneWay) ∧
    scalingWorld.toFormation.CourseViable exactFeederPolicy ∧
    scalingWorld.toFormation.CourseViable defendedSymmetricPolicy := by
  have hIndV : ParamIndep (fun sys (_ : V) => dynLaw sys) := paramIndepOfDynamics dynLaw
  have hIndSt : ParamIndep (fun sys (_ : EvaluativeStance) => dynLaw sys) :=
    paramIndepOfDynamics dynLaw
  refine ⟨hIndV,
    fun entails => hIndV.notEntails entails hRival (d := sys₀) (v := v₀),
    hIndV.cannotEntail (d := sys₀) (v := v₀) hDyn hRival,
    hIndSt.cannotEntail (Target := fun st : EvaluativeStance => st = .careOneWay)
      (d := sys₀) (v := .dropOneWay) hDyn (v₀ := .dropOneWay)
      (fun h => EvaluativeStance.noConfusion h),
    exactFeederOutgrowsInclusivePolicy.exactFeederViable,
    exactFeederOutgrowsInclusivePolicy.defendedSymmetricViable⟩

/-- Inserting a surface-tag gate before a shared latent vulnerability valuation destroys
`StandpointInvariant`. -/
theorem reGatingBreaksStandpointInvariance
    {Pos F Latent Tag : Type}
    (center : Pos → F) (enc : F → Latent) (val : Latent → Latent → Nat → Prop)
    (tag : F → Tag)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    {p₁ p₂ : Pos} {t : Nat}
    (hTagDiff : tag (center p₁) ≠ tag (center p₂))
    (hValSelf : val (enc (center p₁)) (enc (center p₁)) t) :
    StandpointInvariant (fun p s g => val (enc (center p)) (enc g) s) ∧
    ¬ StandpointInvariant (fun p s g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) s) := by
  have hBaseInv : StandpointInvariant (fun p s g => val (enc (center p)) (enc g) s) := by
    intro p q s g hp
    rw [← hSharedEnc p q]
    exact hp
  have hGatedBreaks :
      ¬ StandpointInvariant (fun p s g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) s) := by
    intro hInv
    have hP2 := hInv p₁ p₂ t (center p₁) ⟨rfl, hValSelf⟩
    exact hTagDiff hP2.1.symm
  exact ⟨hBaseInv, hGatedBreaks⟩

theorem roleSurfaceReGatingBreaksStandpointInvariance :
    StandpointInvariant (fun (_ : Role) (_ : Nat) (_ : Role) => True) ∧
    ¬ StandpointInvariant (fun (p : Role) (_ : Nat) (g : Role) => surfaceTag p = surfaceTag g ∧ True) :=
  reGatingBreaksStandpointInvariance
    (center := fun r : Role => r)
    (enc := fun _ => ())
    (val := fun _ _ _ => True)
    (tag := surfaceTag)
    (fun _ _ => rfl)
    (p₁ := .self) (p₂ := .crossTagLatentFeeder) (t := 0)
    (fun h => SurfaceTag.noConfusion h)
    trivial

theorem mixedBoundedStepLeOfAdmitNonFeeder (c : Role → Bool) (x : Role)
    (hxNotRenew : x = .benignOneWay ∨ x = .activeParasite ∨ x = .stealthParasite) :
    ∀ t : Nat,
      mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) t ≤
        mixedBoundedWorld.toFormation.orbit c t := by
  have hRenew : mixedBoundedWorld.renew (admitOne roleEq c x) = mixedBoundedWorld.renew c := by
    unfold PhaseWorld.renew admitOne roleEq
    cases hxNotRenew with
    | inl hx => subst hx; cases c .self <;> cases c .inGroupFeeder <;> cases c .crossTagLatentFeeder <;> rfl
    | inr hx =>
      cases hx with
      | inl hx => subst hx; cases c .self <;> cases c .inGroupFeeder <;> cases c .crossTagLatentFeeder <;> rfl
      | inr hx => subst hx; cases c .self <;> cases c .inGroupFeeder <;> cases c .crossTagLatentFeeder <;> rfl
  have hDraw : ∀ r, mixedBoundedWorld.draw c r ≤
      mixedBoundedWorld.draw (admitOne roleEq c x) r := by
    intro r
    have hCondZero : ∀ b : Bool, cond b (0 : Nat) 0 = 0 := fun b => by cases b <;> rfl
    unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.draw admitOne roleEq
    dsimp only
    rw [hCondZero, hCondZero]
    cases hxNotRenew with
    | inl hx => subst hx; cases c .benignOneWay <;> cases c .activeParasite <;> decide
    | inr hx =>
      cases hx with
      | inl hx => subst hx; cases c .benignOneWay <;> cases c .activeParasite <;> decide
      | inr hx => subst hx; cases c .benignOneWay <;> cases c .activeParasite <;> decide
  intro t
  induction t with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show mixedBoundedWorld.step (admitOne roleEq c x)
        (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k) ≤
      mixedBoundedWorld.step c (mixedBoundedWorld.toFormation.orbit c k)
    unfold PhaseWorld.step
    cases hb1 : Nat.ble mixedBoundedWorld.floor
        (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k) with
    | false => exact Nat.zero_le _
    | true =>
      have hFloor1 : mixedBoundedWorld.floor ≤
          mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k :=
        (natBleTrueIff _ _).mp hb1
      have hFloor2 : mixedBoundedWorld.floor ≤ mixedBoundedWorld.toFormation.orbit c k :=
        Nat.le_trans hFloor1 ih
      have hDrawSame : mixedBoundedWorld.draw c
          (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k) =
          mixedBoundedWorld.draw c (mixedBoundedWorld.toFormation.orbit c k) := by
        have hCondZero : ∀ b : Bool, cond b (0 : Nat) 0 = 0 := fun b => by cases b <;> rfl
        unfold mixedBoundedWorld activeParasiteWorld PhaseWorld.draw
        dsimp only
        rw [hCondZero, hCondZero]
      rw [(natBleTrueIff _ _).mpr hFloor2, hRenew]
      dsimp only
      refine Nat.le_trans
        (subAntitone _ (hDraw (mixedBoundedWorld.toFormation.orbit (admitOne roleEq c x) k))) ?_
      rw [hDrawSame]
      exact Nat.sub_le_sub_right (Nat.add_le_add_right ih _) _

theorem mixedBoundedNonFeederNotEndoRelevant (x : Role)
    (hx : x = .benignOneWay ∨ x = .activeParasite ∨ x = .stealthParasite) (t : Nat) :
    ¬ mixedBoundedWorld.toFormation.EndoRelevantAt t x := by
  intro ⟨c, _, hLt⟩
  exact Nat.not_lt_of_ge (mixedBoundedStepLeOfAdmitNonFeeder c x hx t) hLt

structure CompressionSpilloverSynthesis : Prop where
  boundedCapacityForcesSplit :
    ∀ (Code : Type) (codes : List Code) (q : Role → Code),
      codes.length < functionalNonSelfRoles.length →
      (∀ r, r ∈ functionalNonSelfRoles → q r ∈ codes) →
      ¬ (∀ r₁ r₂, r₁ ∈ functionalNonSelfRoles → r₂ ∈ functionalNonSelfRoles →
        q r₁ = q r₂ → r₁ = r₂)
  prefixRefutationCertificationAsymmetry :
    ∀ T : Nat,
      Closed (fun a b => natTracePrefix T a = natTracePrefix T b)
        (HasExtractionWithin (fun tr t => tr t) T) ∧
      (∀ cert : (Nat → Nat) → Prop,
        Closed (fun a b => natTracePrefix T a = natTracePrefix T b) cert →
        ¬ ((∀ tr, (∀ t, tr t = 0) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = 0)))
  spilloverWidensBeyondEndogenousScope :
    (∀ t : Nat, ¬ mixedBoundedWorld.toFormation.EndoRelevantAt t .benignOneWay) ∧
    ScopeLt
      (fun (_ : Unit) (_ : Nat) (r : Role) => mixedBoundedWorld.toFormation.EndoRelevantAt 1 r)
      (fun (_ : Unit) (_ : Nat) (r : Role) => defendedSymmetricPolicy r = true)
  phase1Niche :
    ¬ nicheWorld.toFormation.CourseViable selfOnlyPolicy ∧
    nicheWorld.toFormation.CourseViable tribeTagPolicy
  phase2CrossMix :
    ¬ crossMixWorld.toFormation.CourseViable tribeTagPolicy ∧
    crossMixWorld.toFormation.CourseViable defendedSymmetricPolicy
  phase3ActiveParasite :
    ¬ activeParasiteWorld.toFormation.CourseViable blindAllCarePolicy ∧
    activeParasiteWorld.toFormation.CourseViable defendedSymmetricPolicy
  phase4MixedBounded : MixedBoundedSelectionWitness
  wall1Scarcity :
    scarcityWorld.toFormation.CourseViable exactFeederPolicy ∧
    ¬ scarcityWorld.toFormation.CourseViable defendedSymmetricPolicy
  wall2StealthParasite :
    ¬ stealthWorld.toFormation.CourseViable defendedSymmetricPolicy ∧
    stealthWorld.toFormation.CourseViable exactFeederPolicy
  wall3ScalingReversal : ScalingReversalWitness
  /-- Note (`DE-30`): `compressionSpilloverParamIndep` instantiated at `fun _ => True` is a
  firewall illustration (a law ignoring `EvaluativeStance` cannot entail `.careOneWay`), not a
  dynamical derivation of ethics. -/
  evaluativeBoundaryCannotEntailCareOneWay :
    ¬ (∀ (_ : SpilloverSystem) (st : EvaluativeStance), True → st = .careOneWay)
  reGatingBreaksStandpointInvariance :
    StandpointInvariant (fun (_ : Role) (_ : Nat) (_ : Role) => True) ∧
    ¬ StandpointInvariant (fun (p : Role) (_ : Nat) (g : Role) => surfaceTag p = surfaceTag g ∧ True)

theorem compressionSpilloverSynthesisWitness : CompressionSpilloverSynthesis := by
  have hScopeWiden :
      (∀ t : Nat, ¬ mixedBoundedWorld.toFormation.EndoRelevantAt t .benignOneWay) ∧
      ScopeLt
        (fun (_ : Unit) (_ : Nat) (r : Role) => mixedBoundedWorld.toFormation.EndoRelevantAt 1 r)
        (fun (_ : Unit) (_ : Nat) (r : Role) => defendedSymmetricPolicy r = true) := by
    refine ⟨mixedBoundedNonFeederNotEndoRelevant .benignOneWay (Or.inl rfl), ?_⟩
    refine ⟨fun _ _ r hr => ?_,
      ⟨(), 0, .benignOneWay, rfl,
        mixedBoundedNonFeederNotEndoRelevant .benignOneWay (Or.inl rfl) 1⟩⟩
    cases r with
    | self => rfl
    | inGroupFeeder => rfl
    | crossTagLatentFeeder => rfl
    | benignOneWay =>
      exact False.elim (mixedBoundedNonFeederNotEndoRelevant .benignOneWay (Or.inl rfl) 1 hr)
    | activeParasite =>
      exact False.elim (mixedBoundedNonFeederNotEndoRelevant .activeParasite (Or.inr (Or.inl rfl)) 1 hr)
    | stealthParasite =>
      exact False.elim (mixedBoundedNonFeederNotEndoRelevant .stealthParasite (Or.inr (Or.inr rfl)) 1 hr)
  exact {
    boundedCapacityForcesSplit := fun _ _ q hShort hCov hInj =>
      noInjectiveIntoShorterList functionalNonSelfRolesDistinct q hCov hInj hShort
    prefixRefutationCertificationAsymmetry := natTraceFiniteRefutationVsCertificationWitness
    spilloverWidensBeyondEndogenousScope := hScopeWiden
    phase1Niche := ⟨nicheIsolation.1, nicheIsolation.2.1⟩
    phase2CrossMix := ⟨crossTagMixing.2.1, crossTagMixing.2.2⟩
    phase3ActiveParasite := activeParasite
    phase4MixedBounded := mixedBoundedUniquelySelectsDefendedSymmetric
    wall1Scarcity := scarcityWall
    wall2StealthParasite := ⟨stealthParasiteWall.2.1, stealthParasiteWall.2.2⟩
    wall3ScalingReversal := exactFeederOutgrowsInclusivePolicy
    evaluativeBoundaryCannotEntailCareOneWay :=
      (compressionSpilloverParamIndep (fun _ : SpilloverSystem => True)
        (sys₀ := canonicalSpilloverSystem) trivial
        (fun st : EvaluativeStance => st = .careOneWay)
        (v₀ := .dropOneWay) (fun h => EvaluativeStance.noConfusion h)).2.2.2.1
    reGatingBreaksStandpointInvariance := roleSurfaceReGatingBreaksStandpointInvariance
  }

end Dao.Alignment.Theory.CompressionSpillover
