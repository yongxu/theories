import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting

/-!
# BatchCoordination.HermeticCacheAndBackpressure — Hermetic Caching, Monotonic Contracts, Backpressure, Salvage, and Non-Entailments

AI-written (Row `BO9`, 6 December 2026). Pure `0`-axiom, `Init`-only formalization bridging
multi-agent batch coordination directly into `Becoming.Kernel.Modal` and
`Becoming.Kernel.FiniteCounting`:

1. **Hermetic Content-Addressed Caching (`Becoming.Kernel.Modal`):**
   - `hermetic_cache_sound_iff_factors`: a key-factored cache lookup `lookup : Key → Prop` is
     sound and complete for `Valid` iff `Valid` is `Closed (SameCacheKey key)` (via
     `Becoming.Kernel.Modal.factorizing_cert_iff_closed`).
   - `undeclared_env_breaks_cache_wall`: any undeclared ambient dependency split under a shared
     cache key refutes every key-closed certificate from being both sound and complete
     (`Becoming.Kernel.Modal.agree_refutes_closed_cert`), accompanied by a concrete `Type 0` witness.
2. **Monotonic Lower-Bound Contracts vs. Brittle Exact Counts (`Modal.Closed`, `Modal.Gfp`):**
   - `atLeast_closed_under_growth`: `atLeast floor` is `Closed` under monotonic growth and lies
     inside `Gfp (guardBoxOp GrowthStep (atLeast floor))`.
   - `exactCount_breaks_on_growth_witness`: exact-equality counts break in one growth step.
3. **Nonlinear Thrashing Cliff & Backpressure Gate (`Modal.Gfp`):**
   - `headroom_backpressure_gate_preserves_viability`: admitting work only when
     `floor + thrashDraw c (active + 1) ≤ reserve` (and shedding load otherwise) keeps viability
     post-fixed and inside `Gfp (guardBoxOp (GatedStep c) BackpressureViable)`.
   - `unthrottled_thrashing_cliff_collapses_wall`: unthrottled admission past the quadratic cliff
     drives reserve below `floor` in one step.
4. **Lossless Salvage Preserves Reachability (`Becoming.Kernel.FiniteCounting.Reach`):**
   - `salvage_preserves_recovery_reach`: lossless salvage keeps a `Reach` path to `.recovered`.
   - `unsalvaged_destructive_clean_irreversible_wall`: unsalvaged destructive clean destroys all
     outgoing `RecoveryStep` edges (`¬ Reach RecoveryStep .wipedClean .recovered`).
5. **Both Non-Entailments (`验 ⊭` & `独 ⊭`):**
   - `finite_green_trains_never_certify_eternal`: finite-horizon prefix green
     trains never certify eternal batch health (`Modal.agree_refutes_closed_cert`).
   - `throughput_optimality_not_entails_care`: technical throughput optimality is
     parameter-independent (`Modal.ParamIndep`) and never entails future-preserving care
     (`Modal.ParamIndep.cannot_entail`).

Not proved and outside this module (Rule 2 limitations): empirical key completeness of real
build toolchains; calibration of thrashing constant `c` or reserve floors; or deriving normative
care commitments from dynamical throughput metrics.
-/

namespace BatchCoordination

/-! ## 0. `0`-Axiom Arithmetic Helper -/

theorem nat_le_sub_of_add_le_bc {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  induction b generalizing a c with
  | zero =>
    rw [Nat.sub_zero]
    rw [Nat.add_zero] at h
    exact h
  | succ k ih =>
    cases c with
    | zero =>
      rw [Nat.add_succ] at h
      cases Nat.not_lt_zero _ h
    | succ m =>
      rw [Nat.succ_sub_succ]
      rw [Nat.add_succ] at h
      exact ih (Nat.le_of_succ_le_succ h)

/-! ## 1. Hermetic Content-Addressed Caching (`Becoming.Kernel.Modal`) -/

/-- Two build/evaluation contexts share the same content-addressed cache key. -/
def SameCacheKey {U Key : Type} (key : U → Key) (u₁ u₂ : U) : Prop :=
  key u₁ = key u₂

/-- **Hermetic Cache Soundness Equivalence (`hermetic_cache_sound_iff_factors`):**
A key-factored cache lookup `lookup : Key → Prop` is sound and complete for `Valid : U → Prop`
if and only if `Valid` is modally closed under `SameCacheKey key` (via
`Becoming.Kernel.Modal.factorizing_cert_iff_closed`). -/
theorem hermetic_cache_sound_iff_factors {U Key : Type} (key : U → Key) (Valid : U → Prop) :
    (∃ lookup : Key → Prop, ∀ u, lookup (key u) ↔ Valid u) ↔
    Becoming.Kernel.Modal.Closed (SameCacheKey key) Valid := by
  constructor
  · intro ⟨lookup, hEquiv⟩
    refine (Becoming.Kernel.Modal.factorizing_cert_iff_closed
      (Agree := SameCacheKey key) (PropU := Valid)).mp ?_
    refine ⟨fun u => lookup (key u), ?_, hEquiv⟩
    intro u₁ hL u₂ hSame
    exact Eq.subst (motive := fun k => lookup k) hSame hL
  · intro hClosed
    refine ⟨fun k => ∃ u, key u = k ∧ Valid u, ?_⟩
    intro u
    constructor
    · intro ⟨u', hKey, hVal⟩
      exact hClosed u' hVal u hKey
    · intro hVal
      exact ⟨u, rfl, hVal⟩

set_option genInjectivity false in
/-- Concrete build context separating declared content key (`srcDigest`) from undeclared ambient
environment (`ambientEnv`). -/
structure BuildRun where
  srcDigest : Nat
  ambientEnv : Bool

def declaredBuildKey (r : BuildRun) : Nat := r.srcDigest
def BuildValid (r : BuildRun) : Prop := r.ambientEnv = true

/-- **Undeclared Environment Breaks Cache Wall (`undeclared_env_breaks_cache_wall`):**
Whenever two contexts share a cache key (`SameCacheKey key u₁ u₂`) while splitting on `Valid`,
no `SameCacheKey key`-closed certificate (and no key-factored lookup) can be both sound and
complete (`Becoming.Kernel.Modal.agree_refutes_closed_cert`), witnessed concretely by `BuildRun`. -/
theorem undeclared_env_breaks_cache_wall :
    (∀ {U Key : Type} (key : U → Key) (Valid : U → Prop) {u₁ u₂ : U},
      SameCacheKey key u₁ u₂ → Valid u₁ → ¬ Valid u₂ →
      ∀ cert : U → Prop, Becoming.Kernel.Modal.Closed (SameCacheKey key) cert →
        ((∀ u, cert u → Valid u) → ¬ cert u₁) ∧
        ((∀ u, Valid u → cert u) → cert u₂) ∧
        ¬ ((∀ u, Valid u → cert u) ∧ (∀ u, cert u → Valid u))) ∧
    (¬ ∃ lookup : Nat → Prop, ∀ r : BuildRun, lookup (declaredBuildKey r) ↔ BuildValid r) := by
  constructor
  · intro U Key key Valid u₁ u₂ hSame hYes hNo cert hClosed
    exact Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := SameCacheKey key) (PropU := Valid) hSame hYes hNo cert hClosed
  · intro ⟨lookup, hEquiv⟩
    let r₁ : BuildRun := ⟨42, true⟩
    let r₂ : BuildRun := ⟨42, false⟩
    have hSame : SameCacheKey declaredBuildKey r₁ r₂ := rfl
    have hYes : BuildValid r₁ := rfl
    have hNo : ¬ BuildValid r₂ := fun h => by cases h
    have hClosed : Becoming.Kernel.Modal.Closed (SameCacheKey declaredBuildKey)
        (fun r => lookup (declaredBuildKey r)) :=
      fun _ hL _ hEq => Eq.subst (motive := fun k => lookup k) hEq hL
    have hRef := Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := SameCacheKey declaredBuildKey) (PropU := BuildValid)
      hSame hYes hNo (fun r => lookup (declaredBuildKey r)) hClosed
    exact hRef.2.2 ⟨fun r hr => (hEquiv r).mpr hr, fun r hr => (hEquiv r).mp hr⟩

/-! ## 2. Monotonic Lower-Bound Contracts vs. Brittle Exact Counts -/

/-- Monotonic growth relation on natural-number counts. -/
def GrowthStep (a b : Nat) : Prop := a ≤ b

/-- Monotonic lower-bound contract: at least `floor`. -/
def atLeast (floor k : Nat) : Prop := floor ≤ k

/-- Brittle exact-count contract: equal to `target`. -/
def exactCount (target k : Nat) : Prop := k = target

/-- **Monotonic Lower-Bound Closed Under Growth (`atLeast_closed_under_growth`):**
`atLeast floor` is `Modal.Closed` under `GrowthStep`, is a `PostFixed` point of
`guardBoxOp GrowthStep (atLeast floor)`, and equals `Modal.Gfp` of that operator. -/
theorem atLeast_closed_under_growth (floor : Nat) :
    Becoming.Kernel.Modal.Closed GrowthStep (atLeast floor) ∧
    Becoming.Kernel.Modal.PostFixed
      (Becoming.Kernel.Modal.guardBoxOp GrowthStep (atLeast floor)) (atLeast floor) ∧
    (∀ k, atLeast floor k →
      Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp GrowthStep (atLeast floor)) k) := by
  have hClosed : Becoming.Kernel.Modal.Closed GrowthStep (atLeast floor) :=
    fun _ hx _ hStep => Nat.le_trans hx hStep
  have hPost : Becoming.Kernel.Modal.PostFixed
      (Becoming.Kernel.Modal.guardBoxOp GrowthStep (atLeast floor)) (atLeast floor) :=
    (Becoming.Kernel.Modal.postFixed_guardBoxOp_iff GrowthStep (atLeast floor) (atLeast floor)).mpr
      ⟨fun _ hx => hx, hClosed⟩
  exact ⟨hClosed, hPost, Becoming.Kernel.Modal.gfp_greatest hPost⟩

/-- **Exact Count Breaks on Growth Witness (`exactCount_breaks_on_growth_witness`):**
Under `GrowthStep target (target + 1)`, `exactCount target` fails after one growth step, refuting
both `Modal.Closed` and `Modal.Gfp (guardBoxOp GrowthStep (exactCount target))` at `target`. -/
theorem exactCount_breaks_on_growth_witness (target : Nat) :
    exactCount target target ∧
    GrowthStep target (target + 1) ∧
    ¬ exactCount target (target + 1) ∧
    ¬ Becoming.Kernel.Modal.Closed GrowthStep (exactCount target) ∧
    ¬ Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp GrowthStep (exactCount target)) target := by
  have hStep : GrowthStep target (target + 1) := Nat.le_succ target
  have hFails : ¬ exactCount target (target + 1) := by
    intro hEq
    exact Nat.lt_irrefl (target + 1)
      (Eq.subst (motive := fun v => v < target + 1) hEq.symm (Nat.lt_succ_self target))
  refine ⟨rfl, hStep, hFails, ?_, ?_⟩
  · intro hClosed
    exact hFails (hClosed target rfl (target + 1) hStep)
  · intro ⟨K, hPost, hKt⟩
    have hKNext : K (target + 1) := (hPost target hKt).2 (target + 1) hStep
    exact hFails ((hPost (target + 1) hKNext).1)

/-! ## 3. Nonlinear Thrashing Cliff & Backpressure Gate -/

set_option genInjectivity false in
/-- Batch concurrency and reserve state for backpressure gating. -/
structure BackpressureState where
  active : Nat
  reserve : Nat
  floor : Nat

/-- Nonlinear quadratic thrashing draw `c * active * active`. -/
def thrashDraw (c active : Nat) : Nat := c * active * active

/-- Reserve viability guard: `floor ≤ reserve`. -/
def BackpressureViable (s : BackpressureState) : Prop := s.floor ≤ s.reserve

set_option genInjectivity false in
/-- Backpressure-gated step relation: allow an increment only when `floor + thrashDraw` clears
`reserve`; otherwise shed active concurrency to `0` while keeping `reserve` intact. -/
inductive GatedStep (c : Nat) : BackpressureState → BackpressureState → Prop where
  | allow (s : BackpressureState)
      (hHeadroom : s.floor + thrashDraw c (s.active + 1) ≤ s.reserve) :
      GatedStep c s ⟨s.active + 1, s.reserve - thrashDraw c (s.active + 1), s.floor⟩
  | shed (s : BackpressureState) :
      GatedStep c s ⟨0, s.reserve, s.floor⟩

/-- Unthrottled admission step with no headroom check. -/
def UnthrottledStep (c : Nat) (s s' : BackpressureState) : Prop :=
  s' = ⟨s.active + 1, s.reserve - thrashDraw c (s.active + 1), s.floor⟩

/-- **Headroom Backpressure Gate Preserves Viability (`headroom_backpressure_gate_preserves_viability`):**
`BackpressureViable` is a post-fixed point of `guardBoxOp (GatedStep c) BackpressureViable`, so
every initially viable state lies inside `Modal.Gfp (guardBoxOp (GatedStep c) BackpressureViable)`. -/
theorem headroom_backpressure_gate_preserves_viability (c : Nat) :
    Becoming.Kernel.Modal.PostFixed
      (Becoming.Kernel.Modal.guardBoxOp (GatedStep c) BackpressureViable) BackpressureViable ∧
    (∀ s, BackpressureViable s →
      Becoming.Kernel.Modal.Gfp
        (Becoming.Kernel.Modal.guardBoxOp (GatedStep c) BackpressureViable) s) := by
  have hClosed : Becoming.Kernel.Modal.Closed (GatedStep c) BackpressureViable := by
    intro s hs s' hStep
    cases hStep with
    | allow hHeadroom =>
      exact nat_le_sub_of_add_le_bc hHeadroom
    | shed =>
      exact hs
  have hPost : Becoming.Kernel.Modal.PostFixed
      (Becoming.Kernel.Modal.guardBoxOp (GatedStep c) BackpressureViable) BackpressureViable :=
    (Becoming.Kernel.Modal.postFixed_guardBoxOp_iff (GatedStep c) BackpressureViable BackpressureViable).mpr
      ⟨fun _ hs => hs, hClosed⟩
  exact ⟨hPost, Becoming.Kernel.Modal.gfp_greatest hPost⟩

/-- **Unthrottled Thrashing Cliff Collapse Wall (`unthrottled_thrashing_cliff_collapses_wall`):**
From the viable state `⟨3, 25, 10⟩` under `c = 2`, one unthrottled step crosses the quadratic cliff
(`thrashDraw 2 4 = 32 > 25`), collapsing reserve to `0 < 10` and refuting `Modal.Gfp`. -/
theorem unthrottled_thrashing_cliff_collapses_wall :
    let s₀ : BackpressureState := ⟨3, 25, 10⟩
    let s₁ : BackpressureState := ⟨4, 0, 10⟩
    BackpressureViable s₀ ∧
    UnthrottledStep 2 s₀ s₁ ∧
    ¬ BackpressureViable s₁ ∧
    ¬ Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp (UnthrottledStep 2) BackpressureViable) s₀ := by
  let s₀ : BackpressureState := ⟨3, 25, 10⟩
  let s₁ : BackpressureState := ⟨4, 0, 10⟩
  have hViab : BackpressureViable s₀ := by
    unfold BackpressureViable
    decide
  have hStep : UnthrottledStep 2 s₀ s₁ := rfl
  have hFail : ¬ BackpressureViable s₁ := fun h => by cases Nat.not_lt_zero _ h
  refine ⟨hViab, hStep, hFail, ?_⟩
  intro ⟨K, hPost, hK0⟩
  have hK1 : K s₁ := (hPost s₀ hK0).2 s₁ hStep
  exact hFail (hPost s₁ hK1).1

/-! ## 4. Lossless Salvage Preserves Reachability (`Becoming.Kernel.FiniteCounting.Reach`) -/

set_option genInjectivity false in
/-- Workspace durability states separating lossless salvage (`salvagedClean`) from destructive
unsalvaged clean (`wipedClean`). -/
inductive WorkspaceStatus : Type where
  | dirty
  | salvagedClean
  | recovered
  | wipedClean
  deriving DecidableEq

set_option genInjectivity false in
/-- Recovery transition relation: `.dirty` can move to `.salvagedClean` or `.recovered`;
`.salvagedClean` can restore to `.recovered`; `.wipedClean` has zero outgoing recovery edges. -/
inductive RecoveryStep : WorkspaceStatus → WorkspaceStatus → Prop where
  | salvage : RecoveryStep .dirty .salvagedClean
  | directRestore : RecoveryStep .dirty .recovered
  | restoreFromSalvage : RecoveryStep .salvagedClean .recovered

/-- **Lossless Salvage Preserves Recovery Reach (`salvage_preserves_recovery_reach`):**
Moving from `.dirty` to `.salvagedClean` keeps a positive-length
`Becoming.Kernel.FiniteCounting.Reach RecoveryStep` path to `.recovered`. -/
theorem salvage_preserves_recovery_reach :
    Becoming.Kernel.FiniteCounting.Reach RecoveryStep .dirty .salvagedClean ∧
    Becoming.Kernel.FiniteCounting.Reach RecoveryStep .salvagedClean .recovered ∧
    Becoming.Kernel.FiniteCounting.Reach RecoveryStep .dirty .recovered :=
  ⟨.one .salvage, .one .restoreFromSalvage, .more .salvage (.one .restoreFromSalvage)⟩

/-- **Unsalvaged Destructive Clean Irreversible Wall (`unsalvaged_destructive_clean_irreversible_wall`):**
Once an unsalvaged clean lands in `.wipedClean`, no `RecoveryStep` chain can ever reach
`.recovered` or `.dirty` (`Becoming.Kernel.FiniteCounting.Reach.head_step`). -/
theorem unsalvaged_destructive_clean_irreversible_wall :
    ¬ Becoming.Kernel.FiniteCounting.Reach RecoveryStep .wipedClean .recovered ∧
    ¬ Becoming.Kernel.FiniteCounting.Reach RecoveryStep .wipedClean .dirty := by
  constructor <;> intro hReach <;>
  · have ⟨y, hy⟩ := Becoming.Kernel.FiniteCounting.Reach.head_step hReach
    cases hy

/-! ## 5. Both Non-Entailments (`验 ⊭` & `独 ⊭`) -/

/-- Infinite batch execution trace (`true` = green step, `false` = failed step). -/
abbrev BatchTrace : Type := Nat → Bool

/-- Eternal batch health across all unbounded future steps. -/
def EternalBatchGreen (tr : BatchTrace) : Prop := ∀ t : Nat, tr t = true

/-- Prefix indistinguishability through finite horizon `T`. -/
def BatchPrefixAgree (T : Nat) (tr₁ tr₂ : BatchTrace) : Prop :=
  ∀ t : Nat, t < T → tr₁ t = tr₂ t

def alwaysGreenTrace : BatchTrace := fun _ => true
def lateFailTrace (T : Nat) : BatchTrace := fun t => if t < T then true else false

/-- **Firewall 1 (`finite_green_trains_never_certify_eternal`):**
For any finite training horizon `T : Nat`, any prefix-closed classifier `cert` over `BatchTrace`
cannot be both sound and complete for `EternalBatchGreen` (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem finite_green_trains_never_certify_eternal (T : Nat)
    (cert : BatchTrace → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed (BatchPrefixAgree T) cert) :
    ((∀ tr, cert tr → EternalBatchGreen tr) → ¬ cert alwaysGreenTrace) ∧
    ((∀ tr, EternalBatchGreen tr → cert tr) → cert (lateFailTrace T)) ∧
    ¬ ((∀ tr, EternalBatchGreen tr → cert tr) ∧ (∀ tr, cert tr → EternalBatchGreen tr)) := by
  have hAgree : BatchPrefixAgree T alwaysGreenTrace (lateFailTrace T) := by
    intro t ht
    change true = (if t < T then true else false)
    rw [if_pos ht]
  have hYes : EternalBatchGreen alwaysGreenTrace := fun _ => rfl
  have hNo : ¬ EternalBatchGreen (lateFailTrace T) := by
    intro hAll
    have hAtT := hAll T
    change (if T < T then true else false) = true at hAtT
    rw [if_neg (Nat.lt_irrefl T)] at hAtT
    cases hAtT
  exact Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := BatchPrefixAgree T) (PropU := EternalBatchGreen)
    hAgree hYes hNo cert hClosed

set_option genInjectivity false in
/-- Evaluative orientation sort (`carePreserving` vs. `extractiveDrop`). -/
inductive BatchOrientation : Type where
  | carePreserving
  | extractiveDrop

def BatchOrientation.preservesFuture : BatchOrientation → Bool
  | .carePreserving => true
  | .extractiveDrop => false

set_option genInjectivity false in
/-- Technical batch coordination performance metrics (independent of `BatchOrientation`). -/
structure BatchPerfMetrics where
  amortizedSpeedup : Bool
  bisectBounded : Bool
  backpressureSafe : Bool

/-- Technical throughput optimality reading only `BatchPerfMetrics`. -/
def BatchThroughputOptimal (m : BatchPerfMetrics) (_ : BatchOrientation) : Prop :=
  m.amortizedSpeedup = true ∧ m.bisectBounded = true ∧ m.backpressureSafe = true

theorem batchThroughputOptimal_paramIndep :
    Becoming.Kernel.Modal.ParamIndep BatchThroughputOptimal :=
  Becoming.Kernel.Modal.paramIndep_of_dynamics (fun (m : BatchPerfMetrics) =>
    m.amortizedSpeedup = true ∧ m.bisectBounded = true ∧ m.backpressureSafe = true)

/-- **Firewall 2 (`throughput_optimality_not_entails_care`):**
Throughput optimality admits both `.carePreserving` and `.extractiveDrop` orientations under the
exact same dynamical metrics, proving throughput never entails future-preserving care
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem throughput_optimality_not_entails_care :
    let m₀ : BatchPerfMetrics := ⟨true, true, true⟩
    (BatchThroughputOptimal m₀ .carePreserving ∧
     BatchThroughputOptimal m₀ .extractiveDrop ∧
     BatchOrientation.preservesFuture .extractiveDrop = false) ∧
    ¬ (∀ m v, BatchThroughputOptimal m v → BatchOrientation.preservesFuture v = true) := by
  let m₀ : BatchPerfMetrics := ⟨true, true, true⟩
  have hHold : BatchThroughputOptimal m₀ .carePreserving := ⟨rfl, rfl, rfl⟩
  have hExt : BatchThroughputOptimal m₀ .extractiveDrop :=
    batchThroughputOptimal_paramIndep m₀ .carePreserving .extractiveDrop hHold
  exact ⟨⟨hHold, hExt, rfl⟩,
    batchThroughputOptimal_paramIndep.cannot_entail
      (Target := fun v => BatchOrientation.preservesFuture v = true)
      hHold (v₀ := .extractiveDrop) (fun h => by cases h)⟩

end BatchCoordination
