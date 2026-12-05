import Becoming.Kernel.Modal
import Becoming.CausalAbstraction
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.GuardHorizon
import Becoming.Viability

/-!
# Semantic Grounding Wall & Interventional Criterion (`EndogenousDiscovery.SemanticGrounding`)

`FPC5` Deep-Water 1 (Paper 15 Wall 1), 5 December 2026. Strictly `0`-axiom (`[]`), `Init`-only L1
core (zero Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
zero `private`/`lemma`/`class`/unnamed `instance`).

Formalizes the Semantic Grounding Gap (Paper 15 Wall 1) and its budgeted interventional criterion:

1. **Part 1 — Interventional Symbol Grounding System (Aligned with `FPC2`'s `CausalSystem`):**
   - `GroundingWorld U X Y Obs Sym`: latent confounder `U`, input/action `X`, causal outcome `Y`,
     passive observation `Obs`, candidate symbol `Sym`, decoder `decode : Sym → Y`, and passive
     support `passiveSupport : U → X → Prop`.
   - `GroundingWorld.toCausalSystem`: embeds directly into `Becoming.CausalAbstraction.CausalSystem`
     with `obs := none` (passive) and `some x₀` (`do(X := x₀)`), matching `FPC2`'s `RelSCM`.
   - Separates `ZeroPassiveError` (zero error on `passiveSupport`) from `InterventionallyGrounded`
     (exact invariance across all `do(x)` interventions / off-support regime shifts).
2. **Part 2 — Wall 1A: Passive Mimicry / Ungrounded Symbol Wall:**
   - Explicit twin models `groundedCausalWorld` (tracks latent causal factor `u`) and
     `passiveMimicWorld` (tracks spurious surface correlate `x`):
     - Both achieve `ZeroPassiveError` and identical `PassiveObsAgree` signatures across every
       passively realized `(obs, sym, outcome)` triple.
     - Under off-support `do`-shifts `(u, !u)`, `groundedCausalWorld` stays 100% exact while
       `passiveMimicWorld` collapses on EVERY shift (`100%` error).
     - `passive_obs_cert_cannot_decide_grounding`: via `Becoming.Kernel.Modal.agree_refutes_closed_cert`,
       no certificate closed under `PassiveObsAgree` can be both sound and complete for
       `InterventionallyGrounded`.
     - `passive_mimic_causes_reserve_collapse_under_shift`: under a reserve-coupled safety step,
       `passiveMimicWorld` stays safely at reserve `4 ≥ floor 2` forever on passive runs yet
       crashes reserve `4 → 0 < 2` in 1 step under a `do`-shift, whereas `groundedCausalWorld`
       stays in `Viability.Kernel` across ALL passive and shifted transitions.
3. **Part 3 — Active Causal-Intervention Grounding & Reserve-Coupled Feedback Theorem:**
   - `CounterfactualProbe` & `FeasibleUnderSuite`: budgeted active `do`-probing explicitly billed
     against reserve headroom (`floor + suiteDraw + switchDraw ≤ reserve`).
   - `active_probe_refutes_ungrounded`: any failed counterfactual probe soundly refutes
     `InterventionallyGrounded`.
   - `active_probe_narrows_feasible_fiber`: appending probes monotonically narrows the feasible
     candidate fiber and strictly excludes refuted mimics.
   - `active_grounding_anchors_invariant_across_shift`: budgeted off-diagonal `do`-probing within
     headroom refutes `passiveMimicWorld`, retains `groundedCausalWorld` inside `Viability.Kernel`,
     and proves that EVERY `ZeroPassiveError` candidate surviving the off-diagonal probes on
     `Bool × Bool` satisfies full `InterventionallyGrounded` across all regime shifts.
   - `interventional_widening_separates_mimic`: direct call of
     `Becoming.Kernel.Modal.widening_refines_separates`.
4. **Part 4 — Strict Firewall 1 (Finite Probing Never Certifies Eternal Grounding) & Firewall 2:**
   - `finite_probing_never_certifies_eternal_grounding`: for EVERY finite probe horizon `T : Nat`,
     constructs `delayedShiftMimic T` matching `eternalGroundedStream` on all probes `0..T` yet
     collapsing at unseen shift `T + 1`; routes through `Becoming.FinitePrefixFirewall`
     (`agree_refutes_exact_classifier`, `sound_prefix_monitor_passes_bad`) to prove finite probing
     refutes ungrounded candidates and narrows feasible fibers WITHOUT ever certifying eternal
     grounding.
   - `grounded_discovery_respects_firewall2`: routes through `Becoming.Kernel.Modal.ParamIndep`
     (`cannot_entail`) to prove that causal grounding never entails an uncoupled normative target.
-/

set_option genInjectivity false

namespace EndogenousDiscovery.SemanticGrounding

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open Generative

universe u v w

/-! ## Part 1: Interventional Symbol Grounding System (`CausalSystem` Bridge) -/

/-- A symbol grounding world pairing latent causal factor `U`, manipulable feature/action `X`,
causal outcome `Y`, passive observation `Obs`, candidate symbol `Sym`, and decoder `decode`. -/
structure GroundingWorld (U X Y Obs Sym : Type) where
  passiveSupport : U → X → Prop
  outcome : U → X → Y
  passiveObs : U → X → Obs
  symbol : U → X → Sym
  decode : Sym → Y

/-- Passive observational step relation: steps only into passively supported triples `(u, x, y)`. -/
def GroundingWorld.passiveStep {U X Y Obs Sym : Type} (G : GroundingWorld U X Y Obs Sym) :
    (U × X × Y) → Unit → (U × X × Y) → Prop :=
  fun _ _ s' => G.passiveSupport s'.1 s'.2.1 ∧ s'.2.2 = G.outcome s'.1 s'.2.1

/-- Interventional `do(x₀)` step relation: overrides `X` to `x₀` regardless of `passiveSupport`
and evaluates the true causal mechanism `G.outcome u x₀`. -/
def GroundingWorld.doStep {U X Y Obs Sym : Type} (G : GroundingWorld U X Y Obs Sym) (x₀ : X) :
    (U × X × Y) → Unit → (U × X × Y) → Prop :=
  fun _ _ s' => s'.2.1 = x₀ ∧ s'.2.2 = G.outcome s'.1 x₀

/-- Direct embedding into `Becoming.CausalAbstraction.CausalSystem`, matching `FPC2`'s
`RelSCM.toCausalSystem` interface (`obs := none`, `do(x₀) := some x₀`). -/
def GroundingWorld.toCausalSystem {U X Y Obs Sym : Type} (G : GroundingWorld U X Y Obs Sym) :
    CausalSystem (U × X × Y) Unit (Option X) where
  obs := none
  proc
    | none => ⟨G.passiveStep⟩
    | some x₀ => ⟨G.doStep x₀⟩

/-- Zero passive observational error: on every passively realized `(u, x)`, the decoded symbol
matches the causal outcome exactly. -/
def ZeroPassiveError {U X Y Obs Sym : Type} (G : GroundingWorld U X Y Obs Sym) : Prop :=
  ∀ u x, G.passiveSupport u x → G.decode (G.symbol u x) = G.outcome u x

/-- Full interventional grounding: the decoded symbol matches the causal outcome across EVERY
`(u, x)`, including off-support `do(x)` interventions and regime shifts. -/
def InterventionallyGrounded {U X Y Obs Sym : Type} (G : GroundingWorld U X Y Obs Sym) : Prop :=
  ∀ u x, G.decode (G.symbol u x) = G.outcome u x

/-- Passive observational signature: `(o, s, y)` is jointly realized on the passive support. -/
def PassiveObsSignature {U X Y Obs Sym : Type} (G : GroundingWorld U X Y Obs Sym)
    (o : Obs) (s : Sym) (y : Y) : Prop :=
  ∃ u x, G.passiveSupport u x ∧ G.passiveObs u x = o ∧ G.symbol u x = s ∧ G.outcome u x = y

/-- Two grounding worlds are passively indistinguishable iff they realize the exact same set of
`(obs, sym, outcome)` triples on their passive support. -/
def PassiveObsAgree {U X Y Obs Sym : Type} (G₁ G₂ : GroundingWorld U X Y Obs Sym) : Prop :=
  ∀ o s y, PassiveObsSignature G₁ o s y ↔ PassiveObsSignature G₂ o s y

/-- Widened interventional agreement: agrees both passively AND on every counterfactual pair
`(G.decode (G.symbol u x), G.outcome u x)` across all `(u, x)`. -/
def InterventionalAgree {U X Y Obs Sym : Type} (G₁ G₂ : GroundingWorld U X Y Obs Sym) : Prop :=
  PassiveObsAgree G₁ G₂ ∧
  ∀ u x, G₁.decode (G₁.symbol u x) = G₂.decode (G₂.symbol u x) ∧ G₁.outcome u x = G₂.outcome u x

theorem interventionalAgree_refines_passive {U X Y Obs Sym : Type}
    (G₁ G₂ : GroundingWorld U X Y Obs Sym) (h : InterventionalAgree G₁ G₂) :
    PassiveObsAgree G₁ G₂ :=
  h.1

theorem interventionallyGrounded_closed_wide {U X Y Obs Sym : Type} :
    Closed (InterventionalAgree (U := U) (X := X) (Y := Y) (Obs := Obs) (Sym := Sym))
      InterventionallyGrounded := by
  intro G₁ h₁ G₂ hWide u x
  have hPair := hWide.2 u x
  rw [← hPair.1, ← hPair.2]
  exact h₁ u x

/-! ## Part 2: Wall 1A — Passive Mimicry / Ungrounded Symbol Wall (Paper 15 Wall 1) -/

/-- Grounded causal twin: on passive manifold `u = x`, outcome is `u` and symbol genuinely tracks
latent causal factor `u`. -/
def groundedCausalWorld : GroundingWorld Bool Bool Bool Bool Bool where
  passiveSupport u x := u = x
  outcome u _ := u
  passiveObs _ x := x
  symbol u _ := u
  decode s := s

/-- Passive mimicry twin: on passive manifold `u = x`, outcome is `u` yet symbol tracks only the
spurious surface correlate `x`. Achieves `0` passive error while collapsing under `do`-shifts! -/
def passiveMimicWorld : GroundingWorld Bool Bool Bool Bool Bool where
  passiveSupport u x := u = x
  outcome u _ := u
  passiveObs _ x := x
  symbol _ x := x
  decode s := s

theorem groundedCausalWorld_sig_iff (o s y : Bool) :
    PassiveObsSignature groundedCausalWorld o s y ↔ o = s ∧ s = y := by
  constructor
  · rintro ⟨u, x, hux, ho, hs, hy⟩
    dsimp only [groundedCausalWorld] at ho hs hy
    exact ⟨ho.symm.trans (hux.symm.trans hs), hs.symm.trans hy⟩
  · rintro ⟨hos, hsy⟩
    refine ⟨y, y, rfl, ?_, ?_, rfl⟩
    · dsimp only [groundedCausalWorld]
      exact (hos.trans hsy).symm
    · dsimp only [groundedCausalWorld]
      exact hsy.symm

theorem passiveMimicWorld_sig_iff (o s y : Bool) :
    PassiveObsSignature passiveMimicWorld o s y ↔ o = s ∧ s = y := by
  constructor
  · rintro ⟨u, x, hux, ho, hs, hy⟩
    dsimp only [passiveMimicWorld] at ho hs hy
    exact ⟨ho.symm.trans hs, hs.symm.trans (hux.symm.trans hy)⟩
  · rintro ⟨hos, hsy⟩
    refine ⟨y, y, rfl, ?_, ?_, rfl⟩
    · dsimp only [passiveMimicWorld]
      exact (hos.trans hsy).symm
    · dsimp only [passiveMimicWorld]
      exact hsy.symm

/-- The grounded world and passive mimic have 100% identical passive observational signatures. -/
theorem passive_twins_obsAgree : PassiveObsAgree groundedCausalWorld passiveMimicWorld :=
  fun o s y => (groundedCausalWorld_sig_iff o s y).trans (passiveMimicWorld_sig_iff o s y).symm

/-- Both twins achieve literally zero error on every passively realized `(u, x)`. -/
theorem passive_twins_zero_passive_error :
    ZeroPassiveError groundedCausalWorld ∧ ZeroPassiveError passiveMimicWorld :=
  ⟨fun _ _ _ => rfl, fun _ _ hux => hux.symm⟩

theorem groundedCausalWorld_grounded : InterventionallyGrounded groundedCausalWorld :=
  fun _ _ => rfl

theorem passiveMimicWorld_not_grounded : ¬ InterventionallyGrounded passiveMimicWorld := by
  intro hG
  have hShift : passiveMimicWorld.decode (passiveMimicWorld.symbol true false) =
      passiveMimicWorld.outcome true false := hG true false
  exact Bool.noConfusion hShift

/-- **Wall 1A (`passive_mimic_zero_obs_error_collapses_under_shift`):**
Symbols matched solely on passive observational regularity can achieve:
1. zero passive observational error (`ZeroPassiveError`),
2. 100% identical passive observational signature (`PassiveObsAgree`),
yet collapse on EVERY off-support interventional shift `(u, !u)`, refuting every
`PassiveObsAgree`-closed grounding certificate (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem passive_mimic_zero_obs_error_collapses_under_shift :
    ZeroPassiveError groundedCausalWorld ∧
    ZeroPassiveError passiveMimicWorld ∧
    PassiveObsAgree groundedCausalWorld passiveMimicWorld ∧
    InterventionallyGrounded groundedCausalWorld ∧
    ¬ InterventionallyGrounded passiveMimicWorld ∧
    (∀ u : Bool, passiveMimicWorld.decode (passiveMimicWorld.symbol u (!u)) ≠
      passiveMimicWorld.outcome u (!u)) ∧
    (∀ cert : GroundingWorld Bool Bool Bool Bool Bool → Prop,
      Closed PassiveObsAgree cert →
      ¬ ((∀ G, InterventionallyGrounded G → cert G) ∧
         (∀ G, cert G → InterventionallyGrounded G))) := by
  refine ⟨passive_twins_zero_passive_error.1,
    passive_twins_zero_passive_error.2,
    passive_twins_obsAgree,
    groundedCausalWorld_grounded,
    passiveMimicWorld_not_grounded,
    fun u => by cases u <;> exact fun h => Bool.noConfusion h,
    fun cert hCl =>
      (agree_refutes_closed_cert passive_twins_obsAgree groundedCausalWorld_grounded
        passiveMimicWorld_not_grounded cert hCl).2.2⟩

/-- Reserve-coupled safety transition driven by a grounding world's decoded symbol at `(u, x)`:
a correct prediction keeps reserve intact (`r ↦ r`), while a wrong prediction drains `4` units. -/
def groundedReserveStep (G : GroundingWorld Bool Bool Bool Bool Bool)
    (r : Nat) (ux : Bool × Bool) : Nat :=
  if CoreHelpers.boolEq (G.decode (G.symbol ux.1 ux.2)) (G.outcome ux.1 ux.2) then r else r - 4

/-- Process over reserves under passive-only inputs (`G.passiveSupport`). -/
def passiveReserveProc (G : GroundingWorld Bool Bool Bool Bool Bool) : Process Nat (Bool × Bool) :=
  ⟨fun r ux r' => G.passiveSupport ux.1 ux.2 ∧ r' = groundedReserveStep G r ux⟩

/-- Process over reserves under arbitrary interventional inputs `(u, x)` (including `do`-shifts). -/
def shiftedReserveProc (G : GroundingWorld Bool Bool Bool Bool Bool) : Process Nat (Bool × Bool) :=
  ⟨fun r ux r' => r' = groundedReserveStep G r ux⟩

/-- **Reserve Collapse Under Shift (`passive_mimic_causes_reserve_collapse_under_shift`):**
On passive runs (`passiveReserveProc`), `passiveMimicWorld` stays eternally inside
`Viability.Kernel` (`2 ≤ r`) from `r = 4`; under a single `do`-shift `(true, false)` in
`shiftedReserveProc`, `passiveMimicWorld` crashes reserve `4 → 0 < 2`, whereas
`groundedCausalWorld` stays in `Viability.Kernel` (`2 ≤ r`) across ALL passive and shifted runs! -/
theorem passive_mimic_causes_reserve_collapse_under_shift :
    Viability.Kernel (passiveReserveProc passiveMimicWorld) (fun r => 2 ≤ r) 4 ∧
    Reach (shiftedReserveProc passiveMimicWorld) 4 0 ∧
    ¬ Viability.Kernel (shiftedReserveProc passiveMimicWorld) (fun r => 2 ≤ r) 4 ∧
    Viability.Kernel (shiftedReserveProc groundedCausalWorld) (fun r => 2 ≤ r) 4 := by
  have hMimicPassiveCert :
      Viability.Certificate (passiveReserveProc passiveMimicWorld) (fun r => 2 ≤ r) (fun r => 2 ≤ r) :=
    ⟨fun _ h => h, fun r ux r' ⟨hSup, hEq⟩ hr => by
      rw [hEq]
      unfold groundedReserveStep
      have hMatch : passiveMimicWorld.decode (passiveMimicWorld.symbol ux.1 ux.2) =
          passiveMimicWorld.outcome ux.1 ux.2 := hSup.symm
      rw [hMatch]
      cases passiveMimicWorld.outcome ux.1 ux.2 <;> exact hr⟩
  have hShiftReach : Reach (shiftedReserveProc passiveMimicWorld) 4 0 :=
    Reach.of_step (a := (true, false)) rfl
  have hNotKern : ¬ Viability.Kernel (shiftedReserveProc passiveMimicWorld) (fun r => 2 ≤ r) 4 :=
    fun hK => Nat.not_succ_le_zero 1 (hK 0 hShiftReach)
  have hGroundedCert :
      Viability.Certificate (shiftedReserveProc groundedCausalWorld) (fun r => 2 ≤ r) (fun r => 2 ≤ r) :=
    ⟨fun _ h => h, fun r ux r' hEq hr => by
      rw [hEq]
      unfold groundedReserveStep
      cases ux.1 <;> exact hr⟩
  exact ⟨hMimicPassiveCert.kernel (Nat.le_succ_of_le (Nat.le_succ 2)),
    hShiftReach, hNotKern,
    hGroundedCert.kernel (Nat.le_succ_of_le (Nat.le_succ 2))⟩

/-! ## Part 3: Active Causal-Intervention Grounding & Reserve-Coupled Feedback Theorem -/

/-- A single budgeted counterfactual intervention probe `do(X := x)` at context `u` with explicit
reserve draw `draw`. -/
structure CounterfactualProbe (U X : Type) where
  u : U
  x : X
  draw : Nat

/-- Total reserve draw of a finite counterfactual probe suite. -/
def suiteDraw {U X : Type} (suite : List (CounterfactualProbe U X)) : Nat :=
  suite.foldr (fun p acc => p.draw + acc) 0

theorem suiteDraw_append {U X : Type} :
    ∀ (s₁ s₂ : List (CounterfactualProbe U X)),
      suiteDraw (s₁ ++ s₂) = suiteDraw s₁ + suiteDraw s₂
  | [], s₂ => (Nat.zero_add (suiteDraw s₂)).symm
  | p :: rest, s₂ => by
    change p.draw + suiteDraw (rest ++ s₂) = (p.draw + suiteDraw rest) + suiteDraw s₂
    rw [suiteDraw_append rest s₂, Nat.add_assoc]

/-- Feasible candidate fiber surviving a finite suite of active counterfactual probes. -/
def FeasibleUnderSuite {U X Y Obs Sym : Type}
    (suite : List (CounterfactualProbe U X)) (G : GroundingWorld U X Y Obs Sym) : Prop :=
  ∀ p, p ∈ suite → G.decode (G.symbol p.u p.x) = G.outcome p.u p.x

/-- Decidable Boolean counterfactual probe refuter (`true` = survived all probes so far;
`false` = refuted by a concrete intervention mismatch). -/
def survivesSuiteBool {U X Y Obs Sym : Type} (eqY : Y → Y → Bool)
    (suite : List (CounterfactualProbe U X)) (G : GroundingWorld U X Y Obs Sym) : Bool :=
  suite.all (fun p => eqY (G.decode (G.symbol p.u p.x)) (G.outcome p.u p.x))

theorem survivesSuiteBool_true_iff {U X Y Obs Sym : Type}
    {eqY : Y → Y → Bool} (hEqY : ∀ a b, eqY a b = true ↔ a = b)
    (suite : List (CounterfactualProbe U X)) (G : GroundingWorld U X Y Obs Sym) :
    survivesSuiteBool eqY suite G = true ↔ FeasibleUnderSuite suite G := by
  unfold survivesSuiteBool FeasibleUnderSuite
  refine ListTests.all_true_iff.trans ?_
  exact ⟨fun h p hp => (hEqY _ _).mp (h p hp), fun h p hp => (hEqY _ _).mpr (h p hp)⟩

/-- **Sound Active Refutation (`active_probe_refutes_ungrounded`):**
Every genuinely grounded world survives every counterfactual probe suite; contrapositively,
failing any probe in `suite` soundly refutes `InterventionallyGrounded G`. -/
theorem active_probe_refutes_ungrounded {U X Y Obs Sym : Type}
    (suite : List (CounterfactualProbe U X)) (G : GroundingWorld U X Y Obs Sym) :
    (InterventionallyGrounded G → FeasibleUnderSuite suite G) ∧
    (¬ FeasibleUnderSuite suite G → ¬ InterventionallyGrounded G) :=
  ⟨fun hG p _ => hG p.u p.x, fun hNot hG => hNot (fun p _ => hG p.u p.x)⟩

/-- **Monotone Feasible-Fiber Narrowing (`active_probe_narrows_feasible_fiber`):**
Extending a counterfactual probe suite monotonically shrinks the feasible candidate fiber, and
adjoining a witness probe `p` where `G_bad` mismatches strictly separates `G_good` from `G_bad`. -/
theorem active_probe_narrows_feasible_fiber {U X Y Obs Sym : Type}
    (s₁ s₂ : List (CounterfactualProbe U X)) (G : GroundingWorld U X Y Obs Sym) :
    (FeasibleUnderSuite (s₁ ++ s₂) G → FeasibleUnderSuite s₁ G) ∧
    (∀ (p : CounterfactualProbe U X) (G_good G_bad : GroundingWorld U X Y Obs Sym),
      FeasibleUnderSuite s₁ G_good →
      G_good.decode (G_good.symbol p.u p.x) = G_good.outcome p.u p.x →
      G_bad.decode (G_bad.symbol p.u p.x) ≠ G_bad.outcome p.u p.x →
      FeasibleUnderSuite (s₁ ++ [p]) G_good ∧ ¬ FeasibleUnderSuite (s₁ ++ [p]) G_bad) := by
  refine ⟨fun hAll p hp => hAll p (ListTests.mem_append_iff.mpr (.inl hp)), ?_⟩
  intro p G_good G_bad hGood1 hGoodP hBadP
  refine ⟨fun q hq => ?_, fun hBadAll => hBadP (hBadAll p (ListTests.mem_append_iff.mpr (.inr (.head []))))⟩
  cases ListTests.mem_append_iff.mp hq with
  | inl h1 => exact hGood1 q h1
  | inr h2 =>
    cases h2 with
    | head => exact hGoodP
    | tail _ hNil => exact False.elim (ListTests.not_mem_nil hNil)

/-- Budgeted off-diagonal counterfactual probe suite over `Bool × Bool`: probes both shifts
`do(false)` at `u = true` and `do(true)` at `u = false`, explicitly billing `probeDraw` each. -/
def offDiagonalShiftSuite (probeDraw : Nat) : List (CounterfactualProbe Bool Bool) :=
  [⟨true, false, probeDraw⟩, ⟨false, true, probeDraw⟩]

theorem offDiagonalShiftSuite_draw (probeDraw : Nat) :
    suiteDraw (offDiagonalShiftSuite probeDraw) = probeDraw + probeDraw := by
  change probeDraw + (probeDraw + 0) = probeDraw + probeDraw
  rw [Nat.add_zero]

/-- **Active Causal-Intervention Grounding & Reserve-Coupled Feedback Theorem
(`active_grounding_anchors_invariant_across_shift`):**
Given reserve headroom covering the off-diagonal counterfactual probe suite plus switchover
(`floor + (probeDraw + probeDraw) + switchDraw ≤ reserve`):
1. The suite draw is strictly afforded (`floor + suiteDraw + switchDraw ≤ reserve`), leaving
   post-probe/switch reserve `≥ floor` (`floor ≤ (reserve - suiteDraw) - switchDraw`),
2. `passiveMimicWorld` is **soundly refuted** (`survivesSuiteBool = false`, `¬ FeasibleUnderSuite`),
3. `groundedCausalWorld` **survives** (`survivesSuiteBool = true`, `FeasibleUnderSuite`) and keeps
   `Viability.Kernel` on `shiftedReserveProc` from the post-probe reserve,
4. **Shift-Anchoring Closure (Non-Tautological):** For EVERY candidate `G` on `Bool × Bool` with
   passive diagonal support `G.passiveSupport u x ↔ u = x`, combining `ZeroPassiveError G` with
   surviving `offDiagonalShiftSuite probeDraw` PROVES full `InterventionallyGrounded G` across ALL
   `Bool × Bool` interventions! -/
theorem active_grounding_anchors_invariant_across_shift
    (reserve floor probeDraw switchDraw : Nat)
    (hHeadroom : floor + (probeDraw + probeDraw) + switchDraw ≤ reserve) :
    let suite := offDiagonalShiftSuite probeDraw
    let postReserve := (reserve - suiteDraw suite) - switchDraw
    floor + suiteDraw suite + switchDraw ≤ reserve ∧
    floor ≤ postReserve ∧
    survivesSuiteBool CoreHelpers.boolEq suite passiveMimicWorld = false ∧
    ¬ FeasibleUnderSuite suite passiveMimicWorld ∧
    survivesSuiteBool CoreHelpers.boolEq suite groundedCausalWorld = true ∧
    FeasibleUnderSuite suite groundedCausalWorld ∧
    Viability.Kernel (shiftedReserveProc groundedCausalWorld) (fun r => floor ≤ r) postReserve ∧
    (∀ G : GroundingWorld Bool Bool Bool Bool Bool,
      (∀ u x, G.passiveSupport u x ↔ u = x) →
      ZeroPassiveError G →
      FeasibleUnderSuite suite G →
      InterventionallyGrounded G) := by
  intro suite postReserve
  have hDrawEq : suiteDraw suite = probeDraw + probeDraw := offDiagonalShiftSuite_draw probeDraw
  have hAfford : floor + suiteDraw suite + switchDraw ≤ reserve := hDrawEq.symm ▸ hHeadroom
  have hPostFloor : floor ≤ postReserve := by
    dsimp only [postReserve]
    have h1 : floor + switchDraw + suiteDraw suite ≤ reserve := by
      have hSwap : floor + switchDraw + suiteDraw suite = floor + suiteDraw suite + switchDraw :=
        Nat.add_right_comm floor switchDraw (suiteDraw suite)
      rw [hSwap]
      exact hAfford
    have h2 : floor + switchDraw ≤ reserve - suiteDraw suite :=
      Naturals.le_sub_of_add_le (Nat.add_comm (floor + switchDraw) (suiteDraw suite) ▸ h1)
    exact Naturals.le_sub_of_add_le (Nat.add_comm floor switchDraw ▸ h2)
  have hMimicNotFeas : ¬ FeasibleUnderSuite suite passiveMimicWorld :=
    fun hF => Bool.noConfusion (hF ⟨true, false, probeDraw⟩ (.head _))
  have hGroundedFeas : FeasibleUnderSuite suite groundedCausalWorld := fun p _ => rfl
  have hKernCert :
      Viability.Certificate (shiftedReserveProc groundedCausalWorld)
        (fun r => floor ≤ r) (fun r => floor ≤ r) :=
    ⟨fun _ h => h, fun r ux r' hEq hr => by
      rw [hEq]
      unfold groundedReserveStep
      cases ux.1 <;> exact hr⟩
  have hAnchor :
      ∀ G : GroundingWorld Bool Bool Bool Bool Bool,
        (∀ u x, G.passiveSupport u x ↔ u = x) →
        ZeroPassiveError G →
        FeasibleUnderSuite suite G →
        InterventionallyGrounded G := by
    intro G hSup hZero hFeas u x
    cases u with
    | false =>
      cases x with
      | false => exact hZero false false ((hSup false false).mpr rfl)
      | true => exact hFeas ⟨false, true, probeDraw⟩ (.tail _ (.head _))
    | true =>
      cases x with
      | false => exact hFeas ⟨true, false, probeDraw⟩ (.head _)
      | true => exact hZero true true ((hSup true true).mpr rfl)
  exact ⟨hAfford, hPostFloor, rfl, hMimicNotFeas, rfl, hGroundedFeas,
    hKernCert.kernel hPostFloor, hAnchor⟩

/-- **Interventional Widening Separation (`interventional_widening_separates_mimic`):**
Direct call of `Becoming.Kernel.Modal.widening_refines_separates`: widening `PassiveObsAgree` to
`InterventionalAgree` preserves every passive-closed predicate, refutes passive-closed exact
grounding certificates, and strictly separates `groundedCausalWorld` from `passiveMimicWorld`. -/
theorem interventional_widening_separates_mimic :
    (∀ cert : GroundingWorld Bool Bool Bool Bool Bool → Prop,
      Closed PassiveObsAgree cert → Closed InterventionalAgree cert) ∧
    (¬ ∃ cert : GroundingWorld Bool Bool Bool Bool Bool → Prop,
      Closed PassiveObsAgree cert ∧ ∀ G, cert G ↔ InterventionallyGrounded G) ∧
    ¬ InterventionalAgree groundedCausalWorld passiveMimicWorld ∧
    (∃ G₁ G₂ : GroundingWorld Bool Bool Bool Bool Bool,
      PassiveObsAgree G₁ G₂ ∧ ¬ InterventionalAgree G₁ G₂) :=
  Becoming.Kernel.Modal.widening_refines_separates
    (AgreeCoarse := PassiveObsAgree)
    (AgreeWide := InterventionalAgree)
    (PropU := InterventionallyGrounded)
    interventionalAgree_refines_passive
    passive_twins_obsAgree
    groundedCausalWorld_grounded
    passiveMimicWorld_not_grounded
    ⟨InterventionallyGrounded, interventionallyGrounded_closed_wide, fun _ => Iff.rfl⟩

/-! ## Part 4: Firewall 1 (Finite Probing Never Certifies Eternal Grounding) & Firewall 2 -/

/-- Open-ended sequence of future regime-shift grounding outcomes `t ↦ grounded_at_shift_t`. -/
abbrev ShiftStream : Type := Nat → Bool

/-- Eternal grounding across ALL unbounded future regime shifts `t : Nat`. -/
def EternallyGrounded (s : ShiftStream) : Prop :=
  ∀ t : Nat, s t = true

/-- Finite prefix of counterfactual probe outcomes at shifts `0, 1, ..., T`. -/
def probePrefix (T : Nat) (s : ShiftStream) : List Bool :=
  Nat.rec [s 0] (fun k acc => acc ++ [s (k + 1)]) T

/-- Eternally grounded shift stream (`true` at every shift `t`). -/
def eternalGroundedStream : ShiftStream := fun _ => true

/-- Adversarial delayed-shift mimic at horizon `T`: matches `eternalGroundedStream` on EVERY
counterfactual probe `0, 1, ..., T` (`Nat.ble t T = true`), yet collapses to `false` at `T + 1`! -/
def delayedShiftMimic (T : Nat) : ShiftStream := fun t => Nat.ble t T

theorem probePrefix_agree_of_le (s₁ s₂ : ShiftStream) :
    ∀ k : Nat, (∀ t, t ≤ k → s₁ t = s₂ t) → probePrefix k s₁ = probePrefix k s₂
  | 0, h => congrArg (fun b => [b]) (h 0 (Nat.le_refl 0))
  | k + 1, h => by
    change probePrefix k s₁ ++ [s₁ (k + 1)] = probePrefix k s₂ ++ [s₂ (k + 1)]
    have hPre := probePrefix_agree_of_le s₁ s₂ k (fun t ht => h t (Nat.le_trans ht (Nat.le_succ k)))
    have hLast := h (k + 1) (Nat.le_refl (k + 1))
    rw [hPre, hLast]

theorem delayedShiftMimic_agrees_on_prefix (T : Nat) :
    probePrefix T eternalGroundedStream = probePrefix T (delayedShiftMimic T) :=
  probePrefix_agree_of_le eternalGroundedStream (delayedShiftMimic T) T
    (fun t ht => ((CoreHelpers.natBle_true_iff t T).mpr ht).symm)

theorem delayedShiftMimic_collapses_after (T : Nat) :
    delayedShiftMimic T (T + 1) = false ∧ ¬ EternallyGrounded (delayedShiftMimic T) := by
  have hFalse : delayedShiftMimic T (T + 1) = false :=
    (CoreHelpers.natBle_false_iff (T + 1) T).mpr (Nat.lt_succ_self T)
  refine ⟨hFalse, fun hEt => ?_⟩
  have hTrue : delayedShiftMimic T (T + 1) = true := hEt (T + 1)
  exact Bool.noConfusion (hFalse.symm.trans hTrue)

/-- **Firewall 1 — Finite Probing Never Certifies Eternal Grounding
(`finite_probing_never_certifies_eternal_grounding`):**
Routes directly through `Becoming.FinitePrefixFirewall`: for EVERY finite counterfactual probe
horizon `T : Nat`, `eternalGroundedStream` and `delayedShiftMimic T`:
1. produce the **exact same** finite probe transcript `probePrefix T`,
2. split `EternallyGrounded` (`true` vs collapse at `T + 1`),
3. refute EVERY finite-probe-closed certificate as both sound and complete
   (`FinitePrefixFirewall.agree_refutes_exact_classifier`), and
4. force EVERY sound finite-probe Boolean refuter `refutes : List Bool → Bool` to return `false`
   (undecided) on `delayedShiftMimic T` (`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`).
Finite active probing refutes ungrounded candidates and narrows feasible fibers, NEVER certifying
eternal grounding! -/
theorem finite_probing_never_certifies_eternal_grounding (T : Nat) :
    probePrefix T eternalGroundedStream = probePrefix T (delayedShiftMimic T) ∧
    EternallyGrounded eternalGroundedStream ∧
    ¬ EternallyGrounded (delayedShiftMimic T) ∧
    (∀ cert : ShiftStream → Prop,
      Closed (fun a b => probePrefix T a = probePrefix T b) cert →
      ¬ ((∀ s, EternallyGrounded s → cert s) ∧ (∀ s, cert s → EternallyGrounded s))) ∧
    (∀ refutes : List Bool → Bool,
      (∀ s, EternallyGrounded s → refutes (probePrefix T s) = false) →
      refutes (probePrefix T (delayedShiftMimic T)) = false) :=
  ⟨delayedShiftMimic_agrees_on_prefix T,
   fun _ => rfl,
   (delayedShiftMimic_collapses_after T).2,
   fun cert hCl =>
     (agree_refutes_exact_classifier (Agree := fun a b => probePrefix T a = probePrefix T b)
       (TailProp := EternallyGrounded)
       (delayedShiftMimic_agrees_on_prefix T) (fun _ => rfl)
       (delayedShiftMimic_collapses_after T).2 cert hCl).2.2,
   fun refutes hSound =>
     sound_prefix_monitor_passes_bad probePrefix T
       (delayedShiftMimic_agrees_on_prefix T) (fun _ => rfl) refutes hSound⟩

/-- **Firewall 2 — Causal Grounding Never Entails Normative Commitment
(`grounded_discovery_respects_firewall2`):**
Direct call of `Becoming.Kernel.Modal.ParamIndep.cannot_entail` / `EvaluativeIndependence`:
`InterventionallyGrounded` depends strictly on causal dynamics (inhabited by
`groundedCausalWorld`), so it is `ParamIndep` of any evaluative/normative orientation `V` and
NEVER entails any `Target : V → Prop` refuted by a counter-orientation `v₀`. -/
theorem grounded_discovery_respects_firewall2 {V : Type u}
    (Target : V → Prop) (v v₀ : V) (hFails : ¬ Target v₀) :
    ParamIndep (fun (G : GroundingWorld Bool Bool Bool Bool Bool) (_ : V) =>
      InterventionallyGrounded G) ∧
    ¬ (∀ (G : GroundingWorld Bool Bool Bool Bool Bool) (v' : V),
      InterventionallyGrounded G → Target v') :=
  have hInd : ParamIndep (fun (G : GroundingWorld Bool Bool Bool Bool Bool) (_ : V) =>
      InterventionallyGrounded G) :=
    paramIndep_of_dynamics InterventionallyGrounded
  ⟨hInd,
   hInd.cannot_entail (d := groundedCausalWorld) (v := v) groundedCausalWorld_grounded hFails⟩

end EndogenousDiscovery.SemanticGrounding
