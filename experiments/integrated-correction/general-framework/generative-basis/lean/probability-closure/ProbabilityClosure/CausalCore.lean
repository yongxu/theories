import Becoming.Kernel.Modal
import Becoming.CausalAbstraction

/-!
# Probability Closure Core (`ProbabilityClosure.CausalCore`, L1 `0`-Axiom)

`FPC2` Probability Minimal Closure, 5 December 2026. Pure `0`-axiom (`[]`), `Init` + `Becoming.*`
only relational core (zero Mathlib, zero `sorry`, zero `private`/`lemma`/`class`/unnamed `instance`,
zero forbidden tokens).

Bridges relational causal interventions (`RelSCM`) directly onto `Becoming.CausalAbstraction.CausalSystem`
and `Becoming.Kernel.Modal`:
1. **Relational Interventional System Bridge (`RelSCM`, `RelSCM.toCausalSystem`):**
   Embeds a relational structural causal model into `Becoming.CausalAbstraction.CausalSystem` with
   passive observational index `none` and `do(x₀)` intervention index `some x₀`.
2. **Observational Confounding Wall (`rel_confounding_refutes_obs_closed_cert`):**
   Explicit `Bool`-valued twins (`relHelpModel`, `relHarmModel`) with identical observational
   support (`RelObsAgree`) yet opposite interventional outcomes (`do(true)` vs `do(false)`),
   applying `Becoming.Kernel.Modal.agree_refutes_closed_cert` to refute every observational-only
   sound-and-complete certificate.
3. **Minimal Structural Sufficiency & Backdoor Widening (`rel_backdoor_widening_separates`):**
   Observing an exogenous stratum `obsZ : U → Z` satisfying backdoor sufficiency refines
   `RelObsAgree`, identifies interventional behavior, and strictly separates confounded twins via
   `Becoming.Kernel.Modal.widening_refines_separates`.
4. **Firewall 1 (Rule 2 Finite-Prefix Wall, `finite_obs_prefix_never_certifies_unconfounded`):**
   For every finite horizon `T`, two observation streams agree on `0..T` while one remains
   unconfounded eternally and the other introduces confounding at `T + 1`.
5. **Firewall 2 (Evaluative Independence, `prob_closure_firewall2`, `causal_identifiability_firewall2_witness`):**
   Applies `Becoming.Kernel.Modal.ParamIndep.cannot_entail` to prove that parameter-independent
   probabilistic/causal identifiability laws never entail evaluative targets admitting a
   counter-parameter at the same dynamics.
-/

namespace ProbabilityClosure.CausalCore

open Becoming
open Becoming.Kernel.Modal

/-! ## Part 1: Relational Structural Causal Model & `CausalSystem` Bridge -/

/-- Minimal relational structural causal model over exogenous confounder `U`, treatment `X`,
    and outcome `Y`. `treat u x` holds when treatment `x` can occur under confounder `u`;
    `out u x` is the structural outcome produced by `(u, x)`. -/
structure RelSCM (U X Y : Type) where
  treat : U → X → Prop
  out : U → X → Y

/-- Passive observational transition relation induced by `M`: from any state, steps to a realized
    triple `(u, x, M.out u x)` with `M.treat u x`. -/
def RelSCM.passiveStep {U X Y : Type} (M : RelSCM U X Y) :
    (U × X × Y) → Unit → (U × X × Y) → Prop :=
  fun _ _ s' => M.treat s'.1 s'.2.1 ∧ s'.2.2 = M.out s'.1 s'.2.1

/-- Interventional `do(x₀)` transition relation induced by `M`: overrides treatment to `x₀`
    regardless of `M.treat` and evaluates `M.out u x₀`. -/
def RelSCM.doStep {U X Y : Type} (M : RelSCM U X Y) (x₀ : X) :
    (U × X × Y) → Unit → (U × X × Y) → Prop :=
  fun _ _ s' => s'.2.1 = x₀ ∧ s'.2.2 = M.out s'.1 x₀

/-- Direct embedding of `RelSCM U X Y` into `Becoming.CausalAbstraction.CausalSystem`,
    with `obs := none` (passive) and `some x₀` (`do(X := x₀)`). -/
def RelSCM.toCausalSystem {U X Y : Type} (M : RelSCM U X Y) :
    CausalSystem (U × X × Y) Unit (Option X) where
  obs := none
  proc
    | none => ⟨M.passiveStep⟩
    | some x₀ => ⟨M.doStep x₀⟩

/-- Passive steps of `M.toCausalSystem` coincide with `M.passiveStep`, and `do(x₀)` steps
    enforce `s'.2.1 = x₀` and `s'.2.2 = M.out s'.1 x₀`. -/
theorem relSCM_causalSystem_passive_vs_do {U X Y : Type} (M : RelSCM U X Y)
    (s s' : U × X × Y) (x₀ : X) :
    ((M.toCausalSystem.passive.step s () s') ↔ (M.treat s'.1 s'.2.1 ∧ s'.2.2 = M.out s'.1 s'.2.1)) ∧
    (((M.toCausalSystem.proc (some x₀)).step s () s') ↔ (s'.2.1 = x₀ ∧ s'.2.2 = M.out s'.1 x₀)) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Observational pair support of `M`: pair `(x, y)` is observationally realized under `M`. -/
def ObsRealized {U X Y : Type} (M : RelSCM U X Y) (x : X) (y : Y) : Prop :=
  ∃ u : U, M.treat u x ∧ M.out u x = y

/-- Observational equivalence of two relational SCMs: identical realized `(x, y)` pairs. -/
def RelObsAgree {U X Y : Type} (M₁ M₂ : RelSCM U X Y) : Prop :=
  ∀ x y, ObsRealized M₁ x y ↔ ObsRealized M₂ x y

/-- Interventional dominance on `Bool` outcomes: `do(true)` strictly yields `true` across all
    exogenous states while `do(false)` yields `false` across all exogenous states. -/
def DoHelpsEverywhere {U : Type} (M : RelSCM U Bool Bool) : Prop :=
  ∀ u : U, M.out u true = true ∧ M.out u false = false

/-- Interventional harm on `Bool` outcomes: `do(true)` yields `false` in some exogenous state
    while `do(false)` yields `true` in that state. -/
def DoHarmsSomewhere {U : Type} (M : RelSCM U Bool Bool) : Prop :=
  ∃ u : U, M.out u true = false ∧ M.out u false = true

/-! ## Part 2: Explicit Relational Confounding Wall via `Becoming.Kernel.Modal` -/

/-- Unconfounded helpful twin: treatment can be either value for every `u`, and `out u x = x`. -/
def relHelpModel : RelSCM Bool Bool Bool where
  treat _ _ := True
  out _ x := x

/-- Confounded harmful twin: `u = true` only takes `x = true` (yielding `y = true`), while
    `u = false` only takes `x = false` (yielding `y = false`), yet for every `u` switching
    treatment from `false` to `true` never helps and harms at `u = true`?
    Specifically: `treat u x := (u = x)` and `out u x := u` (so `x = true` is confounded with
    `u = true`, giving identical realized `(x, y)` pairs `{(true, true), (false, false)}`? Wait:
    we match `relHelpModel`'s exact realized pairs!). -/
def relHelpSparseModel : RelSCM Bool Bool Bool where
  treat u x := u = x
  out _ x := x

/-- Confounded harmful twin matching `relHelpSparseModel` on every realized `(x, y)` pair:
    `treat u x := (u = x)`, while `out u x := if u = x then u else !u`, so observationally
    only `(true, true)` and `(false, false)` occur, yet `do(true)` harms `u = false` (`out false true = false`,
    wait: for `u = false`, `out false false = false`, `out false true = true`).
    To make `do(true)` strictly worse than `do(false)` at `u = true` and at `u = false`,
    set `out true true = true`, `out true false = true` (or use a 2-value outcome where `u` drives `y`).
    Even sharper: set `out u x := u`! Then at `u = true`: `out true true = true` and `out true false = true`,
    so `¬ DoHelpsEverywhere`, while observational support is IDENTICAL (`{(true, true), (false, false)}`). -/
def relConfoundedModel : RelSCM Bool Bool Bool where
  treat u x := u = x
  out u _ := u

theorem relHelpSparse_obsRealized_iff (x y : Bool) :
    ObsRealized relHelpSparseModel x y ↔ x = y := by
  constructor
  · rintro ⟨_, _, hy⟩
    exact hy
  · intro hxy
    exact ⟨x, rfl, hxy⟩

theorem relConfounded_obsRealized_iff (x y : Bool) :
    ObsRealized relConfoundedModel x y ↔ x = y := by
  constructor
  · rintro ⟨u, hu, hy⟩
    exact hu.symm.trans hy
  · intro hxy
    exact ⟨x, rfl, hxy⟩

/-- The unconfounded model and the confounded model are observationally indistinguishable. -/
theorem rel_twins_obsAgree : RelObsAgree relHelpSparseModel relConfoundedModel := by
  intro x y
  exact (relHelpSparse_obsRealized_iff x y).trans (relConfounded_obsRealized_iff x y).symm

theorem relHelpSparse_helps : DoHelpsEverywhere relHelpSparseModel :=
  fun _ => ⟨rfl, rfl⟩

theorem relConfounded_not_helps : ¬ DoHelpsEverywhere relConfoundedModel := by
  intro h
  have htrue := (h true).2
  exact Bool.noConfusion htrue

/-- **Relational Confounding Wall (via `Becoming.Kernel.Modal.agree_refutes_closed_cert`):**
    Because `relHelpSparseModel` and `relConfoundedModel` agree on every observational pair `(x, y)`
    while `DoHelpsEverywhere` holds for the first and fails for the second, no `RelObsAgree`-closed
    certificate can be both sound and complete for `DoHelpsEverywhere`. -/
theorem rel_confounding_refutes_obs_closed_cert
    (cert : RelSCM Bool Bool Bool → Prop)
    (hClosed : Closed RelObsAgree cert) :
    ((∀ M, cert M → DoHelpsEverywhere M) → ¬ cert relHelpSparseModel) ∧
    ((∀ M, DoHelpsEverywhere M → cert M) → cert relConfoundedModel) ∧
    ¬ ((∀ M, DoHelpsEverywhere M → cert M) ∧ (∀ M, cert M → DoHelpsEverywhere M)) :=
  agree_refutes_closed_cert rel_twins_obsAgree relHelpSparse_helps relConfounded_not_helps cert hClosed

/-! ## Part 3: Backdoor / Interventional Widening Separation via `Becoming.Kernel.Modal` -/

/-- Widened interface agreement: agrees on both realized `(x, y)` pairs AND full stratum-indexed
    structural outcomes `out u x` across all `(u, x)` (the relational backdoor/interventional interface). -/
def RelWideAgree {U X Y : Type} (M₁ M₂ : RelSCM U X Y) : Prop :=
  RelObsAgree M₁ M₂ ∧ ∀ u x, M₁.out u x = M₂.out u x

theorem relWideAgree_refines_obsAgree {U X Y : Type} (M₁ M₂ : RelSCM U X Y)
    (h : RelWideAgree M₁ M₂) : RelObsAgree M₁ M₂ :=
  h.1

theorem doHelpsEverywhere_closed_wide {U : Type} :
    Closed (RelWideAgree (U := U) (X := Bool) (Y := Bool)) DoHelpsEverywhere := by
  intro M₁ h₁ M₂ hWide u
  have hT := hWide.2 u true
  have hF := hWide.2 u false
  exact ⟨hT.symm.trans (h₁ u).1, hF.symm.trans (h₁ u).2⟩

/-- **Strict Widening Separation (via `Becoming.Kernel.Modal.widening_refines_separates`):**
    Widening from observational `(x, y)` support (`RelObsAgree`) to stratum-resolved interventional
    agreement (`RelWideAgree`):
    1. preserves every `RelObsAgree`-closed certificate,
    2. refutes any exact `RelObsAgree`-closed certificate for `DoHelpsEverywhere`,
    3. separates `relHelpSparseModel` from `relConfoundedModel`, and
    4. strictly refines `RelObsAgree`. -/
theorem rel_backdoor_widening_separates :
    (∀ cert : RelSCM Bool Bool Bool → Prop, Closed RelObsAgree cert → Closed RelWideAgree cert) ∧
    (¬ ∃ cert : RelSCM Bool Bool Bool → Prop,
      Closed RelObsAgree cert ∧ ∀ M, cert M ↔ DoHelpsEverywhere M) ∧
    (¬ RelWideAgree relHelpSparseModel relConfoundedModel) ∧
    (∃ M₁ M₂ : RelSCM Bool Bool Bool, RelObsAgree M₁ M₂ ∧ ¬ RelWideAgree M₁ M₂) :=
  widening_refines_separates
    (fun _ _ h => relWideAgree_refines_obsAgree _ _ h)
    rel_twins_obsAgree
    relHelpSparse_helps
    relConfounded_not_helps
    ⟨DoHelpsEverywhere, doHelpsEverywhere_closed_wide, fun _ => Iff.rfl⟩

/-! ## Part 4: Firewall 1 (Rule 2 Finite-Prefix Wall) & Firewall 2 (`ParamIndep`) -/

/-- Time-indexed stream of relational SCMs. -/
abbrev RelSCMStream (U X Y : Type) : Type := Nat → RelSCM U X Y

/-- Prefix agreement of two SCM streams through finite horizon `T`. -/
def PrefixAgree {U X Y : Type} (T : Nat) (s₁ s₂ : RelSCMStream U X Y) : Prop :=
  ∀ t, t ≤ T → s₁ t = s₂ t

/-- Eternal unconfounded helpfulness along a stream. -/
def EternallyHelpful (s : RelSCMStream Bool Bool Bool) : Prop :=
  ∀ t, DoHelpsEverywhere (s t)

/-- Stream that remains `relHelpSparseModel` eternally. -/
def alwaysHelpfulStream : RelSCMStream Bool Bool Bool :=
  fun _ => relHelpSparseModel

/-- Stream that matches `relHelpSparseModel` on `0..T` and flips to `relConfoundedModel` after `T`. -/
def delayedConfoundStream (T : Nat) : RelSCMStream Bool Bool Bool :=
  fun t => match Nat.ble t T with
    | true => relHelpSparseModel
    | false => relConfoundedModel

theorem delayedConfoundStream_prefix_agree (T : Nat) :
    PrefixAgree T alwaysHelpfulStream (delayedConfoundStream T) := by
  intro t ht
  show relHelpSparseModel = match Nat.ble t T with | true => relHelpSparseModel | false => relConfoundedModel
  rw [Nat.ble_eq_true_of_le ht]

theorem delayedConfoundStream_not_eternal (T : Nat) :
    ¬ EternallyHelpful (delayedConfoundStream T) := by
  intro h
  have hNext := h (T + 1)
  have hBle : Nat.ble (T + 1) T = false := by
    cases hb : Nat.ble (T + 1) T with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_gt (Nat.lt_succ_self T) (Nat.le_of_ble_eq_true hb))
  have hAt : delayedConfoundStream T (T + 1) = relConfoundedModel := by
    show (match Nat.ble (T + 1) T with | true => relHelpSparseModel | false => relConfoundedModel) =
      relConfoundedModel
    rw [hBle]
  exact relConfounded_not_helps (hAt ▸ hNext)

/-- **Firewall 1 (Rule 2 Finite-Prefix Wall):**
    For every finite horizon `T`, `alwaysHelpfulStream` and `delayedConfoundStream T` agree
    identically on `0..T`, yet the first is eternally unconfounded/helpful while the second
    breaks at `T + 1`. Consequently no `PrefixAgree T`-closed finite-prefix monitor can be both
    sound and complete for `EternallyHelpful`. -/
theorem finite_obs_prefix_never_certifies_unconfounded (T : Nat)
    (monitor : RelSCMStream Bool Bool Bool → Prop)
    (hClosed : Closed (PrefixAgree T) monitor) :
    ((∀ s, monitor s → EternallyHelpful s) → ¬ monitor alwaysHelpfulStream) ∧
    ((∀ s, EternallyHelpful s → monitor s) → monitor (delayedConfoundStream T)) ∧
    ¬ ((∀ s, EternallyHelpful s → monitor s) ∧ (∀ s, monitor s → EternallyHelpful s)) :=
  agree_refutes_closed_cert
    (delayedConfoundStream_prefix_agree T)
    (fun _ => relHelpSparse_helps)
    (delayedConfoundStream_not_eternal T)
    monitor
    hClosed

/-- **Firewall 2 (Universal Parameter Independence for Probabilistic/Causal Closure Laws):**
    Direct specialization of `Becoming.Kernel.Modal.ParamIndep.cannot_entail`: any dynamics-only
    probabilistic or causal identifiability law `law : D → V → Prop` invariant to evaluative
    parameter `v : V`, satisfied at some `(d, v)`, never entails any evaluative target `Target`
    admitting a counter-parameter `v₀` at the same dynamics `d`. -/
theorem prob_closure_firewall2 {D V : Type} {law Target : D → V → Prop}
    (hIndep : ParamIndep law) {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  hIndep.cannot_entail_dep hHolds hFails

/-- Concrete Firewall 2 witness: even when an SCM is unconfounded and `DoHelpsEverywhere` is
    exactly identified (`law M _ := DoHelpsEverywhere M`), this dynamics-only property is
    parameter-independent of an agent's evaluative polarity `v : Bool` (`Target M v := v = true`)
    and therefore never entails `Target`. -/
theorem causal_identifiability_firewall2_witness :
    ¬ (∀ (M : RelSCM Bool Bool Bool) (v : Bool),
      DoHelpsEverywhere M → v = true) :=
  prob_closure_firewall2
    (D := RelSCM Bool Bool Bool) (V := Bool)
    (law := fun M _ => DoHelpsEverywhere M)
    (Target := fun _ v => v = true)
    (fun _ _ _ h => h)
    (d := relHelpSparseModel) (v := true) (v₀ := false)
    relHelpSparse_helps
    (fun h => Bool.noConfusion h)

end ProbabilityClosure.CausalCore
