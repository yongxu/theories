import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall

/-!
# Becoming Core Proved Solution (`Solution.lean`)

Proves every theorem of `Challenge.lean` directly from `Becoming.*` with zero placeholders and zero axioms.
-/

namespace BecomingPalomar

open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched
open Becoming.Kernel.Diagonal

/-! ## P1 — Quotient Blindness, Coarse-Graining, & Exact Summaries -/

theorem p1_fiberSplit_refutes_closed_cert {S₁ : Type u} {S₂ : Type v}
    {proj : S₁ → S₂} {P : S₁ → Prop} (hSplit : FiberSplit proj P)
    (cert : S₁ → Prop) (hClosed : Closed (fun x y => proj x = proj y) cert) :
    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) :=
  fiberSplit_refutes_closed_cert hSplit cert hClosed

theorem p1_fiberSplit_map_coarsen {S₁ : Type u} {Q₁ : Type v} {Q₂ : Type w}
    {q₁ : S₁ → Q₁} {q₂ : S₁ → Q₂} {P : S₁ → Prop}
    (hFactor : ∀ s t, q₁ s = q₁ t → q₂ s = q₂ t) (hSplit : FiberSplit q₁ P) :
    FiberSplit q₂ P :=
  fiberSplit_map_coarsen hFactor hSplit

theorem p1_exactSummary_iff_fibers {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t :=
  exactSummary_iff_fibers live q

/-! ## P2 — `Modal.Gfp` Viability, Dissipative Balance, & Absorbing Radius Transfer -/

theorem p2_gfp_step_viability {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    Gfp (guardBoxOp (procStepRel P) guard) s ↔ ∀ t, (∃ as, Trace P s as t) → guard t :=
  gfp_step_viability P guard s

theorem p2_cyclic_scale_pair_dissipative_invariant {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    {X₁ : Type v₁} {U₁ : Type w₁} {Y₁ : Type z₁}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : V)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      M.le (M.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
        (M.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) :
    Closed ((coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
      (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R) ∧
    (∀ x₁ x₂, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Gfp (guardBoxOp ((coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
            (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Trace ((coupledScalePair hI D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
      M.le (M.add (D₁.storage x₁') (D₂.storage x₂')) R) :=
  cyclic_scale_pair_dissipative_invariant hI hCancel D₁ D₂ Allowed R hCyclicNeutral

theorem p2_absorbing_radius_transfer {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {guardS : S → Prop} {guardQ : Q → Prop}
    (hGuardTransfer : ∀ s q, guardQ q → sim.near s q radius → guardS s)
    {s : S} {q : Q} {r₀ : V}
    (hq : Gfp (guardBoxOp (procStepRel R) guardQ) q)
    (hNear : sim.near s q r₀) (hr₀ : M.le r₀ radius) :
    Gfp (guardBoxOp (procStepRel P) guardS) s ∧
    (∀ s', (∃ as, Trace P s as s') → guardS s') :=
  sim.absorbing_radius_transfer hAbsorb hGuardTransfer hq hNear hr₀

/-! ## P3 — Anti-Scalarity & Crossed-Context Collapse -/

theorem p3_total_refutes_crossed_relations {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop) (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) :=
  total_refutes_crossed_relations live le hTotal hCA hCnB hDB hDnA

theorem p3_monotone_scalar_collapse {α : Type u} {V : Type v}
    (P : TotalPreorder V) (Viab : α → α → Prop)
    {a b : α} (hComp : Viab a b) (hCloneA : ¬ Viab a a) (hCloneB : ¬ Viab b b)
    (J : α → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y)) :=
  monotone_scalar_collapse P Viab hComp hCloneA hCloneB J Cert hUp

/-! ## P4 — Lawvere Diagonal Unsaid & Open Unfolding -/

theorem p4_gap_unsaid {A : Type u} {B : Type v}
    {same : B → B → Prop} {f : B → B} (moves : Moves same f) (ψ : A → A → B) :
    ¬ Says same ψ (gap f ψ) :=
  gap_unsaid moves ψ

theorem p4_unfolds_never_returns {A : Type u} {B : Type v}
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Unfolds same f φ) (moves : Moves same f) (n k : Nat) :
    ¬ ∀ g, Says same (φ (n + 1 + k)) g → Says same (φ n) g :=
  U.never_returns moves n k

/-! ## Dual Non-Entailment Firewalls (`验 ⊭` & `独 ⊭`) -/

theorem firewall_verify_sound_prefix_monitor_passes_bad {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {TailProp : Tr → Prop} {tGood tBad : Tr}
    (hAgree : prefixOf T tGood = prefixOf T tBad) (hYes : TailProp tGood)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) :
    refutes (prefixOf T tBad) = false :=
  Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    prefixOf T hAgree hYes refutes hSound

theorem firewall_verify_agree_refutes_exact_classifier {U : Type u}
    {Agree : U → U → Prop} {TailProp : U → Prop} {u₁ u₂ : U}
    (hAgree : Agree u₁ u₂) (hYes : TailProp u₁) (hNo : ¬ TailProp u₂)
    (cert : U → Prop) (hClosed : Closed Agree cert) :
    ((∀ u, cert u → TailProp u) → ¬ cert u₁) ∧
    ((∀ u, TailProp u → cert u) → cert u₂) ∧
    ¬ ((∀ u, TailProp u → cert u) ∧ (∀ u, cert u → TailProp u)) :=
  Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    hAgree hYes hNo cert hClosed

theorem firewall_param_indep_cannot_entail {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop} {d : D} {v : V} (holds : law d v)
    {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  ind.cannot_entail holds fails

theorem firewall_param_indep_cannot_entail_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : D → V → Prop} {d : D} {v : V} (holds : law d v)
    {v₀ : V} (fails : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  ind.cannot_entail_dep holds fails

end BecomingPalomar
