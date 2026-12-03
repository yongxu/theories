import ProjectionAudit.Core
import ProjectionAudit.SeamAndTurn
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall

/-!
# ProjectionAudit.TwoProjections — `π_model` vs `π_lang`, Firewall 1 & 3-Way Situationality Taxonomy

Row `PRC3` (3 December 2026). Strictly `0`-axiom (`[]`), `Init`-only formalization uniting
the two projections (`World —π_model→ Full —π_lang→ Verbal`) with both architectural firewalls
and Core Kernel I (`Becoming.Kernel.{Modal,Enriched,Diagonal}`, `Becoming.FinitePrefixFirewall`):

1. **Two-Projection Failure Attribution Dichotomy (`two_projection_attribution_dichotomy`):**
   Given a sound formal benchmark (`∀ x, ModelPrem x → ModelHolds x`) and an observed real failure
   `¬ RealHolds ω`, constructively splits into:
   - **Case A (premise mismatch):** `¬ ModelPrem (π_model ω)` — the premise fails; verbal loss is implicated only when the failed premise was hidden;
   - **Case B (`Ker(π_model)` Firewall 1 Empirical Defeat):** `ModelPrem (π_model ω) ∧ ModelHolds (π_model ω) ∧ ¬ RealHolds ω` —
     every formal premise holds yet reality fails, refuting this forward model-to-world prediction.
2. **Model-Collapse Ceiling (`model_fiber_split_refutes_every_verbal_refinement`):**
   When `π_model` itself collapses two real worlds `ω₁, ω₂` with opposite outcomes, NO verbal
   refinement of any fineness inside `Full` can achieve soundness and completeness for `RealHolds`.
3. **Firewall 1 Non-Certification (`finite_audit_never_certifies_global_invariance`) & Lawvere Incompleteness:**
   Passing any sound finite-horizon audit monitor never certifies global verbal invariance
   (routed through `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`), and no
   self-indexed verbal catalog captures every dynamic distinction (`Becoming.Kernel.Diagonal.claims_incomplete`).
4. **Type II Crossed-Context Situationality (`crossed_contexts_force_scalar_verbal_situational`) &
   Type III Firewall-2 Evaluative Turn Smuggling (`evaluative_turn_smuggling_refuted`):**
   Routed directly through `Becoming.Kernel.Enriched.total_refutes_crossed_relations` and
   `Becoming.Kernel.Modal.ParamIndep.cannot_entail`.
-/

namespace ProjectionAudit

open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall

universe u v w z

/-! ## 1. Two-Projection Decomposition (`π_model : World → Full` vs `π_lang : Full → Verbal`) -/

/-- **Two-Projection Failure Attribution Dichotomy (`two_projection_attribution_dichotomy`, `0` axioms):**
When a formal theorem is sound (`∀ x, ModelPrem x → ModelHolds x`), `ModelPrem (π_model ω)` is
decidable, and real situation `ω` fails (`¬ RealHolds ω`), the failure is constructively attributed
either to (left) **a formal premise mismatch** (`¬ ModelPrem (π_model ω)`), or to (right) **`Ker(π_model)` Firewall 1 empirical
model defeat** (all formal premises and `ModelHolds` hold at `π_model ω`, refuting
`∀ w, ModelHolds (π_model w) → RealHolds w`). -/
theorem two_projection_attribution_dichotomy {World : Type u} {Full : Type v}
    (π_model : World → Full)
    (ModelPrem ModelHolds : Full → Prop)
    (RealHolds : World → Prop)
    (hSound : ∀ x, ModelPrem x → ModelHolds x)
    (ω : World) (hFail : ¬ RealHolds ω)
    (decPrem : Decidable (ModelPrem (π_model ω))) :
    (¬ ModelPrem (π_model ω)) ∨
    (ModelPrem (π_model ω) ∧ ModelHolds (π_model ω) ∧ ¬ RealHolds ω ∧
      ¬ (∀ w, ModelHolds (π_model w) → RealHolds w)) :=
  match decPrem with
  | isFalse hNotPrem => .inl hNotPrem
  | isTrue hPrem =>
    have hModel : ModelHolds (π_model ω) := hSound (π_model ω) hPrem
    .inr ⟨hPrem, hModel, hFail, fun hCorr => hFail (hCorr ω hModel)⟩

/-- **Model-Collapse Ceiling (`model_fiber_split_refutes_every_verbal_refinement`, `0` axioms):**
If `π_model : World → Full` merges two real situations `ω₁, ω₂` with opposite real outcomes
(`RealHolds ω₁ ∧ ¬ RealHolds ω₂`), then for EVERY language projection `π_lang : Full → Verbal`
and EVERY verbal rule `cert : Verbal → Prop`, `cert (π_lang (π_model ·))` cannot be both sound and
complete for `RealHolds`. No verbal elaboration inside `Full` can repair a broken `π_model`. -/
theorem model_fiber_split_refutes_every_verbal_refinement
    {World : Type u} {Full : Type v} {Verbal : Type w}
    (π_model : World → Full) (π_lang : Full → Verbal)
    (RealHolds : World → Prop)
    {ω₁ ω₂ : World} (hModelEq : π_model ω₁ = π_model ω₂)
    (hYes : RealHolds ω₁) (hNo : ¬ RealHolds ω₂)
    (cert : Verbal → Prop) :
    ((∀ w, cert (π_lang (π_model w)) → RealHolds w) → ¬ cert (π_lang (π_model ω₁))) ∧
    ((∀ w, RealHolds w → cert (π_lang (π_model w))) → cert (π_lang (π_model ω₂))) ∧
    ¬ ((∀ w, RealHolds w → cert (π_lang (π_model w))) ∧
       (∀ w, cert (π_lang (π_model w)) → RealHolds w)) :=
  agree_refutes_closed_cert
    (Agree := fun a b => π_model a = π_model b)
    (PropU := RealHolds)
    hModelEq hYes hNo
    (fun w => cert (π_lang (π_model w)))
    (fun _ hx _ hEq => Eq.subst (motive := fun x => cert (π_lang x)) hEq hx)

/-! ## 2. Firewall 1 Non-Certification & Lawvere Catalog Incompleteness -/

/-- **Firewall 1 Finite-Audit Non-Certification (`finite_audit_never_certifies_global_invariance`, `0` axioms):**
Direct specialization of `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`:
any sound finite-horizon audit monitor `refutes : Prefix → Bool` (never falsely flagging a globally
invariant stream) must pass (`= false`) an adversarial stream `sBad` that shares the finite audit
prefix `0..T` with an invariant stream `sGood`, even when `sBad` splits the verbal fiber later. -/
theorem finite_audit_never_certifies_global_invariance
    {Stream : Type u} {Prefix : Type v}
    (prefixOf : Nat → Stream → Prefix) (T : Nat)
    {GlobalInv : Stream → Prop}
    {sGood sBad : Stream}
    (hPrefixEq : prefixOf T sGood = prefixOf T sBad)
    (hGood : GlobalInv sGood)
    (hBad : ¬ GlobalInv sBad)
    (refutes : Prefix → Bool)
    (hSound : ∀ s, GlobalInv s → refutes (prefixOf T s) = false) :
    refutes (prefixOf T sBad) = false ∧ ¬ GlobalInv sBad :=
  ⟨sound_prefix_monitor_passes_bad prefixOf T hPrefixEq hGood refutes hSound, hBad⟩

/-- **Lawvere Verbal Catalog Incompleteness (`verbal_catalog_diagonal_unsaid`, `0` axioms):**
Direct call to `Becoming.Kernel.Diagonal.claims_incomplete`: no self-indexed verbal catalog
`ψ : A → A → Prop` expresses every dynamic predicate on `A`; its diagonal `fun x => ¬ ψ x x`
always escapes the catalog (`Becoming.Kernel.Diagonal.claims_gap`). -/
theorem verbal_catalog_diagonal_unsaid {A : Type u} (ψ : A → A → Prop) :
    (¬ ∀ g : A → Prop, Says Iff ψ g) ∧ (¬ Says Iff ψ (fun x => ¬ ψ x x)) :=
  ⟨claims_incomplete ψ, claims_gap ψ⟩

/-! ## 3. Type II Crossed-Context & Type III Firewall-2 Situationality -/

/-- **Type II Crossed-Context Situationality (`crossed_contexts_force_scalar_verbal_situational`, `0` axioms):**
Direct call to `Becoming.Kernel.Enriched.total_refutes_crossed_relations`: whenever two contexts
`c, d` cross on dynamic options `a, b` (`live c a`, `¬ live c b`, `live d b`, `¬ live d a`), no
verbal summary inducing a total ranking `le` ("A is better than B" without context indexing)
preserves viability uniformly across contexts. -/
theorem crossed_contexts_force_scalar_verbal_situational {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ SafeOrder live le :=
  total_refutes_crossed_relations live le hTotal hCA hCnB hDB hDnA

/-- **Type III Firewall-2 Evaluative Turn Smuggling (`evaluative_turn_smuggling_refuted`, `0` axioms):**
Direct call to `Becoming.Kernel.Modal.Closed.cannot_entail` via `paramIndep_iff_closed`:
when a dynamic law `law : D → V → Prop` does not read the evaluative parameter `v : V`
(`ParamIndep law`), holds at `(d, v)`, and an evaluative target `Target : D → V → Prop` fails at a
rival parameter `v₀` on the same dynamics `d`, NO verbal reasoning turn deriving `Target` from
`law` alone can be universally valid (`¬ ∀ d' v', law d' v' → Target d' v'`). -/
theorem evaluative_turn_smuggling_refuted {D : Type u} {V : Type v}
    {law : D → V → Prop} (hInd : ParamIndep law)
    {Target : D → V → Prop} {d : D} {v v₀ : V}
    (hLaw : law d v) (hRivalFails : ¬ Target d v₀) :
    (law d v₀ ∧ ¬ Target d v₀) ∧ ¬ (∀ d' v', law d' v' → Target d' v') :=
  have hClosed : Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2) :=
    (paramIndep_iff_closed law).mp hInd
  have hCannot : ¬ ∀ p : D × V, law p.1 p.2 → Target p.1 p.2 :=
    hClosed.cannot_entail (u := (d, v)) (u₀ := (d, v₀)) hLaw rfl hRivalFails
  ⟨⟨hInd d v v₀ hLaw, hRivalFails⟩, fun hEntails => hCannot fun p hp => hEntails p.1 p.2 hp⟩

end ProjectionAudit
