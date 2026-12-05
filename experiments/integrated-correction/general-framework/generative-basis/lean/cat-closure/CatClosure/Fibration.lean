import Becoming.Kernel.Modal

/-!
# CatClosure.Fibration — Indexed Context Pullback & Polymorphic Fiber Operators (`FPC4` Piece 1)

Pure `0`-axiom (`[]`), `Init`-only minimal categorical fibration skeleton depending ONLY on
`Becoming.Kernel.Modal` (aligned with `LR1` Core Kernel I slimming; zero Mathlib, zero `propext`,
zero `Classical.choice`, zero `Quot.sound`, zero `funext`).

Unifies four recurring pullback / fiber-factorization patterns across the repository under two
compact structures:
1. **`IndexedContext` & `ContextPullback`:** contravariant state reindexing (`projState : S₂ → S₁`)
   paired with covariant context embedding (`embedCtx : C₁ → C₂`), fiber-refining observation square
   (`obs_refines`), and Cartesian predicate pullback (`ctx_faithful`).
   - Strict category laws (`id`, `comp`, `comp_id_left`, `comp_id_right`, `comp_assoc`) pointwise
     with zero `funext`.
   - Exact factorization biconditional (`exactSummary_iff_fibers`, `exactSummary_iff_closed_fibers`)
     routed directly through `Becoming.Kernel.Modal`.
   - Pullback preservation of `ExactSummary` (`preserves_exactSummary`) and exact sealing wall
     (`sealing_propagates_split`), absorbing `OpenOntology.Core` and `Becoming.OplaxHistory`.
2. **`FiberOperator` (Polymorphic Cross-Domain Interface for `FPC1`):**
   Fiber-respecting operators between indexed contexts, proving data-processing monotonicity of
   fiber indistinguishability (`fiber_dpi_comp`) and post-processing impossibility
   (`postprocess_cannot_heal_fiberSplit`).
3. **`IndexedObligation` & `ObligationPullback`:**
   Polymorphic contravariant state pullback + covariant index embedding preserving guards,
   monotone floors, and antitone reserves—compressing `OpenOntology.AnchorPullback` and
   `OpenConcern.ConcernPullback` into one compositional sandwich theorem (`comp`, `sandwich`).
4. **Sharp Walls & Firewall 2:**
   - Unanchored pullback counterexample (`unanchored_pullback_wall`) proving necessity of
     `guard_pullback` / `ctx_faithful`.
   - Firewall 2 (`fibration_paramIndep_wall`): no dynamics-only fibration invariant entails an
     uncoupled evaluative target (`Kernel.Modal.ParamIndep.cannot_entail`).
-/

namespace CatClosure.Fibration

open Becoming.Kernel.Modal

universe u v w u' v' w'

/-! ## 1. Indexed Contexts and Cartesian Context Pullbacks -/

set_option genInjectivity false in
/-- An indexed context system: state carrier, observable projection, context index, and
context-indexed predicate family `pred : Ctx → State → Prop`. -/
structure IndexedContext : Type (max (u + 1) (v + 1)) where
  State : Type u
  Obs : Type u
  Ctx : Type v
  proj : State → Obs
  pred : Ctx → State → Prop

/-- Fiber equality relation induced by `I.proj`. -/
def IndexedContext.FiberEq (I : IndexedContext.{u, v}) (s t : I.State) : Prop :=
  I.proj s = I.proj t

/-- A fiber split in `I` at context `c`: two states merged by `I.proj` yet separated by `I.pred c`. -/
def IndexedContext.HasFiberSplit (I : IndexedContext.{u, v}) (c : I.Ctx) : Prop :=
  ∃ s t : I.State, I.proj s = I.proj t ∧ I.pred c s ∧ ¬ I.pred c t

/-- Exact summary on `I`: directly calls `Becoming.Kernel.Modal.ExactSummary`. -/
def IndexedContext.IsExact (I : IndexedContext.{u, v}) : Prop :=
  ExactSummary I.pred I.proj

/-- **Fibration Descent Biconditional (`IndexedContext.isExact_iff_fibers`):**
An indexed context admits a context-indexed decoder through `I.proj` iff `I.proj`-fibers preserve
`ContextEq I.pred` (direct call of `Becoming.Kernel.Modal.exactSummary_iff_fibers`). -/
theorem IndexedContext.isExact_iff_fibers (I : IndexedContext.{u, v}) :
    I.IsExact ↔ ∀ s t : I.State, I.proj s = I.proj t → ContextEq I.pred s t :=
  exactSummary_iff_fibers I.pred I.proj

/-- Modal-closure form of fibration descent (`Becoming.Kernel.Modal.exactSummary_iff_closed_fibers`). -/
theorem IndexedContext.isExact_iff_closed_fibers (I : IndexedContext.{u, v}) :
    I.IsExact ↔ ∀ c : I.Ctx, Closed I.FiberEq (I.pred c) :=
  exactSummary_iff_closed_fibers I.pred I.proj

/-- Any fiber split refutes `I.IsExact` and every `I.FiberEq`-closed certificate for `I.pred c`. -/
theorem IndexedContext.split_refutes_exact {I : IndexedContext.{u, v}} {c : I.Ctx}
    (hSplit : I.HasFiberSplit c) :
    ¬ I.IsExact ∧
    (∀ cert : I.State → Prop, Closed I.FiberEq cert →
      ¬ ((∀ s, I.pred c s → cert s) ∧ (∀ s, cert s → I.pred c s))) := by
  obtain ⟨s, t, hEq, hs, hnt⟩ := hSplit
  refine ⟨fun hEx => hnt (((I.isExact_iff_fibers).mp hEx s t hEq c).mp hs),
    fun cert hCl => (agree_refutes_closed_cert (Agree := I.FiberEq) hEq hs hnt cert hCl).2.2⟩

/-- Contravariant reindexing of a predicate along `f : S₂ → S₁`. -/
def reindexPred {S₁ : Type u} {S₂ : Type u'} (f : S₂ → S₁) (P : S₁ → Prop) : S₂ → Prop :=
  fun s₂ => P (f s₂)

/-- Contravariant reindexing of a binary relation along `f : S₂ → S₁`. -/
def reindexRel {S₁ : Type u} {S₂ : Type u'} (f : S₂ → S₁) (R : S₁ → S₁ → Prop) :
    S₂ → S₂ → Prop :=
  fun s₂ t₂ => R (f s₂) (f t₂)

/-- Pullback functor preserves `Modal.Closed`. -/
theorem pullback_closed {S₁ : Type u} {S₂ : Type u'} (f : S₂ → S₁)
    {R : S₁ → S₁ → Prop} {P : S₁ → Prop} (hCl : Closed R P) :
    Closed (reindexRel f R) (reindexPred f P) :=
  fun x hx y hxy => hCl (f x) hx (f y) hxy

set_option genInjectivity false in
/-- **Cartesian Context Pullback (`ContextPullback I₁ I₂`):**
Contravariant state projection `projState : I₂.State → I₁.State` paired with covariant context
embedding `embedCtx : I₁.Ctx → I₂.Ctx`, fiber refinement `obs_refines`, and Cartesian predicate
pullback `ctx_faithful`. -/
structure ContextPullback (I₁ : IndexedContext.{u, v}) (I₂ : IndexedContext.{u', v'}) :
    Type (max u v u' v') where
  projState : I₂.State → I₁.State
  embedCtx : I₁.Ctx → I₂.Ctx
  obs_refines : ∀ s₂ t₂, I₂.proj s₂ = I₂.proj t₂ → I₁.proj (projState s₂) = I₁.proj (projState t₂)
  ctx_faithful : ∀ c₁ s₂, I₂.pred (embedCtx c₁) s₂ ↔ I₁.pred c₁ (projState s₂)

/-- Identity context pullback. -/
def ContextPullback.id (I : IndexedContext.{u, v}) : ContextPullback I I where
  projState s := s
  embedCtx c := c
  obs_refines _ _ h := h
  ctx_faithful _ _ := Iff.rfl

/-- Sequential composition of Cartesian context pullbacks. -/
def ContextPullback.comp {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    {I₃ : IndexedContext.{w, w'}}
    (p₁₂ : ContextPullback I₁ I₂) (p₂₃ : ContextPullback I₂ I₃) : ContextPullback I₁ I₃ where
  projState s₃ := p₁₂.projState (p₂₃.projState s₃)
  embedCtx c₁ := p₂₃.embedCtx (p₁₂.embedCtx c₁)
  obs_refines s₃ t₃ h := p₁₂.obs_refines _ _ (p₂₃.obs_refines s₃ t₃ h)
  ctx_faithful c₁ s₃ :=
    (p₂₃.ctx_faithful (p₁₂.embedCtx c₁) s₃).trans (p₁₂.ctx_faithful c₁ (p₂₃.projState s₃))

/-- Pointwise equivalence of context pullbacks (avoids `funext`). -/
def ContextPullback.PointwiseEq {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    (p q : ContextPullback I₁ I₂) : Prop :=
  (∀ s₂, p.projState s₂ = q.projState s₂) ∧ (∀ c₁, p.embedCtx c₁ = q.embedCtx c₁)

/-- Left unit law for `ContextPullback.comp`. -/
theorem ContextPullback.comp_id_left {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    (p : ContextPullback I₁ I₂) :
    ContextPullback.PointwiseEq (ContextPullback.comp (ContextPullback.id I₁) p) p :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Right unit law for `ContextPullback.comp`. -/
theorem ContextPullback.comp_id_right {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    (p : ContextPullback I₁ I₂) :
    ContextPullback.PointwiseEq (ContextPullback.comp p (ContextPullback.id I₂)) p :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Strict associativity law for `ContextPullback.comp`. -/
theorem ContextPullback.comp_assoc {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    {I₃ : IndexedContext.{w, w'}} {I₄ : IndexedContext.{u, v}}
    (p₁₂ : ContextPullback I₁ I₂) (p₂₃ : ContextPullback I₂ I₃) (p₃₄ : ContextPullback I₃ I₄) :
    ContextPullback.PointwiseEq
      (ContextPullback.comp (ContextPullback.comp p₁₂ p₂₃) p₃₄)
      (ContextPullback.comp p₁₂ (ContextPullback.comp p₂₃ p₃₄)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Pullback Preservation of `ExactSummary` (`ContextPullback.preserves_exactSummary`):**
Any Cartesian context pullback `p : ContextPullback I₁ I₂` transports `I₁.IsExact` to exactness
over all embedded contexts `fun c₁ s₂ => I₂.pred (p.embedCtx c₁) s₂`. -/
theorem ContextPullback.preserves_exactSummary
    {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    (p : ContextPullback I₁ I₂) (hExact : I₁.IsExact) :
    ExactSummary (fun c₁ s₂ => I₂.pred (p.embedCtx c₁) s₂) I₂.proj := by
  refine (exactSummary_iff_fibers (fun c₁ s₂ => I₂.pred (p.embedCtx c₁) s₂) I₂.proj).mpr ?_
  intro s₂ t₂ hObs₂ c₁
  have hObs₁ : I₁.proj (p.projState s₂) = I₁.proj (p.projState t₂) := p.obs_refines s₂ t₂ hObs₂
  have hEq₁ := (I₁.isExact_iff_fibers).mp hExact _ _ hObs₁ c₁
  exact (p.ctx_faithful c₁ s₂).trans (hEq₁.trans (p.ctx_faithful c₁ t₂).symm)

/-- Sealing predicate on a context pullback: `I₂.proj` adds no distinction finer than `I₁.proj ∘ projState`. -/
def ContextPullback.IsSealing {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    (p : ContextPullback I₁ I₂) : Prop :=
  ∀ s₂ t₂, I₁.proj (p.projState s₂) = I₁.proj (p.projState t₂) → I₂.proj s₂ = I₂.proj t₂

/-- **Sealing Pullback Wall (`ContextPullback.sealing_propagates_split`):**
A sealing context pullback propagates any realized legacy fiber split into `I₂`, refuting
`I₂.IsExact` and every `I₂.FiberEq`-closed certificate on `p.embedCtx c₁`. -/
theorem ContextPullback.sealing_propagates_split
    {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    (p : ContextPullback I₁ I₂) (hSeal : p.IsSealing)
    {c₁ : I₁.Ctx} {s₂ t₂ : I₂.State}
    (hLegacyObs : I₁.proj (p.projState s₂) = I₁.proj (p.projState t₂))
    (hs : I₁.pred c₁ (p.projState s₂)) (hnt : ¬ I₁.pred c₁ (p.projState t₂)) :
    I₂.proj s₂ = I₂.proj t₂ ∧
    I₂.pred (p.embedCtx c₁) s₂ ∧
    ¬ I₂.pred (p.embedCtx c₁) t₂ ∧
    I₂.HasFiberSplit (p.embedCtx c₁) ∧
    ¬ I₂.IsExact ∧
    (∀ cert : I₂.State → Prop, Closed I₂.FiberEq cert →
      ¬ ((∀ u, I₂.pred (p.embedCtx c₁) u → cert u) ∧
         (∀ u, cert u → I₂.pred (p.embedCtx c₁) u))) := by
  have hObs₂ : I₂.proj s₂ = I₂.proj t₂ := hSeal s₂ t₂ hLegacyObs
  have hs₂ : I₂.pred (p.embedCtx c₁) s₂ := (p.ctx_faithful c₁ s₂).mpr hs
  have hnt₂ : ¬ I₂.pred (p.embedCtx c₁) t₂ := fun ht => hnt ((p.ctx_faithful c₁ t₂).mp ht)
  have hSplit : I₂.HasFiberSplit (p.embedCtx c₁) := ⟨s₂, t₂, hObs₂, hs₂, hnt₂⟩
  have hRef := I₂.split_refutes_exact hSplit
  exact ⟨hObs₂, hs₂, hnt₂, hSplit, hRef.1, hRef.2⟩

/-! ## 2. Polymorphic Cross-Domain Fiber Operators (Shared `FPC1` Interface) -/

set_option genInjectivity false in
/-- **Polymorphic Fiber-Respecting Operator (`FiberOperator I₁ I₂`):**
Cross-domain structural interface (for `FPC1` information-theoretic channels, coarsenings, and
summary encoders): maps states `I₁.State → I₂.State` while preserving fiber indistinguishability. -/
structure FiberOperator (I₁ : IndexedContext.{u, v}) (I₂ : IndexedContext.{u', v'}) :
    Type (max u u') where
  mapState : I₁.State → I₂.State
  respects_fiber : ∀ s t : I₁.State, I₁.FiberEq s t → I₂.FiberEq (mapState s) (mapState t)

/-- Identity fiber operator. -/
def FiberOperator.id (I : IndexedContext.{u, v}) : FiberOperator I I where
  mapState s := s
  respects_fiber _ _ h := h

/-- Composition of fiber-respecting operators (Data-Processing Closure). -/
def FiberOperator.comp {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    {I₃ : IndexedContext.{w, w'}}
    (g : FiberOperator I₂ I₃) (f : FiberOperator I₁ I₂) : FiberOperator I₁ I₃ where
  mapState s := g.mapState (f.mapState s)
  respects_fiber s t h := g.respects_fiber (f.mapState s) (f.mapState t) (f.respects_fiber s t h)

/-- Post-processing an indexed context's observation along any map `g : I.Obs → Obs₂`. -/
def IndexedContext.postprocess (I : IndexedContext.{u, v}) {Obs₂ : Type u}
    (g : I.Obs → Obs₂) : IndexedContext.{u, v} where
  State := I.State
  Obs := Obs₂
  Ctx := I.Ctx
  proj s := g (I.proj s)
  pred := I.pred

/-- **Fiber Data-Processing Monotonicity (`fiber_dpi_comp`):**
Every fiber-respecting operator `f : FiberOperator I₁ I₂` pulls back `I₂.FiberEq`-closed predicates
to `I₁.FiberEq`-closed predicates; in particular, `Ker(I₁.proj) ⊆ Ker(I₂.proj ∘ f.mapState)`. -/
theorem FiberOperator.pullback_closed {I₁ : IndexedContext.{u, v}} {I₂ : IndexedContext.{u', v'}}
    (f : FiberOperator I₁ I₂) {P : I₂.State → Prop} (hCl : Closed I₂.FiberEq P) :
    Closed I₁.FiberEq (reindexPred f.mapState P) :=
  fun x hx y hxy => hCl (f.mapState x) hx (f.mapState y) (f.respects_fiber x y hxy)

/-- **Post-Processing Impossibility Wall (`postprocess_cannot_heal_fiberSplit`):**
No deterministic post-processing `g : I.Obs → Obs₂` can resolve an existing fiber split in `I`,
refuting `ExactSummary` and every post-processed closed certificate. -/
theorem postprocess_cannot_heal_fiberSplit (I : IndexedContext.{u, v}) {Obs₂ : Type u}
    (g : I.Obs → Obs₂) {c : I.Ctx} (hSplit : I.HasFiberSplit c) :
    (I.postprocess g).HasFiberSplit c ∧
    ¬ (I.postprocess g).IsExact ∧
    (∀ cert : I.State → Prop, Closed (I.postprocess g).FiberEq cert →
      ¬ ((∀ s, I.pred c s → cert s) ∧ (∀ s, cert s → I.pred c s))) := by
  obtain ⟨s, t, hEq, hs, hnt⟩ := hSplit
  have hPostSplit : (I.postprocess g).HasFiberSplit c :=
    ⟨s, t, congrArg g hEq, hs, hnt⟩
  have hRef := (I.postprocess g).split_refutes_exact hPostSplit
  exact ⟨hPostSplit, hRef.1, hRef.2⟩

/-! ## 3. Polymorphic Indexed Obligation Pullbacks (`AnchorPullback` + `ConcernPullback`) -/

set_option genInjectivity false in
/-- **Indexed Obligation Stage (`IndexedObligation`):**
Unifies `OpenOntology.OntologyStage` (with `Idx := PUnit`) and `OpenConcern.ConcernStage`
(with `Idx := C.Entity`): carries states, indices, active obligation predicate, guard, and
per-index floor/reserve accounting coupled by `guard_implies_floor`. -/
structure IndexedObligation : Type (max (u + 1) (v + 1)) where
  State : Type u
  Idx : Type v
  active : Idx → Prop
  guard : State → Prop
  floor : State → Idx → Nat
  reserve : State → Idx → Nat
  guard_implies_floor : ∀ s i, guard s → active i → floor s i ≤ reserve s i

set_option genInjectivity false in
/-- **Contravariant Obligation Pullback (`ObligationPullback O₁ O₂`):**
Unifies `OpenOntology.AnchorPullback` and `OpenConcern.ConcernPullback`: projects states backward,
embeds active indices forward without aliasing, pulls back guards, and never lowers floors. -/
structure ObligationPullback (O₁ : IndexedObligation.{u, v}) (O₂ : IndexedObligation.{u', v'}) :
    Type (max u v u' v') where
  projState : O₂.State → O₁.State
  embedIdx : O₁.Idx → O₂.Idx
  embed_inj : ∀ i j, embedIdx i = embedIdx j → i = j
  active_mono : ∀ i, O₁.active i → O₂.active (embedIdx i)
  guard_pullback : ∀ s₂, O₂.guard s₂ → O₁.guard (projState s₂)
  floor_pullback : ∀ s₂ i, O₁.floor (projState s₂) i ≤ O₂.floor s₂ (embedIdx i)

/-- Identity obligation pullback. -/
def ObligationPullback.id (O : IndexedObligation.{u, v}) : ObligationPullback O O where
  projState s := s
  embedIdx i := i
  embed_inj _ _ h := h
  active_mono _ h := h
  guard_pullback _ h := h
  floor_pullback _ _ := Nat.le_refl _

/-- Composition of contravariant obligation pullbacks. -/
def ObligationPullback.comp {O₁ : IndexedObligation.{u, v}} {O₂ : IndexedObligation.{u', v'}}
    {O₃ : IndexedObligation.{w, w'}}
    (p₁₂ : ObligationPullback O₁ O₂) (p₂₃ : ObligationPullback O₂ O₃) :
    ObligationPullback O₁ O₃ where
  projState s₃ := p₁₂.projState (p₂₃.projState s₃)
  embedIdx i₁ := p₂₃.embedIdx (p₁₂.embedIdx i₁)
  embed_inj _ _ h := p₁₂.embed_inj _ _ (p₂₃.embed_inj _ _ h)
  active_mono i₁ h := p₂₃.active_mono _ (p₁₂.active_mono i₁ h)
  guard_pullback s₃ h := p₁₂.guard_pullback _ (p₂₃.guard_pullback s₃ h)
  floor_pullback s₃ i₁ :=
    Nat.le_trans (p₁₂.floor_pullback (p₂₃.projState s₃) i₁)
      (p₂₃.floor_pullback s₃ (p₁₂.embedIdx i₁))

/-- **Unified Floor–Reserve Pullback Sandwich (`ObligationPullback.sandwich`):**
One theorem deriving guard, active index, and floor–reserve preservation for BOTH `OpenOntology`
and `OpenConcern`: `O₁.floor (projState s₂) i ≤ O₂.floor s₂ (embedIdx i) ≤ O₂.reserve s₂ (embedIdx i)`. -/
theorem ObligationPullback.sandwich {O₁ : IndexedObligation.{u, v}} {O₂ : IndexedObligation.{u', v'}}
    (p : ObligationPullback O₁ O₂) {s₂ : O₂.State} (hG₂ : O₂.guard s₂)
    {i : O₁.Idx} (hAct : O₁.active i) :
    O₁.guard (p.projState s₂) ∧
    O₂.active (p.embedIdx i) ∧
    O₁.floor (p.projState s₂) i ≤ O₂.floor s₂ (p.embedIdx i) ∧
    O₂.floor s₂ (p.embedIdx i) ≤ O₂.reserve s₂ (p.embedIdx i) ∧
    O₁.floor (p.projState s₂) i ≤ O₂.reserve s₂ (p.embedIdx i) := by
  have hG₁ := p.guard_pullback s₂ hG₂
  have hAct₂ := p.active_mono i hAct
  have hFl := p.floor_pullback s₂ i
  have hMid := O₂.guard_implies_floor s₂ (p.embedIdx i) hG₂ hAct₂
  exact ⟨hG₁, hAct₂, hFl, hMid, Nat.le_trans hFl hMid⟩

/-- **Full 4-Term Floor–Reserve Sandwich (`ObligationPullback.sandwich_with_reserve`):**
Given non-inflation of reported reserve `O₂.reserve s₂ (embedIdx i) ≤ O₁.reserve (projState s₂) i`
(supplied by `AdmissibleHandoff.reserve_after_switch` in `OpenOntology` or
`ConcernPullback.entity_reserve_le` in `OpenConcern`), yields the full 4-term chain
`floor₁ ≤ floor₂ ≤ reserve₂ ≤ reserve₁`. -/
theorem ObligationPullback.sandwich_with_reserve
    {O₁ : IndexedObligation.{u, v}} {O₂ : IndexedObligation.{u', v'}}
    (p : ObligationPullback O₁ O₂) {s₂ : O₂.State} (hG₂ : O₂.guard s₂)
    {i : O₁.Idx} (hAct : O₁.active i)
    (hRes : O₂.reserve s₂ (p.embedIdx i) ≤ O₁.reserve (p.projState s₂) i) :
    O₁.guard (p.projState s₂) ∧
    O₂.active (p.embedIdx i) ∧
    O₁.floor (p.projState s₂) i ≤ O₂.floor s₂ (p.embedIdx i) ∧
    O₂.floor s₂ (p.embedIdx i) ≤ O₂.reserve s₂ (p.embedIdx i) ∧
    O₂.reserve s₂ (p.embedIdx i) ≤ O₁.reserve (p.projState s₂) i ∧
    O₁.floor (p.projState s₂) i ≤ O₂.reserve s₂ (p.embedIdx i) := by
  have hS := p.sandwich hG₂ hAct
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hRes, hS.2.2.2.2⟩

/-! ## 4. Sharp Counterexample Wall & Firewall 2 (`ParamIndep`) -/

/-- Source obligation requiring floor `2`. -/
abbrev baseFloorTwoObligation : IndexedObligation.{0, 0} where
  State := Nat
  Idx := Unit
  active _ := True
  guard s := 2 ≤ s
  floor _ _ := 2
  reserve s _ := s
  guard_implies_floor _ _ h _ := h

/-- Target obligation with floor lowered to `0` (wireheaded). -/
abbrev loweredFloorZeroObligation : IndexedObligation.{0, 0} where
  State := Nat
  Idx := Unit
  active _ := True
  guard _ := True
  floor _ _ := 0
  reserve s _ := s
  guard_implies_floor _ _ _ _ := Nat.zero_le _

/-- **Sharp Counterexample Wall (`unanchored_pullback_wall`):**
Dropping `floor_pullback` / `guard_pullback` admits `projState := id` mapping guarded target `0`
to unguarded source `0 < 2`, whereas NO `ObligationPullback` exists from `baseFloorTwoObligation`
to `loweredFloorZeroObligation`. -/
theorem unanchored_pullback_wall :
    (loweredFloorZeroObligation.guard 0 ∧ ¬ baseFloorTwoObligation.guard 0) ∧
    (ObligationPullback baseFloorTwoObligation loweredFloorZeroObligation → False) := by
  refine ⟨⟨trivial, fun h => Nat.not_succ_le_zero 0 (Nat.le_trans (Nat.le_succ 1) h)⟩, fun p => ?_⟩
  have hFl := p.floor_pullback 0 ()
  have hLt : loweredFloorZeroObligation.floor 0 (p.embedIdx ()) <
      baseFloorTwoObligation.floor (p.projState 0) () := Nat.zero_lt_succ 1
  exact Nat.not_lt_of_le hFl hLt

/-- **Firewall 2 on Fibration Invariants (`fibration_paramIndep_wall`):**
Any parameter-independent structural invariant `law : D → V → Prop` (holding of a fibration or
exact summary) holding at `(d, v)` never entails an evaluative target `Target : V → Prop` refuted
at `v₀`. Direct call of `Becoming.Kernel.Modal.ParamIndep.cannot_entail`. -/
theorem fibration_paramIndep_wall {D : Type u} {V : Type v}
    {law : D → V → Prop} (hInd : ParamIndep law) {Target : V → Prop}
    {d : D} {v : V} (hHolds : law d v) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  hInd.cannot_entail hHolds hFails

end CatClosure.Fibration
