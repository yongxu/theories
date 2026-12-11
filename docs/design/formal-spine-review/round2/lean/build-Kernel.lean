import Dao.Core.Persistence
import Dao.Core.Boundaries

/-!
# One kernel under a relation; transfer, descent, readability (`Dao.Core.Kernel`)

Landing candidate (round two of the spine review). Not in the repository; checked as a scratch file
against the built `Dao.Core`. Imports `Persistence` and `Boundaries` only.

Sections
1. `RelKernel R G`: the largest `R`-closed part of `G`. `BestSound` is `RelKernel` by `rfl`,
   `ViabilityKernel` is `RelKernel` at the step relation by `kernelIffGfp`.
2. Factorisation on a domain and through a section.
3. Transfer of closed laws and of kernels along a readout; exact projections; the observed process.
4. The kernel under steps and fibre jumps: the best certificate that reads through a window.
5. When kernels of readable guards are readable (fibre lift, reach lift).
6. Continued operation: the guard "`G` and can step".
7. The finite-log boundary with an admitted class of traces.
8. Comparison along a preorder and the order dual of a scale.

Every theorem here has an empty `#print axioms` (listed at the end of the file).
-/

namespace Dao.Core.Kernel

open Dao.Core.Arithmetic
open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Boundaries

universe u v w x y

/-! ## 1. The kernel of a guard under a relation -/

/-- On a type `S`, for a relation `R` and a predicate `G`: the greatest fixed point of
`K ↦ G ∧ Box R K`. -/
def RelKernel {S : Type u} (R : S → S → Prop) (G : S → Prop) : S → Prop :=
  Gfp (guardBoxOp R G)

/-- For every relation `R` and predicate `G` on `S` and every `s`, `s` is in `RelKernel R G` iff
`G` holds at every `t` with `relClosure R s t`. -/
theorem relKernelIffReach {S : Type u} (R : S → S → Prop) (G : S → Prop) (s : S) :
    RelKernel R G s ↔ ∀ t, relClosure R s t → G t :=
  ⟨fun ⟨K, hPost, hs⟩ t hReach =>
     (hPost t (hReach K (fun a ha => (hPost a ha).2) hs)).1,
   fun h =>
     ⟨fun a => ∀ t, relClosure R a t → G t,
      fun a ha => ⟨ha a (relClosureRefl R a),
        fun _ hab t hbt => ha t (relClosureTrans (relClosureStep hab) hbt)⟩,
      h⟩⟩

/-- For every relation `R` and predicate `G` on `S` and every `s`, `s` is in `RelKernel R G` iff
some `R`-closed predicate inside `G` holds at `s`. -/
theorem relKernelIffCert {S : Type u} (R : S → S → Prop) (G : S → Prop) (s : S) :
    RelKernel R G s ↔ ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R K :=
  ⟨fun ⟨K, hPost, hs⟩ =>
     ⟨K, hs, ((postFixedGuardBoxOpIff R G K).mp hPost).1,
       ((postFixedGuardBoxOpIff R G K).mp hPost).2⟩,
   fun ⟨K, hs, hIn, hCl⟩ => ⟨K, (postFixedGuardBoxOpIff R G K).mpr ⟨hIn, hCl⟩, hs⟩⟩

/-- For every two relations `R₁ R₂` and predicate `G` on `S` and every `s`, `s` is in the kernel of
`G` under `R₁ ∨ R₂` iff some predicate inside `G`, closed under `R₁` and under `R₂`, holds at
`s`. -/
theorem relKernelUnionIffCert {S : Type u} (R₁ R₂ : S → S → Prop) (G : S → Prop) (s : S) :
    RelKernel (fun a b => R₁ a b ∨ R₂ a b) G s ↔
      ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R₁ K ∧ Closed R₂ K :=
  (relKernelIffCert _ G s).trans
    ⟨fun ⟨K, hs, hIn, hCl⟩ =>
       ⟨K, hs, hIn, fun a ha b h => hCl a ha b (Or.inl h), fun a ha b h => hCl a ha b (Or.inr h)⟩,
     fun ⟨K, hs, hIn, h₁, h₂⟩ =>
       ⟨K, hs, hIn, fun a ha b h => h.elim (h₁ a ha b) (h₂ a ha b)⟩⟩

/-- For every map `q : S → Q`, predicate `G` on `S` and `s`, `s` is in the kernel of `G` under
"same value of `q`" iff `G` holds on the whole fibre of `q` through `s`. -/
theorem relKernelKerIffFibre {S : Type u} {Q : Type v} (q : S → Q) (G : S → Prop) (s : S) :
    RelKernel (fun a b => q a = q b) G s ↔ ∀ t, q s = q t → G t :=
  ⟨fun ⟨_, hPost, hs⟩ t hq => (hPost t ((hPost s hs).2 t hq)).1,
   fun h =>
     ⟨fun a => ∀ t, q a = q t → G t,
      fun a ha => ⟨ha a rfl, fun _ hab t hbt => ha t (hab.trans hbt)⟩,
      h⟩⟩

/-- For every map `q : S → Q` and predicate `G` on `S`, `G` lies inside its own kernel under
"same value of `q`" iff `G` is some predicate on `Q` composed with `q`. -/
theorem relKernelExactIffReadsOff {S : Type u} {Q : Type v} (q : S → Q) (G : S → Prop) :
    (∀ s, G s → RelKernel (fun a b => q a = q b) G s) ↔ ∃ d : Q → Prop, ∀ s, G s ↔ d (q s) :=
  ⟨fun h => (readsOffIffFibers q G).mpr fun s t hq =>
       ⟨fun hs => (relKernelKerIffFibre q G s).mp (h s hs) t hq,
        fun ht => (relKernelKerIffFibre q G t).mp (h t ht) s hq.symm⟩,
   fun hRead s hs => (relKernelKerIffFibre q G s).mpr fun t hq =>
       ((readsOffIffFibers q G).mp hRead s t hq).mp hs⟩

/-- For every process `P` on `S` and states `s t`: `Reach P s t` iff
`relClosure (stepRel P) s t`. -/
theorem reachIffRelClosure {S : Type u} {A : Type v} (P : Process S A) (s t : S) :
    Reach P s t ↔ relClosure (stepRel P) s t :=
  ⟨fun ⟨_, tr⟩ _ hK hs => (closedIffProcessInvariant.mp hK).trace tr hs,
   fun h => h (Reach P s)
     (fun _ ha _ ⟨_, hStep⟩ => Reach.trans ha (Reach.ofStep hStep)) (Reach.refl P s)⟩

/-- `BestSound` is `RelKernel`, by definition. -/
example {U : Type u} (Agree : U → U → Prop) (T : U → Prop) :
    BestSound Agree T = RelKernel Agree T := rfl

/-- `Persistence.kernelIffGfp` reads: `ViabilityKernel` is `RelKernel` at the step relation. -/
example {S : Type u} {A : Type v} (P : Process S A) (G : S → Prop) (s : S) :
    ViabilityKernel P G s ↔ RelKernel (stepRel P) G s := kernelIffGfp

/-- `Persistence.gfpStepViability` is `relKernelIffReach` read through `reachIffRelClosure`. -/
example {S : Type u} {A : Type v} (P : Process S A) (G : S → Prop) (s : S) :
    Gfp (guardBoxOp (stepRel P) G) s ↔ ∀ t, Reach P s t → G t :=
  (relKernelIffReach (stepRel P) G s).trans
    ⟨fun h t hr => h t ((reachIffRelClosure P s t).mp hr),
     fun h t hr => h t ((reachIffRelClosure P s t).mpr hr)⟩

/-- `Persistence.gfpStepViabilityIffCert` is `relKernelIffCert` at the step relation. -/
example {S : Type u} {A : Type v} (P : Process S A) (G : S → Prop) (s : S) :
    Gfp (guardBoxOp (stepRel P) G) s ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → G x) ∧ (∀ x a y, P.step x a y → K x → K y) :=
  (relKernelIffCert (stepRel P) G s).trans
    ⟨fun ⟨K, hs, hIn, hCl⟩ => ⟨K, hs, hIn, closedIffProcessInvariant.mp hCl⟩,
     fun ⟨K, hs, hIn, hInv⟩ => ⟨K, hs, hIn, closedIffProcessInvariant.mpr hInv⟩⟩

/-! ## 2. Factorisation on a domain and through a section -/

/-- For every map `q : S → Q` and predicates `D P` on `S`: some predicate on `Q` decides `P` on `D`
through `q` iff `P` takes one truth value on any two members of `D` with the same value of `q`. -/
theorem readsOffOnIffFibers {S : Type u} {Q : Type v} (q : S → Q) (D P : S → Prop) :
    (∃ d : Q → Prop, ∀ s, D s → (P s ↔ d (q s))) ↔
      ∀ s t, D s → D t → q s = q t → (P s ↔ P t) :=
  ⟨fun ⟨d, hd⟩ s t hs ht hq =>
     ⟨fun h => (hd t ht).mpr (Eq.subst (motive := fun k => d k) hq ((hd s hs).mp h)),
      fun h => (hd s hs).mpr (Eq.subst (motive := fun k => d k) hq.symm ((hd t ht).mp h))⟩,
   fun hFib =>
     ⟨fun k => ∃ s, D s ∧ q s = k ∧ P s,
      fun s hs => ⟨fun h => ⟨s, hs, rfl, h⟩,
        fun ⟨t, ht, hq, hP⟩ => (hFib t s ht hs hq).mp hP⟩⟩⟩

/-- For every map `q : S → Q` with a right inverse `sec` and every indexed family `f : S → I → V`:
`f` is some `g : Q → I → V` composed with `q` iff `f` is constant on the fibres of `q`. -/
theorem factorsThroughSectionIff {S : Type u} {Q : Type v} {I : Type w} {V : Type x}
    (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k) (f : S → I → V) :
    (∃ g : Q → I → V, ∀ s i, f s i = g (q s) i) ↔ ∀ s t, q s = q t → ∀ i, f s i = f t i :=
  ⟨fun ⟨g, hg⟩ s t hq i =>
     (hg s i).trans ((congrArg (fun k => g k i) hq).trans (hg t i).symm),
   fun hFib => ⟨fun k i => f (sec k) i, fun s i => hFib s (sec (q s)) (hBack (q s)).symm i⟩⟩

/-- `Observation.readsOffIffFibers` is `readsOffOnIffFibers` on the whole domain. -/
example {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) :
    (∃ d : Q → Prop, ∀ s, P s ↔ d (q s)) ↔ ∀ s t, q s = q t → (P s ↔ P t) :=
  ⟨fun ⟨d, hd⟩ s t hq =>
     (readsOffOnIffFibers q (fun _ => True) P).mp ⟨d, fun s _ => hd s⟩ s t trivial trivial hq,
   fun h =>
     match (readsOffOnIffFibers q (fun _ => True) P).mpr (fun s t _ _ hq => h s t hq) with
     | ⟨d, hd⟩ => ⟨d, fun s => hd s trivial⟩⟩

/-- `Observation.realizedQuotientExistsIff` is `factorsThroughSectionIff` at
`f := fun s a => q (next s a)`. -/
example {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k) :
    (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  factorsThroughSectionIff q sec hBack (fun s a => q (next s a))

/-! ## 3. Transfer along a readout; exact projections; the observed process -/

/-- For every map `q : X → S`, relation `T` on `X` and relation `R` on `S`: every `R`-closed
predicate on `S` composed with `q` is `T`-closed iff `q` sends each `T`-step into `relClosure R`. -/
theorem lawTransferIffPathSim {X : Type u} {S : Type v} (q : X → S)
    (T : X → X → Prop) (R : S → S → Prop) :
    (∀ P : S → Prop, Closed R P → Closed T (fun a => P (q a))) ↔
      ∀ a b, T a b → relClosure R (q a) (q b) :=
  ⟨fun h a b hT P hP ha => h P hP a ha b hT,
   fun h P hP a ha b hT => h a b hT P hP ha⟩

/-- For every map `q : X → S`, relation `T` on `X` and relation `R` on `S`: membership of `q a` in
`RelKernel R G` gives membership of `a` in `RelKernel T (G ∘ q)` for all `G` and `a`, iff `q` sends
each `T`-step into `relClosure R`. -/
theorem kernelTransferIffPathSim {X : Type u} {S : Type v} (q : X → S)
    (T : X → X → Prop) (R : S → S → Prop) :
    (∀ (G : S → Prop) (a : X), RelKernel R G (q a) → RelKernel T (fun c => G (q c)) a) ↔
      ∀ a b, T a b → relClosure R (q a) (q b) :=
  ⟨fun h a b hT =>
     match h (relClosure R (q a)) a ((relKernelIffReach R _ (q a)).mpr fun _ ht => ht) with
     | ⟨_, hPost, ha⟩ => (hPost b ((hPost a ha).2 b hT)).1,
   fun h _ _ ⟨K, hPost, ha⟩ =>
     ⟨fun c => K (q c),
      fun c hc => ⟨(hPost (q c) hc).1,
        fun d hT => h c d hT K (fun e he => (hPost e he).2) hc⟩,
      ha⟩⟩

/-- For a relation `T` on `X`, a relation `R` on `S` and a relation `Sim` between `X` and `S`:
every `T`-step out of a `Sim`-related pair is matched by an `R`-path into a `Sim`-related pair. -/
def PathSim {X : Type u} {S : Type v} (T : X → X → Prop) (R : S → S → Prop)
    (Sim : X → S → Prop) : Prop :=
  ∀ a b s, T a b → Sim a s → ∃ s', relClosure R s s' ∧ Sim b s'

/-- For every relation `T` on `X`, `R` on `S` and `Sim` between them: `PathSim T R Sim` iff the
`Sim`-preimage of every `R`-closed predicate is `T`-closed. -/
theorem pathSimIffClosedTransfer {X : Type u} {S : Type v} (T : X → X → Prop) (R : S → S → Prop)
    (Sim : X → S → Prop) :
    PathSim T R Sim ↔
      ∀ K : S → Prop, Closed R K → Closed T (fun a => ∃ s, K s ∧ Sim a s) :=
  ⟨fun hSim K hK a ⟨s, hKs, has⟩ b hT =>
     match hSim a b s hT has with
     | ⟨s', hReach, hbs⟩ => ⟨s', hReach K hK hKs, hbs⟩,
   fun hTr a b s hT has =>
     hTr (relClosure R s) (fun _ hc _ hcd => relClosureTrans hc (relClosureStep hcd))
       a ⟨s, relClosureRefl R s, has⟩ b hT⟩

/-- For relations `T` on `X`, `R` on `S` with `PathSim T R Sim`, a predicate `G` on `S` and a pair
`Sim a s` with `s` in `RelKernel R G`: `a` is in the kernel under `T` of "`Sim`-related to a member
of `G`". -/
theorem pathSimKernelTransfer {X : Type u} {S : Type v} {T : X → X → Prop} {R : S → S → Prop}
    {Sim : X → S → Prop} (hSim : PathSim T R Sim) (G : S → Prop) {a : X} {s : S}
    (has : Sim a s) (hs : RelKernel R G s) :
    RelKernel T (fun c => ∃ s', G s' ∧ Sim c s') a :=
  have hPostR : PostFixed (guardBoxOp R G) (RelKernel R G) := gfpPostfixed (guardBoxOpMono R G)
  ⟨fun c => ∃ s', RelKernel R G s' ∧ Sim c s',
   fun c ⟨s', hk, hcs⟩ =>
     ⟨⟨s', (hPostR s' hk).1, hcs⟩,
      (pathSimIffClosedTransfer T R Sim).mp hSim (RelKernel R G) (fun e he => (hPostR e he).2)
        c ⟨s', hk, hcs⟩⟩,
   ⟨s, hs, has⟩⟩

/-- For processes `P` on `S` and `Q` on `S'` (any alphabets) and a map `q : S → S'`: the kernel of
every guard `G` under `Q` at `q s` gives the kernel of `G ∘ q` under `P` at `s`, for all `G` and
`s`, iff `q` sends `P`-reachability into `Q`-reachability. -/
theorem kernelPullbackIff {S : Type u} {S' : Type v} {A : Type w} {B : Type x}
    (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ (G : S' → Prop) (s : S),
      ViabilityKernel Q G (q s) → ViabilityKernel P (fun c => G (q c)) s) ↔
      ∀ s t, Reach P s t → Reach Q (q s) (q t) :=
  ⟨fun h s t hR => h (Reach Q (q s)) s (fun _ hr => hr) t hR,
   fun h _ s hK t hR => hK (q t) (h s t hR)⟩

/-- For processes `P` on `S` and `Q` on `S'` (any alphabets) and a map `q : S → S'`: the kernel of
`G ∘ q` under `P` at `s` gives the kernel of `G` under `Q` at `q s`, for all `G` and `s`, iff every
state `Q`-reachable from `q s` is the image of a state `P`-reachable from `s`. -/
theorem kernelPushforwardIff {S : Type u} {S' : Type v} {A : Type w} {B : Type x}
    (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ (G : S' → Prop) (s : S),
      ViabilityKernel P (fun c => G (q c)) s → ViabilityKernel Q G (q s)) ↔
      ∀ s r, Reach Q (q s) r → ∃ t, Reach P s t ∧ q t = r :=
  ⟨fun h s r hr => h (fun r' => ∃ t, Reach P s t ∧ q t = r') s (fun t hR => ⟨t, hR, rfl⟩) r hr,
   fun h G s hK r hr =>
     match h s r hr with
     | ⟨t, hR, hq⟩ => Eq.subst (motive := fun z => G z) hq (hK t hR)⟩

/-- For processes `P` on `S` and `Q` on `S'` over one alphabet and a map `q : S → S'` such that the
`Q`-steps from `q s` labelled `a` are exactly the `q`-images of the `P`-steps from `s` labelled `a`:
for every guard `G` on `S'` and every `s`, `s` is in the kernel of `G ∘ q` under `P` iff `q s` is in
the kernel of `G` under `Q`. -/
theorem kernelDescends {S : Type u} {S' : Type v} {A : Type w}
    {P : Process S A} {Q : Process S' A} {q : S → S'}
    (hExact : ∀ s a r, Q.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)
    (G : S' → Prop) (s : S) :
    ViabilityKernel P (fun c => G (q c)) s ↔ ViabilityKernel Q G (q s) :=
  ⟨(kernelPushforwardIff P Q q).mpr
      (fun _ _ => Reach.lift (fun s a r h => (hExact s a r).mp h)) G s,
   (kernelPullbackIff P Q q).mpr
      (fun _ _ => Reach.map (fun s a t h => (hExact s a (q t)).mpr ⟨t, h, rfl⟩)) G s⟩

/-- For relations `stepT` on `T` and `stepS` on `S` and a map `read : T → S` that sends every
`stepT`-step to a `stepS`-step: every `stepS`-closed predicate composed with `read` is
`stepT`-closed, and for every guard `G` and every `t`, `read t` in `RelKernel stepS G` gives `t` in
`RelKernel stepT (G ∘ read)`. -/
theorem readoutIsolatedTransfers {S : Type u} {T : Type v} (read : T → S)
    {stepS : S → S → Prop} {stepT : T → T → Prop}
    (hIso : ∀ t t', stepT t t' → stepS (read t) (read t')) :
    (∀ P : S → Prop, Closed stepS P → Closed stepT (fun t => P (read t))) ∧
    (∀ (G : S → Prop) (t : T),
      RelKernel stepS G (read t) → RelKernel stepT (fun c => G (read c)) t) :=
  have hPath : ∀ a b, stepT a b → relClosure stepS (read a) (read b) :=
    fun a b h => relClosureStep (hIso a b h)
  ⟨(lawTransferIffPathSim read stepT stepS).mpr hPath,
   (kernelTransferIffPathSim read stepT stepS).mpr hPath⟩

/-- The process on `Z` whose `a`-steps are the `q`-images of the `a`-steps of `P`. -/
def observedProcess {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (q : X → Z) : Process Z A where
  step z a z' := ∃ s t, q s = z ∧ P.step s a t ∧ q t = z'

/-- For every process `P` on `X` and map `q : X → Z`: the steps of `observedProcess P q` from `q s`
labelled `a` are exactly the `q`-images of the `P`-steps from `s` labelled `a`, for all `s a`, iff
any two states with one value of `q` have, for each label, the same set of `q`-images of
successors. -/
theorem exactObservedIff {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (q : X → Z) :
    (∀ s a z, (observedProcess P q).step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z) ↔
    (∀ s s', q s = q s' → ∀ a z,
      (∃ t, P.step s a t ∧ q t = z) ↔ (∃ t, P.step s' a t ∧ q t = z)) :=
  ⟨fun h s s' hEq a z =>
     (h s a z).symm.trans
       ((Eq.subst (motive := fun k =>
            (observedProcess P q).step (q s) a z ↔ (observedProcess P q).step k a z)
          hEq Iff.rfl).trans (h s' a z)),
   fun h s a z =>
     ⟨fun ⟨r, t, hEq, hStep, hVal⟩ => (h r s hEq a z).mp ⟨t, hStep, hVal⟩,
      fun ⟨t, hStep, hVal⟩ => ⟨s, t, rfl, hStep, hVal⟩⟩⟩

/-! ## 4. Steps and fibre jumps: the best certificate that reads through a window -/

/-- For a process `P` on `S`, a map `q : S → Q` and a guard `G`: the kernel of `G` under
"a step of `P` or a jump inside a fibre of `q`". -/
def JointKernel {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) : S → Prop :=
  RelKernel (fun a b => stepRel P a b ∨ q a = q b) G

/-- For every process `P` on `S`, map `q : S → Q`, guard `G` and state `s`: `s` is in
`JointKernel P q G` iff some viability certificate of `P` for `G` that is constant on the fibres of
`q` holds at `s`. -/
theorem jointKernelIffCert {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) (s : S) :
    JointKernel P q G s ↔
      ∃ K : S → Prop, K s ∧ ViabilityCert P G K ∧ Closed (fun a b => q a = q b) K :=
  (relKernelUnionIffCert (stepRel P) (fun a b => q a = q b) G s).trans
    ⟨fun ⟨K, hs, hIn, hStep, hFib⟩ =>
       ⟨K, hs, ⟨hIn, closedIffProcessInvariant.mp hStep⟩, hFib⟩,
     fun ⟨K, hs, cert, hFib⟩ =>
       ⟨K, hs, cert.within, closedIffProcessInvariant.mpr cert.closed, hFib⟩⟩

/-- For every process `P` on `S`, map `q : S → Q` and guard `G`: `JointKernel P q G` is itself a
viability certificate of `P` for `G` and is constant on the fibres of `q`. -/
theorem jointKernelCert {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) :
    ViabilityCert P G (JointKernel P q G) ∧ Closed (fun a b => q a = q b) (JointKernel P q G) :=
  have hPost := gfpPostfixed (guardBoxOpMono (fun a b => stepRel P a b ∨ q a = q b) G)
  ⟨⟨fun s hs => (hPost s hs).1, fun s a t hStep hs => (hPost s hs).2 t (Or.inl ⟨a, hStep⟩)⟩,
   fun s hs t hEq => (hPost s hs).2 t (Or.inr hEq)⟩

/-- For every process `P` on `S`, map `q : S → Q` and guard `G`: every viability certificate of `P`
for `G` is inside `JointKernel P q G` at every state iff the viability kernel of `G` is constant on
the fibres of `q`. -/
theorem jointKernelExactIff {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) :
    (∀ s, ViabilityKernel P G s → JointKernel P q G s) ↔
      Closed (fun a b => q a = q b) (ViabilityKernel P G) :=
  ⟨fun h s hs t hEq =>
     (jointKernelCert P q G).1.kernel ((jointKernelCert P q G).2 s (h s hs) t hEq),
   fun hCl s hs => (jointKernelIffCert P q G s).mpr ⟨ViabilityKernel P G, hs, kernelCert P G, hCl⟩⟩

/-- For every process `P` on `S`, map `q : S → Q` and guard `G`: some predicate on `Q` composed
with `q` equals the viability kernel of `G` iff that kernel is constant on the fibres of `q`. -/
theorem exactReadableCertIff {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) (G : S → Prop) :
    (∃ c : Q → Prop, ∀ s, c (q s) ↔ ViabilityKernel P G s) ↔
      Closed (fun a b => q a = q b) (ViabilityKernel P G) :=
  ⟨fun ⟨c, hc⟩ s hs t hEq =>
     (hc t).mp (Eq.subst (motive := c) (hEq : q s = q t) ((hc s).mpr hs)),
   fun hCl => ⟨fiberDecode q (ViabilityKernel P G),
     fun s => (fiberDecodeExactIff q (ViabilityKernel P G)).mpr (fun s t h hs => hCl s hs t h) s⟩⟩

/-- For every process `P` on `S`, map `q : S → Q`, guard `G` and states `s t` with `q s = q t`:
if `t` is outside the viability kernel of `G` then `s` is outside `JointKernel P q G`. -/
theorem splitLeavesStateUncertified {S : Type u} {A : Type v} {Q : Type w}
    {P : Process S A} {q : S → Q} {G : S → Prop}
    {s t : S} (hEq : q s = q t) (hNo : ¬ ViabilityKernel P G t) : ¬ JointKernel P q G s :=
  fun hJ => hNo ((jointKernelCert P q G).1.kernel ((jointKernelCert P q G).2 s hJ t hEq))

/-! ## 5. When the kernels of readable guards are readable -/

/-- For a process `P` on `S` and a map `q : S → Q`: any step from `t` is matched, from every `s`
with `q s = q t`, by a step with the same label to a state with the same value of `q`. -/
def FiberLift {S : Type u} {A : Type v} {Q : Type w} (P : Process S A) (q : S → Q) : Prop :=
  ∀ s t, q s = q t → ∀ a t', P.step t a t' → ∃ s', P.step s a s' ∧ q s' = q t'

/-- For a process `P` on `S` and a map `q : S → Q`: any state reachable from `t` is matched, from
every `s` with `q s = q t`, by a reachable state with the same value of `q`. -/
def ReachLift {S : Type u} {A : Type v} {Q : Type w} (P : Process S A) (q : S → Q) : Prop :=
  ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'

/-- For a process `P` on `S` with `FiberLift P q`, every trace from `t` with word `w` is matched,
from every `s` with `q s = q t`, by a trace with word `w` to a state with the same value of `q`. -/
theorem fiberLiftTrace {S : Type u} {A : Type v} {Q : Type w}
    {P : Process S A} {q : S → Q} (hL : FiberLift P q) :
    ∀ {t t' : S} {w : List A}, Trace P t w t' →
      ∀ s, q s = q t → ∃ s', Trace P s w s' ∧ q s' = q t'
  | _, _, _, .nil _, s, h => ⟨s, .nil s, h⟩
  | _, _, _, .cons hStep rest, s, h =>
    match hL s _ h _ _ hStep with
    | ⟨m, hm, hqm⟩ =>
      match fiberLiftTrace hL rest m hqm with
      | ⟨s', htr, hq⟩ => ⟨s', .cons hm htr, hq⟩

/-- For every process `P` on `S` and map `q : S → Q`, `FiberLift P q` gives `ReachLift P q`. -/
theorem reachLiftOfFiberLift {S : Type u} {A : Type v} {Q : Type w}
    {P : Process S A} {q : S → Q} (hL : FiberLift P q) : ReachLift P q :=
  fun s _ hEq _ ⟨w, htr⟩ =>
    match fiberLiftTrace hL htr s hEq with
    | ⟨s', htr', hq⟩ => ⟨s', ⟨w, htr'⟩, hq⟩

/-- For a process `P` on `S` with `FiberLift P q` and a guard `G` constant on the fibres of `q`: the
viability kernel of `G` is constant on the fibres of `q`. -/
theorem kernelClosedOfFiberLift {S : Type u} {A : Type v} {Q : Type w}
    {P : Process S A} {q : S → Q} {G : S → Prop}
    (hL : FiberLift P q) (hG : Closed (fun a b => q a = q b) G) :
    Closed (fun a b => q a = q b) (ViabilityKernel P G) :=
  fun s hs _ hEq t' ⟨w, htr⟩ =>
    match fiberLiftTrace hL htr s hEq with
    | ⟨s', htr', hq⟩ => hG s' (hs s' ⟨w, htr'⟩) t' hq

/-- For every process `P` on `S` and map `q : S → Q`: `ReachLift P q` iff for every predicate `g`
on `Q` the viability kernel of `g ∘ q` is constant on the fibres of `q`. -/
theorem reachLiftIffReadableKernelsClosed {S : Type u} {A : Type v} {Q : Type w}
    (P : Process S A) (q : S → Q) :
    ReachLift P q ↔
      ∀ g : Q → Prop, Closed (fun a b => q a = q b) (ViabilityKernel P (fun s => g (q s))) :=
  ⟨fun hRL g s hs t hEq t' hReach =>
     match hRL s t hEq t' hReach with
     | ⟨s', hs', hq⟩ => Eq.subst (motive := g) hq (hs s' hs'),
   fun hAll s t hEq t' hReach =>
     hAll (fun z => ∃ s', Reach P s s' ∧ q s' = z) s
       (fun u hu => ⟨u, hu, rfl⟩) t hEq t' hReach⟩

/-- For processes `P` on `S` and `Q` on `S'` over one alphabet and a map `q` such that the `Q`-steps
from `q s` are exactly the `q`-images of the `P`-steps from `s`, `FiberLift P q` holds. -/
theorem fiberLiftOfExact {S : Type u} {S' : Type v} {A : Type w}
    {P : Process S A} {Q : Process S' A} {q : S → S'}
    (hExact : ∀ s a r, Q.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r) : FiberLift P q :=
  fun s t hEq a t' ht =>
    (hExact s a (q t')).mp
      (Eq.subst (motive := fun z => Q.step z a (q t')) hEq.symm
        ((hExact t a (q t')).mpr ⟨t', ht, rfl⟩))

/-! ## 6. Continued operation: the guard "`G` and can step" -/

/-- For a process `P` on `S`: some step leaves `s`. -/
def Live {S : Type u} {A : Type v} (P : Process S A) (s : S) : Prop := ∃ a t, P.step s a t

/-- For a process `P` on `S` with `FiberLift P q`: `Live P` is constant on the fibres of `q`. -/
theorem liveClosedOfFiberLift {S : Type u} {A : Type v} {Q : Type w}
    {P : Process S A} {q : S → Q} (hL : FiberLift P q) :
    Closed (fun a b => q a = q b) (Live P) :=
  fun s ⟨a, s', hs⟩ t hEq =>
    match hL t s hEq.symm a s' hs with
    | ⟨t', ht, _⟩ => ⟨a, t', ht⟩

/-- For every process `P` on `S`, guard `G` and state `s` with `G s` and no step out of `s`, `s` is
in the viability kernel of `G`. -/
theorem blockedInGuardIsViable {S : Type u} {A : Type v} {P : Process S A} {G : S → Prop} {s : S}
    (hG : G s) (hBlocked : ¬ Live P s) : ViabilityKernel P G s :=
  kernelStepIff.mpr ⟨hG, fun a t h => absurd ⟨a, t, h⟩ hBlocked⟩

/-- For processes `P P'` on `S` over one alphabet with every `P'`-step a `P`-step, every guard `G`
and state `s`: `s` in the viability kernel of `G` under `P` gives `s` in it under `P'`. -/
theorem kernelAntitoneStep {S : Type u} {A : Type v} {P P' : Process S A} {G : S → Prop}
    (hSub : ∀ s a t, P'.step s a t → P.step s a t) {s : S}
    (h : ViabilityKernel P G s) : ViabilityKernel P' G s :=
  fun t hr => h t (Reach.map (f := fun x => x) hSub hr)

/-- For every process `P` on `S`, guard `G`, length `n` and state `s` in the viability kernel of
"`G` and `Live P`": some trace of length `n` leaves `s` and ends in that kernel. -/
theorem liveKernelLongTraces {S : Type u} {A : Type v} {P : Process S A} {G : S → Prop} :
    ∀ (n : Nat) {s : S}, ViabilityKernel P (fun x => G x ∧ Live P x) s →
      ∃ w t, w.length = n ∧ Trace P s w t ∧ ViabilityKernel P (fun x => G x ∧ Live P x) t
  | 0, s, h => ⟨[], s, rfl, .nil s, h⟩
  | n + 1, s, h =>
    match (h s (Reach.refl P s)).2 with
    | ⟨a, m, hStep⟩ =>
      match liveKernelLongTraces n ((kernelStepIff.mp h).2 a m hStep) with
      | ⟨w, t, hLen, hTr, hK⟩ => ⟨a :: w, t, congrArg Nat.succ hLen, .cons hStep hTr, hK⟩

/-- For processes `P` on `S` and `Q` on `S'` over one alphabet and a map `q` such that the `Q`-steps
from `q s` are exactly the `q`-images of the `P`-steps from `s`: for every `s`, `Live P s` iff
`Live Q (q s)`. -/
theorem liveDescends {S : Type u} {S' : Type v} {A : Type w}
    {P : Process S A} {Q : Process S' A} {q : S → S'}
    (hExact : ∀ s a r, Q.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r) (s : S) :
    Live P s ↔ Live Q (q s) :=
  ⟨fun ⟨a, t, h⟩ => ⟨a, q t, (hExact s a (q t)).mpr ⟨t, h, rfl⟩⟩,
   fun ⟨a, r, h⟩ => match (hExact s a r).mp h with | ⟨t, ht, _⟩ => ⟨a, t, ht⟩⟩

/-- For processes `P` on `S` and `Q` on `S'` over one alphabet and a map `q` such that the `Q`-steps
from `q s` are exactly the `q`-images of the `P`-steps from `s`: for every guard `g` on `S'` and
every `s`, `s` is in the kernel of "`g ∘ q` and `Live P`" iff `q s` is in the kernel of "`g` and
`Live Q`". -/
theorem liveKernelDescends {S : Type u} {S' : Type v} {A : Type w}
    {P : Process S A} {Q : Process S' A} {q : S → S'}
    (hExact : ∀ s a r, Q.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)
    (g : S' → Prop) (s : S) :
    ViabilityKernel P (fun x => g (q x) ∧ Live P x) s ↔
      ViabilityKernel Q (fun z => g z ∧ Live Q z) (q s) :=
  ⟨fun h => (kernelDescends hExact (fun z => g z ∧ Live Q z) s).mp
      (ViabilityKernel.mono (fun x hx => ⟨hx.1, (liveDescends hExact x).mp hx.2⟩) h),
   fun h => ViabilityKernel.mono (fun x hx => ⟨hx.1, (liveDescends hExact x).mpr hx.2⟩)
      ((kernelDescends hExact (fun z => g z ∧ Live Q z) s).mpr h)⟩

/-- For a process `P` on `S`, a predicate `F` kept by every step and with `Live P` at each of its
states, and any guard `g`: for every `s`, `s` is in the kernel of "`F`, `g` and `Live P`" iff `F s`
and `s` is in the kernel of `g`. -/
theorem liveFloorKernelIff {S : Type u} {A : Type v} {P : Process S A} {F : S → Prop}
    (hInv : Invariant P F) (hLive : ∀ s, F s → Live P s) (g : S → Prop) (s : S) :
    ViabilityKernel P (fun x => (F x ∧ g x) ∧ Live P x) s ↔ F s ∧ ViabilityKernel P g s :=
  ⟨fun h => ⟨(h s (Reach.refl P s)).1.1, ViabilityKernel.mono (fun _ hx => hx.1.2) h⟩,
   fun ⟨h0, hg⟩ t hr =>
     ⟨⟨hInv.reach hr h0, hg t hr⟩, hLive t (hInv.reach hr h0)⟩⟩

/-! ## 7. The finite-log boundary, with an admitted class of traces -/

/-- For a class `D` of traces, a property `Safe`, prefix maps `prefixOf T`, such that for every `T`
some two members of `D` share `prefixOf T` with `Safe` at one and not the other: for every `T` and
every `alarm` silent on the `T`-prefixes of safe members of `D`, some unsafe member of `D` has a
silent `T`-prefix. -/
theorem admittedSplitPassesBad {Tr : Type u} {Obs : Type v}
    (D Safe : Tr → Prop) (prefixOf : Nat → Tr → Obs)
    (hSplit : ∀ T, ∃ g b, D g ∧ D b ∧ prefixOf T g = prefixOf T b ∧ Safe g ∧ ¬ Safe b)
    (T : Nat) (alarm : Obs → Bool)
    (hSound : ∀ x, D x → Safe x → alarm (prefixOf T x) = false) :
    ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false :=
  match hSplit T with
  | ⟨_, b, dg, db, hEq, sg, sb⟩ =>
    ⟨b, db, sb, soundPrefixMonitorPassesBad prefixOf T
      (TailProp := fun x => D x ∧ Safe x) hEq ⟨dg, sg⟩ alarm (fun x hx => hSound x hx.1 hx.2)⟩

/-- The stream over `A` that is `a` at every index up to `T` and `b` after it. -/
def lateSwitch {A : Type} (a b : A) (T n : Nat) : A := if n ≤ T then a else b

/-- For letters `a ≠ b` of `A`, a class `D` of streams containing the constant stream `a` and every
`lateSwitch a b T`, every `T`, and every `alarm` silent on the `T`-prefixes of constant members of
`D`: some member of `D` is `a` up to `T`, is `b` at `T + 1`, is not constant, and has a silent
`T`-prefix. -/
theorem finiteLogNeverCertifies {A : Type} (a b : A) (hne : a ≠ b)
    (D : (Nat → A) → Prop) (hGood : D (fun _ => a)) (hExtend : ∀ T, D (lateSwitch a b T))
    (T : Nat) (alarm : List A → Bool)
    (hSound : ∀ x, D x → (∀ n, x n = x 0) → alarm (tracePrefix x T) = false) :
    ∃ x, D x ∧ (∀ n, n ≤ T → x n = a) ∧ x (T + 1) = b ∧
      (¬ ∀ n, x n = x 0) ∧ alarm (tracePrefix x T) = false :=
  have hPre : ∀ n, n ≤ T → lateSwitch a b T n = a := fun _ hn => itePos' hn
  have hNext : lateSwitch a b T (T + 1) = b := iteNeg' (Nat.not_succ_le_self T)
  have hEq : tracePrefix (fun _ => a) T = tracePrefix (lateSwitch a b T) T :=
    tracePrefixEqOfAgree (f := fun _ => a) (g := lateSwitch a b T) (T := T)
      (fun n hn => (hPre n hn).symm)
  ⟨lateSwitch a b T, hExtend T, hPre, hNext,
   fun h => hne ((hPre 0 (Nat.zero_le T)).symm.trans ((h (T + 1)).symm.trans hNext)),
   soundPrefixMonitorPassesBad (fun k (x : Nat → A) => tracePrefix x k) T
     (TailProp := fun x => D x ∧ ∀ n, x n = x 0) hEq ⟨hGood, fun _ => rfl⟩ alarm
     (fun x hx => hSound x hx.1 hx.2)⟩

/-- The sharpness of the admitted class is `readsOffOnIffFibers` read right to left: where no two
members of `D` with one prefix split `Safe`, an exact prefix certificate exists on `D`. -/
example {Tr : Type u} {Q : Type v} (prefixOf : Tr → Q) (D Safe : Tr → Prop)
    (hNoSplit : ∀ s t, D s → D t → prefixOf s = prefixOf t → (Safe s ↔ Safe t)) :
    ∃ clf : Q → Prop, ∀ s, D s → (Safe s ↔ clf (prefixOf s)) :=
  (readsOffOnIffFibers prefixOf D Safe).mpr hNoSplit

/-- On unrestricted streams the admitted-class premises are trivial. -/
example {A : Type} (a b : A) (hne : a ≠ b) (T : Nat) (alarm : List A → Bool)
    (hSound : ∀ x : Nat → A, (∀ n, x n = x 0) → alarm (tracePrefix x T) = false) :
    ∃ x : Nat → A, (¬ ∀ n, x n = x 0) ∧ alarm (tracePrefix x T) = false :=
  match finiteLogNeverCertifies a b hne (fun _ => True) trivial (fun _ => trivial) T alarm
      (fun x _ h => hSound x h) with
  | ⟨x, _, _, _, hBad, hSilent⟩ => ⟨x, hBad, hSilent⟩

/-! ## 8. Comparison along a preorder; the order dual of a scale -/

/-- The composite `g (n-1) ∘ … ∘ g 0` applied to `r`. -/
def composeUpTo {V : Type u} (g : Nat → V → V) : Nat → V → V
  | 0, r => r
  | n + 1, r => g n (composeUpTo g n r)

/-- On an ordered scale `M` over `V`, for maps `g i` monotone for `M.le` and a sequence `e` with
`e (i+1) ≤ g i (e i)` for all `i`: `e n ≤ composeUpTo g n (e 0)` for all `n`. -/
theorem comparison {V : Type u} (M : OrderedScale V) (g : Nat → V → V)
    (hMono : ∀ i {a b : V}, M.le a b → M.le (g i a) (g i b))
    (e : Nat → V) (hStep : ∀ i, M.le (e (i + 1)) (g i (e i))) :
    ∀ n, M.le (e n) (composeUpTo g n (e 0))
  | 0 => M.leRefl _
  | n + 1 => M.leTrans (hStep n) (hMono n (comparison M g hMono e hStep n))

/-- On an ordered scale `M` over `V`, for maps `g i` that send everything below `radius` below
`radius` and a sequence `e` with `e (i+1) ≤ g i (e i)` for all `i` and `e 0 ≤ radius`:
`e n ≤ radius` for all `n`. -/
theorem comparisonAbsorbing {V : Type u} (M : OrderedScale V) (g : Nat → V → V) {radius : V}
    (hAbs : ∀ i {a : V}, M.le a radius → M.le (g i a) radius)
    (e : Nat → V) (hStep : ∀ i, M.le (e (i + 1)) (g i (e i))) (h0 : M.le (e 0) radius) :
    ∀ n, M.le (e n) radius
  | 0 => h0
  | n + 1 => M.leTrans (hStep n) (hAbs n (comparisonAbsorbing M g hAbs e hStep h0 n))

/-- The ordered scale with the same zero and addition as `M` and the reversed order. -/
def dualScale {V : Type u} (M : OrderedScale V) : OrderedScale V where
  zero := M.zero
  add := M.add
  le := fun a b => M.le b a
  leRefl := M.leRefl
  leTrans := fun h₁ h₂ => M.leTrans h₂ h₁
  zeroAdd := M.zeroAdd
  addZero := M.addZero
  addLeAdd := fun h₁ h₂ => M.addLeAdd h₁ h₂

/-- For every ordered scale `M`, right cancellation for `M` gives it for `dualScale M`. -/
theorem dualRightCancellative {V : Type u} {M : OrderedScale V} (h : RightCancellative M) :
    RightCancellative (dualScale M) :=
  fun h' => h h'

/-- For every ordered scale `M`, four-term interchange for `M` gives it for `dualScale M`. -/
theorem dualInterchange {V : Type u} {M : OrderedScale V} (h : Interchange M) :
    Interchange (dualScale M) :=
  h

/-- For a network `N` over `dualScale M` with `Interchange M` and a step `x —u→ x'`: on `M`, pooled
storage at `x` plus pooled in-rate is at most pooled storage at `x'` plus pooled out-rate. -/
theorem pooledLeDual {V : Type u} {M : OrderedScale V} {ι : Type y} {X : Type v} {U : Type w}
    (N : Network V (dualScale M) ι X U) (hI : Interchange M) {x x' : X} {u : U}
    (h : N.step x u x') :
    M.le (M.add (M.sum N.nodes (fun j => N.storage j x)) (M.sum N.nodes (fun j => N.inRate j x u)))
      (M.add (M.sum N.nodes (fun j => N.storage j x'))
        (M.sum N.nodes (fun j => N.outRate j x u))) :=
  M.sumPairedLe hI (fun j => N.storage j x) (fun j => N.inRate j x u)
    (fun j => N.storage j x') (fun j => N.outRate j x u) N.nodes
    (fun j mem => N.dissipative j mem x u x' h)

/-- On a right-cancellative ordered scale `M`, for a step relation with `storage x + supply ≤
storage x' + draw` on every step (the retention law) and `draw ≤ supply` on every allowed pair:
for every `floor`, the set `floor ≤ storage` is closed under allowed steps. -/
theorem floorInvariantByDual {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type x}
    (step : X → U → X → Prop) (out : X → U → Y) (storage : X → V) (supply draw : U → Y → V)
    (hRet : ∀ a u b, step a u b →
      M.le (M.add (storage a) (supply u (out a u))) (M.add (storage b) (draw u (out a u))))
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    (hRepl : ∀ a u, Allowed a u → M.le (draw u (out a u)) (supply u (out a u))) (floor : V) :
    Closed
      (DiscreteDissipative.allowedStepRel (M := dualScale M)
        ⟨step, out, storage, supply, draw, hRet⟩ Allowed)
      (fun a => M.le floor (storage a)) :=
  neutralPairInvariant (M := dualScale M) ⟨step, out, storage, supply, draw, hRet⟩ floor
    (dualRightCancellative hCancel) hRepl

end Dao.Core.Kernel

#print axioms Dao.Core.Kernel.relKernelIffReach
#print axioms Dao.Core.Kernel.relKernelIffCert
#print axioms Dao.Core.Kernel.relKernelUnionIffCert
#print axioms Dao.Core.Kernel.relKernelKerIffFibre
#print axioms Dao.Core.Kernel.relKernelExactIffReadsOff
#print axioms Dao.Core.Kernel.reachIffRelClosure
#print axioms Dao.Core.Kernel.readsOffOnIffFibers
#print axioms Dao.Core.Kernel.factorsThroughSectionIff
#print axioms Dao.Core.Kernel.lawTransferIffPathSim
#print axioms Dao.Core.Kernel.kernelTransferIffPathSim
#print axioms Dao.Core.Kernel.pathSimIffClosedTransfer
#print axioms Dao.Core.Kernel.pathSimKernelTransfer
#print axioms Dao.Core.Kernel.kernelPullbackIff
#print axioms Dao.Core.Kernel.kernelPushforwardIff
#print axioms Dao.Core.Kernel.kernelDescends
#print axioms Dao.Core.Kernel.readoutIsolatedTransfers
#print axioms Dao.Core.Kernel.exactObservedIff
#print axioms Dao.Core.Kernel.jointKernelIffCert
#print axioms Dao.Core.Kernel.jointKernelCert
#print axioms Dao.Core.Kernel.jointKernelExactIff
#print axioms Dao.Core.Kernel.exactReadableCertIff
#print axioms Dao.Core.Kernel.splitLeavesStateUncertified
#print axioms Dao.Core.Kernel.fiberLiftTrace
#print axioms Dao.Core.Kernel.reachLiftOfFiberLift
#print axioms Dao.Core.Kernel.kernelClosedOfFiberLift
#print axioms Dao.Core.Kernel.reachLiftIffReadableKernelsClosed
#print axioms Dao.Core.Kernel.fiberLiftOfExact
#print axioms Dao.Core.Kernel.liveClosedOfFiberLift
#print axioms Dao.Core.Kernel.blockedInGuardIsViable
#print axioms Dao.Core.Kernel.kernelAntitoneStep
#print axioms Dao.Core.Kernel.liveKernelLongTraces
#print axioms Dao.Core.Kernel.liveDescends
#print axioms Dao.Core.Kernel.liveKernelDescends
#print axioms Dao.Core.Kernel.liveFloorKernelIff
#print axioms Dao.Core.Kernel.admittedSplitPassesBad
#print axioms Dao.Core.Kernel.finiteLogNeverCertifies
#print axioms Dao.Core.Kernel.comparison
#print axioms Dao.Core.Kernel.comparisonAbsorbing
#print axioms Dao.Core.Kernel.dualRightCancellative
#print axioms Dao.Core.Kernel.dualInterchange
#print axioms Dao.Core.Kernel.pooledLeDual
#print axioms Dao.Core.Kernel.floorInvariantByDual
