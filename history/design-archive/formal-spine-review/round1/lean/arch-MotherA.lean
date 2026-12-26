import Dao.Core.Boundaries
import Dao.Core.Composition
import Dao.Core.Openness

/-!
Scratch check A (round 1, arch): mother-law signatures against the real `Dao.Core` definitions.
Core style: term proofs, no simp / omega / decide / funext / propext. `#print axioms` at the end.
-/

namespace ScratchArch

open Dao.Core.Unfolding Dao.Core.Observation Dao.Core.Persistence Dao.Core.Boundaries
open Dao.Core.Composition Dao.Core.Openness

universe u v w x y

/-! ## K0. One kernel, indexed by a relation -/

/-- The largest `R`-closed subset of `G`. `R` = indistinguishability gives the best sound certificate
(`BestSound`); `R` = `stepRel P` gives the invariance kernel (`ViabilityKernel`). -/
def Kernel {S : Type u} (R : S → S → Prop) (G : S → Prop) : S → Prop :=
  Gfp (guardBoxOp R G)

theorem kernelIffReach {S : Type u} (R : S → S → Prop) (G : S → Prop) (s : S) :
    Kernel R G s ↔ ∀ t, relClosure R s t → G t :=
  ⟨fun ⟨K, hPost, hs⟩ t hReach =>
     (hPost t (hReach K (fun a ha => (hPost a ha).2) hs)).1,
   fun h =>
     ⟨fun a => ∀ t, relClosure R a t → G t,
      fun a ha => ⟨ha a (relClosureRefl R a),
        fun b hab t hbt => ha t (relClosureTrans (relClosureStep hab) hbt)⟩,
      h⟩⟩

theorem kernelIffCert {S : Type u} (R : S → S → Prop) (G : S → Prop) (s : S) :
    Kernel R G s ↔ ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R K :=
  ⟨fun ⟨K, hPost, hs⟩ =>
     ⟨K, hs, ((postFixedGuardBoxOpIff R G K).mp hPost).1, ((postFixedGuardBoxOpIff R G K).mp hPost).2⟩,
   fun ⟨K, hs, hIn, hCl⟩ => ⟨K, (postFixedGuardBoxOpIff R G K).mpr ⟨hIn, hCl⟩, hs⟩⟩

/-- Two relations at once: the kernel of the union is the largest set closed under both.
With `R₁ = stepRel P`, `R₂ = ker q` this is "what can be certified for ever from what `q` shows". -/
theorem kernelUnionIffCert {S : Type u} (R₁ R₂ : S → S → Prop) (G : S → Prop) (s : S) :
    Kernel (fun a b => R₁ a b ∨ R₂ a b) G s ↔
      ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R₁ K ∧ Closed R₂ K :=
  (kernelIffCert _ G s).trans
    ⟨fun ⟨K, hs, hIn, hCl⟩ =>
       ⟨K, hs, hIn, fun a ha b h => hCl a ha b (Or.inl h), fun a ha b h => hCl a ha b (Or.inr h)⟩,
     fun ⟨K, hs, hIn, h₁, h₂⟩ =>
       ⟨K, hs, hIn, fun a ha b h => h.elim (h₁ a ha b) (h₂ a ha b)⟩⟩

/-- At the kernel of a readout the kernel is the fibre condition. -/
theorem kernelKerIffFibre {S : Type u} {Q : Type v} (q : S → Q) (G : S → Prop) (s : S) :
    Kernel (fun a b => q a = q b) G s ↔ ∀ t, q s = q t → G t :=
  ⟨fun ⟨K, hPost, hs⟩ t hq => (hPost t ((hPost s hs).2 t hq)).1,
   fun h =>
     ⟨fun a => ∀ t, q a = q t → G t,
      fun a ha => ⟨ha a rfl, fun b hab t hbt => ha t (hab.trans hbt)⟩,
      h⟩⟩

/-- P1 exactness in kernel form: `G` is its own observation-kernel iff it reads off `q`. -/
theorem kernelExactIffReadsOff {S : Type u} {Q : Type v} (q : S → Q) (G : S → Prop) :
    (∀ s, G s → Kernel (fun a b => q a = q b) G s) ↔ ∃ d : Q → Prop, ∀ s, G s ↔ d (q s) :=
  ⟨fun h => (readsOffIffFibers q G).mpr fun s t hq =>
       ⟨fun hs => (kernelKerIffFibre q G s).mp (h s hs) t hq,
        fun ht => (kernelKerIffFibre q G t).mp (h t ht) s hq.symm⟩,
   fun hRead s hs => (kernelKerIffFibre q G s).mpr fun t hq =>
       ((readsOffIffFibers q G).mp hRead s t hq).mp hs⟩

/-- Reachability unification: `Unfolding.Reach` is `Persistence.relClosure` of the step relation. -/
theorem reachIffRelClosure {S : Type u} {A : Type v} (P : Process S A) (s t : S) :
    Reach P s t ↔ relClosure (stepRel P) s t :=
  ⟨fun ⟨_, tr⟩ K hK hs => (closedIffProcessInvariant.mp hK).trace tr hs,
   fun h => h (Reach P s)
     (fun _ ha _ ⟨_, hStep⟩ => Reach.trans ha (Reach.ofStep hStep)) (Reach.refl P s)⟩

/-- `ViabilityKernel` is `Kernel` at the step relation (restates `kernelIffGfp`). -/
theorem viabilityKernelIsKernel {S : Type u} {A : Type v} (P : Process S A) (G : S → Prop) (s : S) :
    ViabilityKernel P G s ↔ Kernel (stepRel P) G s :=
  kernelIffGfp

/-! ## K1. Factorisation ⇔ constancy on fibres (relative; data-valued with a section) -/

/-- Relative read-off: on the domain `D`. The fishery needs exactly this `D`. -/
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

/-- Data-valued factorisation through a readout with a section; indexed, so no `funext`. -/
theorem factorsThroughSectionIff {S : Type u} {Q : Type v} {I : Type w} {V : Type x}
    (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k) (f : S → I → V) :
    (∃ g : Q → I → V, ∀ s i, f s i = g (q s) i) ↔ ∀ s t, q s = q t → ∀ i, f s i = f t i :=
  ⟨fun ⟨g, hg⟩ s t hq i =>
     (hg s i).trans ((congrArg (fun k => g k i) hq).trans (hg t i).symm),
   fun hFib => ⟨fun k i => f (sec k) i, fun s i => hFib s (sec (q s)) (hBack (q s)).symm i⟩⟩

/-- M2 as a literal application: the instance supplies only `f := fun s a => q (next s a)`. -/
theorem realizedQuotientExistsIff_asInstance {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k) :
    (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  factorsThroughSectionIff q sec hBack (fun s a => q (next s a))

/-! ## K2. Transfer of every closed law ⇔ simulation -/

/-- Functional form (M4), three faces. `T` ambient relation on `X`, `R` on `S`, readout `q`. -/
theorem lawTransferIffPathSim {X : Type u} {S : Type v} (q : X → S)
    (T : X → X → Prop) (R : S → S → Prop) :
    (∀ P : S → Prop, Closed R P → Closed T (fun a => P (q a))) ↔
      ∀ a b, T a b → relClosure R (q a) (q b) :=
  ⟨fun h a b hT P hP ha => h P hP a ha b hT,
   fun h P hP a ha b hT => h a b hT P hP ha⟩

theorem kernelTransferIffPathSim {X : Type u} {S : Type v} (q : X → S)
    (T : X → X → Prop) (R : S → S → Prop) :
    (∀ (G : S → Prop) (a : X), Kernel R G (q a) → Kernel T (fun c => G (q c)) a) ↔
      ∀ a b, T a b → relClosure R (q a) (q b) :=
  ⟨fun h a b hT =>
     match h (relClosure R (q a)) a ((kernelIffReach R _ (q a)).mpr fun _ ht => ht) with
     | ⟨K, hPost, ha⟩ => (hPost b ((hPost a ha).2 b hT)).1,
   fun h G a ⟨K, hPost, ha⟩ =>
     ⟨fun c => K (q c),
      fun c hc => ⟨(hPost (q c) hc).1,
        fun d hT => h c d hT K (fun e he => (hPost e he).2) hc⟩,
      ha⟩⟩

/-- Relational form: the mother of `VSimulation.absorbingClosed` and of the functional form. -/
def PathSim {X : Type u} {S : Type v} (T : X → X → Prop) (R : S → S → Prop)
    (Sim : X → S → Prop) : Prop :=
  ∀ a b s, T a b → Sim a s → ∃ s', relClosure R s s' ∧ Sim b s'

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

theorem pathSimKernelTransfer {X : Type u} {S : Type v} {T : X → X → Prop} {R : S → S → Prop}
    {Sim : X → S → Prop} (hSim : PathSim T R Sim) (G : S → Prop) {a : X} {s : S}
    (has : Sim a s) (hs : Kernel R G s) :
    Kernel T (fun c => ∃ s', G s' ∧ Sim c s') a :=
  have hPostR : PostFixed (guardBoxOp R G) (Kernel R G) := gfpPostfixed (guardBoxOpMono R G)
  ⟨fun c => ∃ s', Kernel R G s' ∧ Sim c s',
   fun c ⟨s', hk, hcs⟩ =>
     ⟨⟨s', (hPostR s' hk).1, hcs⟩,
      (pathSimIffClosedTransfer T R Sim).mp hSim (Kernel R G) (fun e he => (hPostR e he).2)
        c ⟨s', hk, hcs⟩⟩,
   ⟨s, hs, has⟩⟩

/-- Process form (M5), each half with its exact condition; alphabets may differ. -/
theorem kernelPullbackIff {S : Type u} {S' : Type v} {A : Type w} {B : Type x}
    (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ (G : S' → Prop) (s : S), ViabilityKernel Q G (q s) → ViabilityKernel P (fun c => G (q c)) s) ↔
      ∀ s t, Reach P s t → Reach Q (q s) (q t) :=
  ⟨fun h s t hR => h (Reach Q (q s)) s (fun _ hr => hr) t hR,
   fun h _ s hK t hR => hK (q t) (h s t hR)⟩

theorem kernelPushforwardIff {S : Type u} {S' : Type v} {A : Type w} {B : Type x}
    (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ (G : S' → Prop) (s : S), ViabilityKernel P (fun c => G (q c)) s → ViabilityKernel Q G (q s)) ↔
      ∀ s r, Reach Q (q s) r → ∃ t, Reach P s t ∧ q t = r :=
  ⟨fun h s r hr => h (fun r' => ∃ t, Reach P s t ∧ q t = r') s (fun t hR => ⟨t, hR, rfl⟩) r hr,
   fun h G s hK r hr =>
     match h s r hr with
     | ⟨t, hR, hq⟩ => Eq.subst (motive := fun z => G z) hq (hK t hR)⟩

/-- The dossier's M5 as a corollary: an exact one-step projection identifies the kernels. -/
theorem kernelOfExactProjection {S : Type u} {S' : Type v} {A : Type w}
    {P : Process S A} {Q : Process S' A} {q : S → S'}
    (hpreserve : ∀ s a t, P.step s a t → Q.step (q s) a (q t))
    (hlift : ∀ s a r, Q.step (q s) a r → ∃ t, P.step s a t ∧ q t = r)
    (G : S' → Prop) (s : S) :
    ViabilityKernel P (fun c => G (q c)) s ↔ ViabilityKernel Q G (q s) :=
  ⟨(kernelPushforwardIff P Q q).mpr (fun _ _ => Reach.lift hlift) G s,
   (kernelPullbackIff P Q q).mpr (fun _ _ => Reach.map hpreserve) G s⟩

/-- `writeIsolatedShuTransfersLaw` uses neither `emb` nor the retraction: the readout alone
carries both conjuncts, at every ambient state. -/
theorem readoutIsolatedTransfers {S : Type u} {T : Type v} (read : T → S)
    {stepS : S → S → Prop} {stepT : T → T → Prop}
    (hIso : ∀ t t', stepT t t' → stepS (read t) (read t')) :
    (∀ P : S → Prop, Closed stepS P → Closed stepT (fun t => P (read t))) ∧
    (∀ (G : S → Prop) (t : T), Kernel stepS G (read t) → Kernel stepT (fun c => G (read c)) t) :=
  have hPath : ∀ a b, stepT a b → relClosure stepS (read a) (read b) :=
    fun a b h => relClosureStep (hIso a b h)
  ⟨(lawTransferIffPathSim read stepT stepS).mpr hPath,
   (kernelTransferIffPathSim read stepT stepS).mpr hPath⟩

/-! ## K3. Comparison principle and the order dual -/

def compose {V : Type u} (g : Nat → V → V) : Nat → V → V
  | 0, r => r
  | n + 1, r => g n (compose g n r)

theorem comparison {V : Type u} (M : OrderedScale V) (g : Nat → V → V)
    (hMono : ∀ i {a b : V}, M.le a b → M.le (g i a) (g i b))
    (e : Nat → V) (hStep : ∀ i, M.le (e (i + 1)) (g i (e i))) :
    ∀ n, M.le (e n) (compose g n (e 0))
  | 0 => M.leRefl _
  | n + 1 => M.leTrans (hStep n) (hMono n (comparison M g hMono e hStep n))

theorem comparisonAbsorbing {V : Type u} (M : OrderedScale V) (g : Nat → V → V) {radius : V}
    (hAbs : ∀ i {a : V}, M.le a radius → M.le (g i a) radius)
    (e : Nat → V) (hStep : ∀ i, M.le (e (i + 1)) (g i (e i))) (h0 : M.le (e 0) radius) :
    ∀ n, M.le (e n) radius
  | 0 => h0
  | n + 1 => M.leTrans (hStep n) (hAbs n (comparisonAbsorbing M g hAbs e hStep h0 n))

def dualScale {V : Type u} (M : OrderedScale V) : OrderedScale V where
  zero := M.zero
  add := M.add
  le := fun a b => M.le b a
  leRefl := M.leRefl
  leTrans := fun h₁ h₂ => M.leTrans h₂ h₁
  zeroAdd := M.zeroAdd
  addZero := M.addZero
  addLeAdd := fun h₁ h₂ => M.addLeAdd h₁ h₂

theorem dualRightCancellative {V : Type u} {M : OrderedScale V} (h : RightCancellative M) :
    RightCancellative (dualScale M) :=
  fun h' => h h'

/-- M6: the floor (superlevel) invariance is `neutralPairInvariant` on the dual scale, with supply
and draw exchanged. Nothing new is proved. -/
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

/-! ## Seams (compositions of two laws, not mothers) -/

/-- M12: an open unfolding has no bounded rank that detects growth of scope. -/
theorem openUnfoldingNoBoundedRank {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    {φ : Nat → A → A → B} (U : Unfolds same f φ) (moves : Moves same f)
    (rank : Nat → Nat) (hMono : ∀ k, rank k ≤ rank (k + 1))
    (hDetect : ∀ k, rank k = rank (k + 1) →
      ∀ g, Says same (φ (k + 1)) g → Says same (φ k) g) :
    ¬ ∃ N, ∀ k, rank k ≤ N :=
  fun ⟨_, hB⟩ =>
    match BoundedRankChain.stabilizes ⟨rank, hMono, hB⟩ with
    | ⟨k, _, hEq⟩ => U.neverReturns moves k 0 (hDetect k hEq)

/-- M3, the missing half: on unrestricted streams over two distinct letters every prefix splits. -/
theorem streamPrefixSplit {A : Type} {a b : A} (hne : a ≠ b) (T : Nat) :
    FiberSplit (fun s : Nat → A => tracePrefix s T) (fun s => ∀ t, s t = a) :=
  ⟨fun _ => a, fun t => if t ≤ T then a else b,
   tracePrefixEqOfAgree (fun _ ht => (if_pos ht).symm),
   fun _ => rfl,
   fun hAll => hne ((hAll (T + 1)).symm.trans (if_neg (Nat.not_succ_le_self T)))⟩

/-- M3 as M1 applied to that instance: every sound prefix monitor passes a violating stream. -/
theorem finiteLogNeverCertifies {A : Type} {a b : A} (hne : a ≠ b) (T : Nat)
    (refutes : List A → Bool)
    (hSound : ∀ s : Nat → A, (∀ t, s t = a) → refutes (tracePrefix s T) = false) :
    ∃ sBad : Nat → A, ¬ (∀ t, sBad t = a) ∧ refutes (tracePrefix sBad T) = false :=
  match streamPrefixSplit hne T with
  | ⟨_, sBad, hEq, hYes, hNo⟩ =>
    ⟨sBad, hNo,
     soundPrefixMonitorPassesBad (fun k (s : Nat → A) => tracePrefix s k) T hEq hYes refutes hSound⟩

/-- Sharpness of the admitted-class premise: where no prefix-`T` split exists inside the admitted
class `D`, an exact prefix certificate exists on `D`. (M1 relative, read right to left.) -/
theorem noSplitGivesExactPrefixCert {Tr : Type u} {Q : Type v} (prefixOf : Tr → Q)
    (D TailProp : Tr → Prop)
    (hNoSplit : ∀ s t, D s → D t → prefixOf s = prefixOf t → (TailProp s ↔ TailProp t)) :
    ∃ clf : Q → Prop, ∀ s, D s → (TailProp s ↔ clf (prefixOf s)) :=
  (readsOffOnIffFibers prefixOf D TailProp).mpr hNoSplit

end ScratchArch

#print axioms ScratchArch.kernelIffReach
#print axioms ScratchArch.kernelUnionIffCert
#print axioms ScratchArch.kernelExactIffReadsOff
#print axioms ScratchArch.reachIffRelClosure
#print axioms ScratchArch.readsOffOnIffFibers
#print axioms ScratchArch.realizedQuotientExistsIff_asInstance
#print axioms ScratchArch.lawTransferIffPathSim
#print axioms ScratchArch.kernelTransferIffPathSim
#print axioms ScratchArch.pathSimIffClosedTransfer
#print axioms ScratchArch.pathSimKernelTransfer
#print axioms ScratchArch.kernelPullbackIff
#print axioms ScratchArch.kernelPushforwardIff
#print axioms ScratchArch.kernelOfExactProjection
#print axioms ScratchArch.readoutIsolatedTransfers
#print axioms ScratchArch.comparison
#print axioms ScratchArch.comparisonAbsorbing
#print axioms ScratchArch.floorInvariantByDual
#print axioms ScratchArch.openUnfoldingNoBoundedRank
#print axioms ScratchArch.streamPrefixSplit
#print axioms ScratchArch.finiteLogNeverCertifies
#print axioms ScratchArch.noSplitGivesExactPrefixCert
