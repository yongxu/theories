import Dao.Alignment.Theory.Lineage

set_option genInjectivity false
set_option autoImplicit false

/-!
# Conjunctive Hypergraph Regeneration, Shared-Cut Collapse, and Capacity Crowding

**Main theorem.** `crowdingRefutesMonotonicity`: Under capacity crowding, widening the permitted version mask can drive a previously persistent lineage extinct.

Generalizes `Dao.Alignment.Theory.Lineage` along three axes:

1. **Conjunctive rebuild hypergraphs (`Hypergraph`, `closure`)**: rebuilding an artifact
   or capability `y` requires *all* prerequisites in some hyperedge `reqs` to survive
   together. Multi-step rebuild reachability is the least fixed point (`Lfp`) of
   `S ∪ rebuildStep H ·`, while indefinite persistence under correlated adversary fault
   masks `bad : F → V → Bool` is the greatest fixed point (`Gfp`) of surviving each fault
   and regenerating. This nests `Lfp` inside `Gfp` with and requires
   no finiteness assumption on `V` or `F`.
2. **Subsumption & Shared-Cut Collapse**: unary `Lineage.SingleHit` is a special
   case (singleton hyperedges + single-node fault masks). When several routes share an
   unrebuildable conjunctive prerequisite `c`, a fault that hits `c`, followed by a fault that
   hits every dependent route, removes `c` and all those routes. In the example `sharedH`,
   every single-node fault that spares the shared part is repaired in one round, yet the system
   does not persist under arbitrary single-node faults (`sharedHCollapses`).
3. **Persistence under a capacity limit**: `Lineage.SingleHit.residualIff` relies on free,
   unbounded spawning where extra variants never displace existing ones. Under a finite
   carrying capacity (`cap = 2`) with competitive replacement, widening the available
   mask from a generative pair to include a higher-priority sterile variant *destroys*
   persistence. This is a different process, so `residualIff` itself is not refuted.
-/

namespace Dao.Alignment.Theory.HypergraphRegen

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Alignment.Lineage

universe u v

/-! ## 1. Directed Dependency Hypergraphs and Least-Fixpoint Closure -/

/-- A directed dependency hypergraph over artifacts/capabilities `V`.
`rule reqs y` means `y` can be rebuilt whenever every prerequisite `x` with `reqs x`
is present. -/
structure Hypergraph (V : Type u) where
  rule : (V → Prop) → V → Prop

section Closure
variable {V : Type u} (H : Hypergraph V)

/-- One conjunctive rebuild step: some hyperedge targeting `y` has all prerequisites in `S`. -/
def rebuildStep (S : V → Prop) (y : V) : Prop :=
  ∃ reqs : V → Prop, H.rule reqs y ∧ ∀ x, reqs x → S x

theorem rebuildStepMono {S T : V → Prop} (sub : ∀ x, S x → T x) :
    ∀ y, rebuildStep H S y → rebuildStep H T y := by
  rintro y ⟨reqs, hrule, hall⟩
  exact ⟨reqs, hrule, fun x hx => sub x (hall x hx)⟩

/-- One-round generator: keep surviving elements and add immediate rebuilds. -/
def regenOne (S : V → Prop) (y : V) : Prop :=
  S y ∨ rebuildStep H S y

theorem regenOneMono {S T : V → Prop} (sub : ∀ x, S x → T x) :
    ∀ y, regenOne H S y → regenOne H T y :=
  fun y h => h.imp (sub y) (rebuildStepMono H sub y)

/-- Operator whose least fixed point is multi-step conjunctive rebuild closure from `S`. -/
def closureOp (S T : V → Prop) (y : V) : Prop :=
  S y ∨ rebuildStep H T y

theorem closureOpMono (S : V → Prop) : MonotoneOp (closureOp H S) :=
  fun _ _ sub y h => h.imp id (rebuildStepMono H sub y)

/-- Multi-step conjunctive rebuild closure of `S` under `H` (`Lfp`). -/
def closure (S : V → Prop) : V → Prop :=
  Lfp (closureOp H S)

theorem closureFixed (S : V → Prop) (y : V) :
    closure H S y ↔ S y ∨ rebuildStep H (closure H S) y :=
  lfpFixed (closureOpMono H S) y

theorem closureBase {S : V → Prop} {y : V} (hy : S y) : closure H S y :=
  lfpPrefixed (closureOpMono H S) y (.inl hy)

theorem closureStep {S : V → Prop} {y : V} (hy : rebuildStep H (closure H S) y) :
    closure H S y :=
  lfpPrefixed (closureOpMono H S) y (.inr hy)

theorem closureMono {S T : V → Prop} (sub : ∀ x, S x → T x) :
    ∀ y, closure H S y → closure H T y :=
  lfpMono (fun _ y h => h.imp (sub y) id)

theorem regenOneSubClosure {S : V → Prop} {y : V} (h : regenOne H S y) :
    closure H S y :=
  h.elim (closureBase H) (fun hr => closureStep H (rebuildStepMono H (fun _ => closureBase H) y hr))

theorem closureIdem (S : V → Prop) (y : V) :
    closure H (closure H S) y ↔ closure H S y := by
  constructor
  · intro h
    refine lfpLeast (F := closureOp H (closure H S)) (K := closure H S) ?_ y h
    rintro z (hz | hr)
    · exact hz
    · exact closureStep H hr
  · exact closureBase H

/-- Any set closed under `H`'s rebuild rules is invariant under `closure H`. -/
theorem closureElim {S K : V → Prop} (base : ∀ x, S x → K x)
    (closed : ∀ y, rebuildStep H K y → K y) : ∀ y, closure H S y → K y :=
  lfpLeast (F := closureOp H S) (K := K) (fun y h => h.elim (base y) (closed y))

end Closure

/-! ## 2. Correlated Adversary Faults and Nested `Lfp`-in-`Gfp` Viability Kernel -/

section CorrelatedFaults
variable {V : Type u} {F : Type v}
variable (H : Hypergraph V) (bad : F → V → Bool)

/-- Elements of `S` that survive correlated fault scenario `f`. -/
def survive (f : F) (S : V → Prop) (x : V) : Prop :=
  S x ∧ bad f x = false

theorem surviveMono {f : F} {S T : V → Prop} (sub : ∀ x, S x → T x) :
    ∀ x, survive bad f S x → survive bad f T x :=
  fun x hx => ⟨sub x hx.1, hx.2⟩

/-- One-step fault-and-rebuild transition on population sets. -/
def stepRegen (S : V → Prop) (f : F) : V → Prop :=
  regenOne H (survive bad f S)

/-- Full-closure fault-and-rebuild transition on population sets (`Lfp` rebuild). -/
def closureRegen (S : V → Prop) (f : F) : V → Prop :=
  closure H (survive bad f S)

def runOneStep (S : V → Prop) : List F → V → Prop
  | [] => S
  | f :: fs => runOneStep (stepRegen H bad S f) fs

def runClosure (S : V → Prop) : List F → V → Prop
  | [] => S
  | f :: fs => runClosure (closureRegen H bad S f) fs

/-- Population-level operator for one-step persistence under arbitrary faults `f : F`. -/
def oneStepOp (K : (V → Prop) → Prop) (S : V → Prop) : Prop :=
  (∃ v, S v) ∧ ∀ f, K (stepRegen H bad S f)

theorem oneStepOpMono : MonotoneOp (oneStepOp H bad) :=
  fun _ _ sub _ ⟨inh, next⟩ => ⟨inh, fun f => sub _ (next f)⟩

/-- Greatest fixed point (`Gfp`) of one-step persistence under correlated faults. -/
def oneStepKernel : (V → Prop) → Prop :=
  Gfp (oneStepOp H bad)

/-- Population-level operator for full-closure persistence (nested `Lfp` inside `Gfp`). -/
def regenOp (K : (V → Prop) → Prop) (S : V → Prop) : Prop :=
  (∃ v, S v) ∧ ∀ f, K (closureRegen H bad S f)

theorem regenOpMono : MonotoneOp (regenOp H bad) :=
  fun _ _ sub _ ⟨inh, next⟩ => ⟨inh, fun f => sub _ (next f)⟩

/-- Self-regenerating viability kernel: `Gfp` over correlated faults of `Lfp` rebuild closure. -/
def regenKernel : (V → Prop) → Prop :=
  Gfp (regenOp H bad)

theorem oneStepKernelIffPersists (S : V → Prop) :
    oneStepKernel H bad S ↔ ∀ fs, ∃ v, runOneStep H bad S fs v := by
  constructor
  · intro ok fs
    induction fs generalizing S with
    | nil => exact (gfpPostfixed (oneStepOpMono H bad) S ok).1
    | cons f fs ih => exact ih _ ((gfpPostfixed (oneStepOpMono H bad) S ok).2 f)
  · intro all
    refine gfpGreatest (F := oneStepOp H bad)
      (K := fun T => ∀ fs, ∃ v, runOneStep H bad T fs v) ?_ S all
    intro T hT
    exact ⟨hT [], fun f fs => hT (f :: fs)⟩

theorem regenKernelIffPersists (S : V → Prop) :
    regenKernel H bad S ↔ ∀ fs, ∃ v, runClosure H bad S fs v := by
  constructor
  · intro ok fs
    induction fs generalizing S with
    | nil => exact (gfpPostfixed (regenOpMono H bad) S ok).1
    | cons f fs ih => exact ih _ ((gfpPostfixed (regenOpMono H bad) S ok).2 f)
  · intro all
    refine gfpGreatest (F := regenOp H bad)
      (K := fun T => ∀ fs, ∃ v, runClosure H bad T fs v) ?_ S all
    intro T hT
    exact ⟨hT [], fun f fs => hT (f :: fs)⟩

theorem regenKernelMono {S T : V → Prop} (sub : ∀ x, S x → T x)
    (ok : regenKernel H bad S) : regenKernel H bad T := by
  have lift : ∀ fs (A B : V → Prop), (∀ x, A x → B x) →
      ∀ y, runClosure H bad A fs y → runClosure H bad B fs y := by
    intro fs
    induction fs with
    | nil => exact fun _ _ h y hy => h y hy
    | cons f fs ih =>
      intro A B h
      exact ih _ _ (closureMono H (surviveMono bad h))
  refine (regenKernelIffPersists H bad T).mpr fun fs => ?_
  obtain ⟨v, hv⟩ := (regenKernelIffPersists H bad S).mp ok fs
  exact ⟨v, lift fs S T sub v hv⟩

/-- One-step persistence always implies full-closure persistence. -/
theorem oneStepImpliesRegen (S : V → Prop) (ok : oneStepKernel H bad S) :
    regenKernel H bad S := by
  have lift : ∀ fs (A B : V → Prop), (∀ x, A x → B x) →
      ∀ y, runOneStep H bad A fs y → runClosure H bad B fs y := by
    intro fs
    induction fs with
    | nil => exact fun _ _ h y hy => h y hy
    | cons f fs ih =>
      intro A B h
      refine ih _ _ fun y hy => ?_
      exact regenOneSubClosure H (regenOneMono H (surviveMono bad h) y hy)
  refine (regenKernelIffPersists H bad S).mpr fun fs => ?_
  obtain ⟨v, hv⟩ := (oneStepKernelIffPersists H bad S).mp ok fs
  exact ⟨v, lift fs S S (fun _ => id) v hv⟩

end CorrelatedFaults

/-! ## 3. Subsumption of `Lineage.SingleHit` and Conjunctive Rules -/

section Subsumption
variable {V : Type u}

/-- Embed any unary reproduction graph `R` into `Hypergraph V` via singleton prerequisites. -/
def ofUnary (R : V → V → Prop) : Hypergraph V where
  rule reqs y := ∃ x, R x y ∧ reqs x ∧ ∀ z, reqs z → z = x

theorem rebuildStepUnaryIff (R : V → V → Prop) (S : V → Prop) (y : V) :
    rebuildStep (ofUnary R) S y ↔ ∃ x, S x ∧ R x y := by
  constructor
  · rintro ⟨reqs, ⟨x, hxy, hrx, _⟩, hall⟩
    exact ⟨x, hall x hrx, hxy⟩
  · rintro ⟨x, hsx, hxy⟩
    exact ⟨fun z => z = x, ⟨x, hxy, rfl, fun _ h => h⟩, fun z hz => hz ▸ hsx⟩

/-- Single-node fault mask matching `Lineage.SingleHit.process`. -/
def singleBad [DecidableEq V] (h x : V) : Bool :=
  decide (x = h)

theorem singleBadFalseIff [DecidableEq V] (h x : V) :
    singleBad h x = false ↔ x ≠ h := by
  unfold singleBad
  by_cases eq : x = h
  · rw [decide_eq_true eq]
    exact ⟨fun b => Bool.noConfusion b, fun ne => (ne eq).elim⟩
  · rw [decide_eq_false eq]
    exact ⟨fun _ => eq, fun _ => rfl⟩

theorem stepRegenUnaryIff [DecidableEq V] (R : V → V → Prop) (S : V → Prop) (h y : V) :
    stepRegen (ofUnary R) singleBad S h y ↔
      Lineage.step (SingleHit.process R) S h y := by
  constructor
  · rintro (⟨hsy, hbad⟩ | hr)
    · exact ⟨y, hsy, (singleBadFalseIff h y).mp hbad, .inl rfl⟩
    · obtain ⟨x, ⟨hsx, hbad⟩, hxy⟩ := (rebuildStepUnaryIff R _ y).mp hr
      exact ⟨x, hsx, (singleBadFalseIff h x).mp hbad, .inr hxy⟩
  · rintro ⟨x, hsx, hne, hxy | hxy⟩
    · subst y
      exact .inl ⟨hsx, (singleBadFalseIff h x).mpr hne⟩
    · exact .inr ((rebuildStepUnaryIff R _ y).mpr ⟨x, ⟨hsx, (singleBadFalseIff h x).mpr hne⟩, hxy⟩)

/-- Exact subsumption: `Lineage.SingleHit` persistence is identically the one-step
hypergraph viability kernel on singleton hyperedges with single-node faults. -/
theorem subsumesSingleHit [DecidableEq V] (R : V → V → Prop) (S : V → Prop) :
    oneStepKernel (ofUnary R) singleBad S ↔ Lineage.persists (SingleHit.process R) S := by
  have eqRun : ∀ fs (A B : V → Prop), (∀ x, A x ↔ B x) →
      ∀ y, runOneStep (ofUnary R) singleBad A fs y ↔ Lineage.run (SingleHit.process R) B fs y := by
    intro fs
    induction fs with
    | nil => exact fun _ _ eq y => eq y
    | cons f fs ih =>
      intro A B eq
      refine ih _ _ fun z => (stepRegenUnaryIff R A f z).trans ?_
      constructor
      · rintro ⟨x, hx, st⟩
        exact ⟨x, (eq x).mp hx, st⟩
      · rintro ⟨x, hx, st⟩
        exact ⟨x, (eq x).mpr hx, st⟩
  refine (oneStepKernelIffPersists (ofUnary R) singleBad S).trans ?_
  constructor
  · intro ok fs
    obtain ⟨v, hv⟩ := ok fs
    exact ⟨v, (eqRun fs S S (fun _ => Iff.rfl) v).mp hv⟩
  · intro ok fs
    obtain ⟨v, hv⟩ := ok fs
    exact ⟨v, (eqRun fs S S (fun _ => Iff.rfl) v).mpr hv⟩

/-- Conjunctive two-input hyperedge (e.g., source + toolchain → artifact, or 2-neighbor firing). -/
def pairReq (a b : V) : V → Prop := fun z => z = a ∨ z = b

theorem pairReqIff {a b : V} {S : V → Prop} :
    (∀ z, pairReq a b z → S z) ↔ S a ∧ S b :=
  ⟨fun h => ⟨h a (.inl rfl), h b (.inr rfl)⟩,
   fun ⟨ha, hb⟩ _ hz => hz.elim (fun e => e ▸ ha) (fun e => e ▸ hb)⟩

end Subsumption

/-! ## 4. Shared-Cut Collapse vs Disjoint-Support Persistence -/

section SharedCut
variable {V : Type u} {F : Type v}
variable (H : Hypergraph V) (bad : F → V → Bool)

/-- Component `c` cannot be rebuilt from any subset that lacks `c`. -/
def Unrebuildable (c : V) : Prop :=
  ∀ reqs, H.rule reqs c → reqs c

/-- Component `y` depends on `c` in every hyperedge capable of rebuilding `y`. -/
def DependsOn (c y : V) : Prop :=
  ∀ reqs, H.rule reqs y → reqs c

/-- Once an unrebuildable cut `c` is absent, no amount of `Lfp` closure can recreate `c`. -/
theorem absentCutStaysAbsent {c : V} (unreb : Unrebuildable H c) {S : V → Prop}
    (gone : ¬ S c) : ¬ closure H S c := by
  intro hc
  exact closureElim H (K := fun x => x ≠ c)
    (fun x hx eq => gone (eq ▸ hx))
    (fun y ⟨reqs, hrule, hall⟩ eq => by
      subst y
      exact hall c (unreb reqs hrule) rfl)
    c hc rfl

/-- When `c` is absent and unrebuildable, no dependent `y` can be rebuilt from scratch. -/
theorem absentCutBlocksDependent {c y : V} (unreb : Unrebuildable H c)
    (dep : DependsOn H c y) {S : V → Prop} (goneC : ¬ S c) (goneY : ¬ S y) :
    ¬ closure H S y := by
  intro hy
  exact closureElim H (K := fun x => x ≠ c ∧ x ≠ y)
    (fun x hx => ⟨fun eq => goneC (eq ▸ hx), fun eq => goneY (eq ▸ hx)⟩)
    (fun z ⟨reqs, hrule, hall⟩ =>
      ⟨fun eq => by
         subst z
         exact (hall c (unreb reqs hrule)).1 rfl,
       fun eq => by
         subst z
         exact (hall c (dep reqs hrule)).1 rfl⟩)
    y hy |>.2 rfl

/-- **Shared-Cut Collapse Theorem**: if an unrebuildable cut `c` is killed by fault `f₀`,
and every artifact in a route family `R` depends on `c` and is killed by a second fault `f₁`,
then after `[f₀, f₁]` both `c` and the entire route family `R` are absent
(even if `f₁` never hits `c`). -/
theorem sharedCutCollapse {c : V} {R : V → Prop} (unreb : Unrebuildable H c)
    (deps : ∀ y, R y → DependsOn H c y)
    {f₀ f₁ : F} (hitC : bad f₀ c = true) (hitR : ∀ y, R y → bad f₁ y = true)
    (S : V → Prop) :
    ¬ runClosure H bad S [f₀, f₁] c ∧ ∀ y, R y → ¬ runClosure H bad S [f₀, f₁] y := by
  have noC0 : ¬ survive bad f₀ S c := fun h => Bool.noConfusion (hitC.symm.trans h.2)
  have after0 : ¬ closureRegen H bad S f₀ c := absentCutStaysAbsent H unreb noC0
  have noC1 : ¬ survive bad f₁ (closureRegen H bad S f₀) c := fun h => after0 h.1
  refine ⟨absentCutStaysAbsent H unreb noC1, fun y hy => ?_⟩
  have noY1 : ¬ survive bad f₁ (closureRegen H bad S f₀) y :=
    fun h => Bool.noConfusion ((hitR y hy).symm.trans h.2)
  exact absentCutBlocksDependent H unreb (deps y hy) noC1 noY1

/-- General sufficiency for disjoint-support regeneration: if `S` contains a subset
whose fault-survivors always regenerate back into a nonempty invariant family `I`,
then `S` lies in `regenKernel H bad`. -/
theorem disjointSupportPersists {I : (V → Prop) → Prop}
    (nonempty : ∀ T, I T → ∃ v, T v)
    (restore : ∀ T, I T → ∀ f, I (closureRegen H bad T f))
    {S : V → Prop} (init : I S) : regenKernel H bad S :=
  gfpGreatest (F := regenOp H bad) (K := I) (fun T hT => ⟨nonempty T hT, restore T hT⟩) S init

end SharedCut

/-! ### Concrete Separation: Shared-Cut Collapse vs Disjoint-Support Persistence -/

namespace SharedCutContrast

inductive Node where
  | kernel
  | routeA
  | routeB
  deriving DecidableEq

/-- Both `routeA` and `routeB` can regenerate each other, *provided* the shared `kernel`
is present. `kernel` itself has no rebuild rule. -/
def sharedH : Hypergraph Node where
  rule reqs y := match y with
    | .kernel => False
    | .routeA => (reqs .kernel ∧ reqs .routeB) ∧ ∀ z, reqs z → z = .kernel ∨ z = .routeB
    | .routeB => (reqs .kernel ∧ reqs .routeA) ∧ ∀ z, reqs z → z = .kernel ∨ z = .routeA

/-- Under faults that spare `kernel`, every single-node fault is repaired in 1 step! -/
theorem sharedHRepairsRouteFaults (f : Node) (notK : f ≠ .kernel) (y : Node) :
    closureRegen sharedH singleBad (fun _ => True) f y := by
  have survK : survive singleBad f (fun _ => True) .kernel :=
    ⟨True.intro, (singleBadFalseIff f .kernel).mpr (Ne.symm notK)⟩
  cases y with
  | kernel => exact closureBase sharedH survK
  | routeA =>
    cases f with
    | kernel => exact (notK rfl).elim
    | routeB => exact closureBase sharedH ⟨True.intro, rfl⟩
    | routeA =>
      refine closureStep sharedH ⟨pairReq .kernel .routeB, ?_, ?_⟩
      · exact ⟨⟨.inl rfl, .inr rfl⟩, fun _ h => h⟩
      · exact (pairReqIff).mpr ⟨closureBase sharedH survK,
          closureBase sharedH ⟨True.intro, rfl⟩⟩
  | routeB =>
    cases f with
    | kernel => exact (notK rfl).elim
    | routeA => exact closureBase sharedH ⟨True.intro, rfl⟩
    | routeB =>
      refine closureStep sharedH ⟨pairReq .kernel .routeA, ?_, ?_⟩
      · exact ⟨⟨.inl rfl, .inr rfl⟩, fun _ h => h⟩
      · exact (pairReqIff).mpr ⟨closureBase sharedH survK,
          closureBase sharedH ⟨True.intro, rfl⟩⟩

/-- Yet under unrestricted single-node faults, `[kernel, routeA, routeB]` extinguishes
the entire system, so `¬ regenKernel sharedH singleBad (fun _ => True)`. -/
theorem sharedHCollapses : ¬ regenKernel sharedH singleBad (fun _ => True) := by
  intro ok
  obtain ⟨v, hv⟩ := (regenKernelIffPersists sharedH singleBad (fun _ => True)).mp ok
    [.kernel, .routeA, .routeB]
  have unreb : Unrebuildable sharedH .kernel := fun _ h => False.elim h
  have depA : DependsOn sharedH .kernel .routeA := fun _ h => h.1.1
  have depB : DependsOn sharedH .kernel .routeB := fun _ h => h.1.1
  have step1 : ¬ runClosure sharedH singleBad (fun _ => True) [.kernel] .kernel :=
    absentCutStaysAbsent sharedH unreb (fun h => Bool.noConfusion h.2)
  have step2K : ¬ runClosure sharedH singleBad (fun _ => True) [.kernel, .routeA] .kernel :=
    absentCutStaysAbsent sharedH unreb (fun h => step1 h.1)
  have step2A : ¬ runClosure sharedH singleBad (fun _ => True) [.kernel, .routeA] .routeA :=
    absentCutBlocksDependent sharedH unreb depA
      (fun h => step1 h.1) (fun h => Bool.noConfusion h.2)
  have noK3 : ¬ survive singleBad .routeB
      (runClosure sharedH singleBad (fun _ => True) [.kernel, .routeA]) .kernel :=
    fun h => step2K h.1
  have noA3 : ¬ survive singleBad .routeB
      (runClosure sharedH singleBad (fun _ => True) [.kernel, .routeA]) .routeA :=
    fun h => step2A h.1
  have noB3 : ¬ survive singleBad .routeB
      (runClosure sharedH singleBad (fun _ => True) [.kernel, .routeA]) .routeB :=
    fun h => Bool.noConfusion h.2
  cases v with
  | kernel => exact absentCutStaysAbsent sharedH unreb noK3 hv
  | routeA => exact absentCutBlocksDependent sharedH unreb depA noK3 noA3 hv
  | routeB => exact absentCutBlocksDependent sharedH unreb depB noK3 noB3 hv

/-- Disjoint-support hypergraph: `routeA` and `routeB` regenerate each other directly
without sharing an unrebuildable cut `kernel`. -/
def disjointH : Hypergraph Node where
  rule reqs y := match y with
    | .kernel => False
    | .routeA => reqs .routeB ∧ ∀ z, reqs z → z = .routeB
    | .routeB => reqs .routeA ∧ ∀ z, reqs z → z = .routeA

theorem disjointHPersists : regenKernel disjointH singleBad (fun _ => True) := by
  refine disjointSupportPersists disjointH singleBad
    (I := fun T => T .routeA ∧ T .routeB)
    (fun _ h => ⟨.routeA, h.1⟩) ?_ ⟨True.intro, True.intro⟩
  intro T ⟨hA, hB⟩ f
  cases f with
  | kernel =>
    exact ⟨closureBase disjointH ⟨hA, rfl⟩, closureBase disjointH ⟨hB, rfl⟩⟩
  | routeA =>
    have sB : closure disjointH (survive singleBad .routeA T) .routeB :=
      closureBase disjointH ⟨hB, rfl⟩
    refine ⟨closureStep disjointH ⟨fun z => z = .routeB, ⟨rfl, fun _ e => e⟩,
      fun _ e => e ▸ sB⟩, sB⟩
  | routeB =>
    have sA : closure disjointH (survive singleBad .routeB T) .routeA :=
      closureBase disjointH ⟨hA, rfl⟩
    refine ⟨sA, closureStep disjointH ⟨fun z => z = .routeA, ⟨rfl, fun _ e => e⟩,
      fun _ e => e ▸ sA⟩⟩

end SharedCutContrast

/-! ## 5. With a capacity limit, more available types can end persistence

`Lineage.SingleHit.residualIff` proves that under unbounded spawning, making more types
available never reduces persistence. Here we define a finite-capacity competitive
reproduction process (`cap = 2`) where a generative pair `(a, b)` persists forever when
only `K = {a, b}` is available, yet goes extinct in 3 shocks when the mask is widened to
admit a higher-priority sterile competitor `fast` that crowds out `b` after a shock. -/

namespace CapacityCrowding

inductive Ver where
  | a
  | b
  | fast
  deriving DecidableEq

/-- Underlying reproduction edges: `a ↔ b` is a generative pair; `a` and `b` also spawn
a fast-growing sterile variant `fast` (which produces no distinct offspring). -/
def R (x y : Ver) : Prop :=
  match x with
  | .a => y = .b ∨ y = .fast
  | .b => y = .a ∨ y = .fast
  | .fast => False

/-- Competitive priority order for filling `cap = 2` slots: survivors first, then among
offspring `fast` outcompetes `a` and `b` when available under mask `M`. -/
def children (M : Ver → Bool) (x : Ver) : List Ver :=
  let raw : List Ver := match x with
    | .a => [.fast, .b]
    | .b => [.fast, .a]
    | .fast => []
  raw.filter M

def appendUnique (xs : List Ver) : List Ver → List Ver
  | [] => xs
  | y :: ys =>
    if xs.contains y then appendUnique xs ys else appendUnique (xs ++ [y]) ys

/-- One round at carrying capacity `cap = 2`: mask `M` filters available variants,
shock `h` removes all copies of `h`, and survivors fill remaining slots up to `2`
in priority order (`fast` before `a`/`b`). -/
def capStep (M : Ver → Bool) (pop : List Ver) (h : Ver) : List Ver :=
  let surv := (pop.filter M).filter (fun x => decide (x ≠ h))
  let pool := surv.foldl (fun acc x => appendUnique acc (children M x)) surv
  pool.take 2

def capRun (M : Ver → Bool) (pop : List Ver) : List Ver → List Ver
  | [] => pop
  | h :: hs => capRun M (capStep M pop h) hs

def capPersists (M : Ver → Bool) (pop : List Ver) : Prop :=
  ∀ hs, capRun M pop hs ≠ []

/-- Restricted mask `K = {a, b}` (only the generative pair is available). -/
def maskK : Ver → Bool
  | .a => true
  | .b => true
  | .fast => false

/-- Widened mask `full = {a, b, fast}` strictly contains `maskK`. -/
def maskFull : Ver → Bool := fun _ => true

theorem maskKSubFull (v : Ver) : maskK v = true → maskFull v = true :=
  fun _ => rfl

private theorem capStepK (h : Ver) :
    capStep maskK [.a, .b] h = [.a, .b] ∨ capStep maskK [.a, .b] h = [.b, .a] := by
  cases h with
  | a => exact .inr rfl
  | b => exact .inl rfl
  | fast => exact .inl rfl

private theorem capStepKSwap (h : Ver) :
    capStep maskK [.b, .a] h = [.a, .b] ∨ capStep maskK [.b, .a] h = [.b, .a] := by
  cases h with
  | a => exact .inr rfl
  | b => exact .inl rfl
  | fast => exact .inr rfl

/-- Under the smaller availability mask `K = {a, b}`, the pair `[a, b]` persists forever. -/
theorem persistsUnderRestrictedMask : capPersists maskK [.a, .b] := by
  have inv : ∀ hs (pop : List Ver), (pop = [.a, .b] ∨ pop = [.b, .a]) →
      capRun maskK pop hs ≠ [] := by
    intro hs
    induction hs with
    | nil =>
      rintro pop (rfl | rfl) h
      · cases h
      · cases h
    | cons h hs ih =>
      rintro pop (rfl | rfl)
      · exact ih _ (capStepK h)
      · exact ih _ (capStepKSwap h)
  intro hs
  exact inv hs [.a, .b] (.inl rfl)

/-- Under the strictly wider availability mask `maskFull`, the exact same starting
population `[a, b]` is extinguished in 3 shocks `[b, a, fast]` because `fast` crowds out `b`
at capacity `cap = 2`. -/
theorem extinctUnderWiderMask : capRun maskFull [.a, .b] [.b, .a, .fast] = [] := rfl

theorem crowdingRefutesMonotonicity :
    (∀ v, maskK v = true → maskFull v = true) ∧
    capPersists maskK [.a, .b] ∧
    ¬ capPersists maskFull [.a, .b] :=
  ⟨maskKSubFull, persistsUnderRestrictedMask, fun h => h [.b, .a, .fast] extinctUnderWiderMask⟩

end CapacityCrowding

end Dao.Alignment.Theory.HypergraphRegen
