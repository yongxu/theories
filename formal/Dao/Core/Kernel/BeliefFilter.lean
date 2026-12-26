import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Belief Filtering, History-Lossless Criterion, Coarsest Probe & Irreversible Deadlines

**Main theorem.** `safePolicyIffWinningBelief`: an initial belief set belongs to `WinningBelief` for an explicit belief-based action selector if and only if the induced observation-history policy preserves `safe`.

**Proved inside this model:**
1. **Belief filtering & exact Galois adjunction:** `BeliefSet`, `SubBelief`, `SameBelief`,
   `ObsStep`, `beliefNext`, `beliefFrom`, `beliefAlong`, `ObsRun`, `memBeliefAlongIffObsRun`,
   `postBelief`, `preObs`, and `beliefForwardPostSubIffPre`.
2. **History-lossless criterion & concrete witnesses:** `obsFiber`, `RevFiberComm`,
   `FullFiberUpdate`, `historyLosslessIff`, `historyLosslessAlongRun`,
   two-state strict separation between `FiberLift` and `RevFiberComm`
   (`revFiberCommNotFiberLift`, `fiberLiftNotRevFiberComm`), and the concrete
   "reveal zero / reveal one -> choose now" witness (`historyDropBreaksSafetyWitness`)
   showing a history-aware policy wins while every step-indexed memoryless policy fails.
3. **Explicit belief safety certificate:** `ExplicitBeliefPolicy`,
   `AdmissibleAct`, `BeliefGuardOp`, `WinningBelief` (via `Fixpoint.Gfp`),
   `beliefAtHist`, `obsPolicyFromBelief`, `memBeliefAtHistIffObsRun`,
   `winningBeliefGfpSafe`, `safePolicyFromWinningBelief`, and `safePolicyIffWinningBelief`.
4. **Coarsest separating probe for a given decidable target & irreversible deadline witness:**
   `extendObs`, `Refines`,
   `CoarsestProbe`, `coarsestProbeOfDecidable`, `coarsestProbeMinimal`,
   `coarsestProbeSeparatesSplit`, and `deadlineIrreversibleWitness`.

**External assumptions & scope:**
- Carrier-polymorphic relational transition systems with observation readouts.
- Strictly constructive, built over `Init` only.
-/

namespace Dao.Core.Kernel.BeliefFilter

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint

universe u v w z

/-! ## 0. Constructive List Helpers (avoiding `Init` extensionality lemmas) -/

private theorem listAppendNil {α : Type w} : ∀ xs : List α, xs ++ [] = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (listAppendNil xs)

private theorem listAppendAssoc {α : Type w} :
    ∀ xs ys zs : List α, (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (listAppendAssoc xs ys zs)

private theorem listReverseAuxEq {α : Type w} :
    ∀ (xs acc : List α), List.reverseAux xs acc = List.reverseAux xs [] ++ acc
  | [], _ => rfl
  | x :: xs, acc =>
    (listReverseAuxEq xs (x :: acc)).trans
      ((listAppendAssoc (List.reverseAux xs []) [x] acc).symm.trans
        (congrArg (· ++ acc) (listReverseAuxEq xs [x]).symm))

private theorem listReverseCons {α : Type w} (x : α) (xs : List α) :
    (x :: xs).reverse = xs.reverse ++ [x] :=
  listReverseAuxEq xs [x]

private theorem listReverseAppend {α : Type w} :
    ∀ xs ys : List α, (xs ++ ys).reverse = ys.reverse ++ xs.reverse
  | [], ys => (listAppendNil ys.reverse).symm
  | x :: xs, ys =>
    (listReverseCons x (xs ++ ys)).trans
      ((congrArg (· ++ [x]) (listReverseAppend xs ys)).trans
        ((listAppendAssoc ys.reverse xs.reverse [x]).trans
          (congrArg (ys.reverse ++ ·) (listReverseCons x xs).symm)))

private theorem listReverseReverse {α : Type w} : ∀ xs : List α, xs.reverse.reverse = xs
  | [] => rfl
  | x :: xs =>
    (congrArg List.reverse (listReverseCons x xs)).trans
      ((listReverseAppend xs.reverse [x]).trans
        (congrArg (x :: ·) (listReverseReverse xs)))

/-! ## 1. Belief Filtering & Exact Galois Adjunction -/

/-- A belief state over state carrier `S`: the predicate of currently compatible states. -/
abbrev BeliefSet (S : Type u) : Type u := S → Prop

/-- Subset ordering on belief sets. -/
def SubBelief {S : Type u} (B₁ B₂ : BeliefSet S) : Prop :=
  ∀ s, B₁ s → B₂ s

/-- Pointwise extensional equivalence of belief sets (avoids `funext`/`propext`). -/
def SameBelief {S : Type u} (B₁ B₂ : BeliefSet S) : Prop :=
  ∀ s, B₁ s ↔ B₂ s

theorem subBeliefRefl {S : Type u} (B : BeliefSet S) : SubBelief B B :=
  fun _ h => h

theorem subBeliefTrans {S : Type u} {B₁ B₂ B₃ : BeliefSet S}
    (h₁₂ : SubBelief B₁ B₂) (h₂₃ : SubBelief B₂ B₃) : SubBelief B₁ B₃ :=
  fun s h => h₂₃ s (h₁₂ s h)

theorem sameBeliefRefl {S : Type u} (B : BeliefSet S) : SameBelief B B :=
  fun _ => Iff.rfl

theorem sameBeliefSymm {S : Type u} {B₁ B₂ : BeliefSet S}
    (h : SameBelief B₁ B₂) : SameBelief B₂ B₁ :=
  fun s => (h s).symm

theorem sameBeliefTrans {S : Type u} {B₁ B₂ B₃ : BeliefSet S}
    (h₁₂ : SameBelief B₁ B₂) (h₂₃ : SameBelief B₂ B₃) : SameBelief B₁ B₃ :=
  fun s => (h₁₂ s).trans (h₂₃ s)

/-- Non-empty belief predicate. -/
def NonemptyBelief {S : Type u} (B : BeliefSet S) : Prop :=
  ∃ s, B s

/-- Action-labelled transition system equipped with an observation readout `obs`. -/
structure ObsStep (S : Type u) (A : Type v) (O : Type w) where
  step : S → A → S → Prop
  obs : S → O

/-- Forget observations to recover the underlying `Unfolding.Process`. -/
def ObsStep.toProcess {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) : Process S A :=
  ⟨G.step⟩

/-- Forward belief update after executing action `a` and receiving observation `o`. -/
def beliefNext {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B : BeliefSet S) (a : A) (o : O) : BeliefSet S :=
  fun s' => G.obs s' = o ∧ ∃ s, B s ∧ G.step s a s'

theorem beliefNextMono {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) {B₁ B₂ : BeliefSet S} (hSub : SubBelief B₁ B₂)
    (a : A) (o : O) : SubBelief (beliefNext G B₁ a o) (beliefNext G B₂ a o) :=
  fun _ ⟨hObs, s, hB, hStep⟩ => ⟨hObs, s, hSub s hB, hStep⟩

theorem beliefNextCongr {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) {B₁ B₂ : BeliefSet S} (hEq : SameBelief B₁ B₂)
    (a : A) (o : O) : SameBelief (beliefNext G B₁ a o) (beliefNext G B₂ a o) :=
  fun _ =>
    ⟨fun ⟨hObs, s, hB, hStep⟩ => ⟨hObs, s, (hEq s).mp hB, hStep⟩,
     fun ⟨hObs, s, hB, hStep⟩ => ⟨hObs, s, (hEq s).mpr hB, hStep⟩⟩

theorem beliefNonemptyOfBeliefNextNonempty {S : Type u} {A : Type v} {O : Type w}
    {G : ObsStep S A O} {B : BeliefSet S} {a : A} {o : O}
    (hNe : NonemptyBelief (beliefNext G B a o)) : NonemptyBelief B :=
  match hNe with
  | ⟨_, _, s, hB, _⟩ => ⟨s, hB⟩

/-- Pure observation-history policy mapping observed history `List O` to an action. -/
abbrev ObsPolicy (O : Type w) (A : Type v) : Type (max w v) :=
  List O → A

/-- Recursive belief update starting from prefix `pre` and belief `B` along suffix `rest`. -/
def beliefFrom {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (π : ObsPolicy O A) :
    List O → BeliefSet S → List O → BeliefSet S
  | _, B, [] => B
  | pre, B, o :: rest => beliefFrom G π (pre ++ [o]) (beliefNext G B (π pre) o) rest

/-- Belief state accumulated along observation history `hist` from initial belief `B₀` under `π`. -/
def beliefAlong {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (π : ObsPolicy O A) (hist : List O) : BeliefSet S :=
  beliefFrom G π [] B₀ hist

theorem beliefFromCongr {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (π : ObsPolicy O A) :
    ∀ (xs pre : List O) {B₁ B₂ : BeliefSet S},
      SameBelief B₁ B₂ → SameBelief (beliefFrom G π pre B₁ xs) (beliefFrom G π pre B₂ xs)
  | [], _, _, _, hEq => hEq
  | o :: xs, pre, _, _, hEq =>
    beliefFromCongr G π xs (pre ++ [o]) (beliefNextCongr G hEq (π pre) o)

theorem beliefFromAppend {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (π : ObsPolicy O A) :
    ∀ (xs ys pre : List O) (B : BeliefSet S),
      beliefFrom G π pre B (xs ++ ys) =
        beliefFrom G π (pre ++ xs) (beliefFrom G π pre B xs) ys
  | [], ys, pre, B => by
    show beliefFrom G π pre B ys = beliefFrom G π (pre ++ []) B ys
    exact congrArg (fun p => beliefFrom G π p B ys) (listAppendNil pre).symm
  | o :: xs, ys, pre, B => by
    show beliefFrom G π (pre ++ [o]) (beliefNext G B (π pre) o) (xs ++ ys) =
      beliefFrom G π (pre ++ (o :: xs))
        (beliefFrom G π (pre ++ [o]) (beliefNext G B (π pre) o) xs) ys
    have hStep := beliefFromAppend G π xs ys (pre ++ [o]) (beliefNext G B (π pre) o)
    have hAssoc : (pre ++ [o]) ++ xs = pre ++ (o :: xs) := listAppendAssoc pre [o] xs
    exact hStep.trans (congrArg (fun p =>
      beliefFrom G π p (beliefFrom G π (pre ++ [o]) (beliefNext G B (π pre) o) xs) ys) hAssoc)

theorem beliefAlongNil {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (π : ObsPolicy O A) :
    beliefAlong G B₀ π [] = B₀ := rfl

theorem beliefAlongSnoc {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (π : ObsPolicy O A)
    (hist : List O) (o : O) :
    beliefAlong G B₀ π (hist ++ [o]) =
      beliefNext G (beliefAlong G B₀ π hist) (π hist) o := by
  have h := beliefFromAppend G π hist [o] [] B₀
  have hNil : ([] : List O) ++ hist = hist := List.nil_append hist
  exact h.trans (congrArg (fun p => beliefNext G (beliefFrom G π [] B₀ hist) (π p) o) hNil)

/-- Admissible execution relation under observation-history policy `π` from initial belief `B₀`. -/
inductive ObsRun {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (π : ObsPolicy O A) :
    List O → S → Prop where
  | init {s₀ : S} : B₀ s₀ → ObsRun G B₀ π [] s₀
  | step {hist : List O} {s s' : S} :
      ObsRun G B₀ π hist s → G.step s (π hist) s' →
      ObsRun G B₀ π (hist ++ [G.obs s']) s'

private theorem listRevInd {α : Type w} (motive : List α → Prop)
    (hNil : motive [])
    (hSnoc : ∀ (xs : List α) (x : α), motive xs → motive (xs ++ [x])) :
    ∀ xs : List α, motive xs := by
  have aux : ∀ (rev : List α) (acc : List α),
      (∀ (ys : List α), motive ys → motive (ys ++ rev.reverse)) := by
    intro rev
    induction rev with
    | nil =>
      intro _ ys hys
      exact Eq.subst (motive := motive) (listAppendNil ys).symm hys
    | cons a rs ih =>
      intro acc ys hys
      have h1 : motive (ys ++ rs.reverse) := ih acc ys hys
      have h2 : motive ((ys ++ rs.reverse) ++ [a]) := hSnoc (ys ++ rs.reverse) a h1
      have hEq : (ys ++ rs.reverse) ++ [a] = ys ++ (a :: rs).reverse :=
        (listAppendAssoc ys rs.reverse [a]).trans
          (congrArg (ys ++ ·) (listReverseCons a rs).symm)
      exact Eq.subst (motive := motive) hEq h2
  intro xs
  have h0 : motive ([] ++ xs.reverse.reverse) := aux xs.reverse [] [] hNil
  have hEq : ([] : List α) ++ xs.reverse.reverse = xs := listReverseReverse xs
  exact Eq.subst (motive := motive) hEq h0

/-- Exact run semantics of recursive belief filtering: a state belongs to `beliefAlong`
after `hist` iff it is reached by an admissible `ObsRun` emitting `hist`. -/
theorem memBeliefAlongIffObsRun {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (π : ObsPolicy O A)
    (hist : List O) (s : S) :
    beliefAlong G B₀ π hist s ↔ ObsRun G B₀ π hist s :=
  ⟨by
    have hFwd : ∀ h : List O, ∀ x : S, beliefAlong G B₀ π h x → ObsRun G B₀ π h x :=
      listRevInd (fun h => ∀ x : S, beliefAlong G B₀ π h x → ObsRun G B₀ π h x)
        (fun _ hx => .init hx)
        (fun pre o ih x hx => by
          have hx' : beliefNext G (beliefAlong G B₀ π pre) (π pre) o x :=
            Eq.subst (motive := fun B => B x) (beliefAlongSnoc G B₀ π pre o) hx
          exact match hx' with
            | ⟨hObs, prev, hPrev, hStep⟩ =>
              Eq.subst (motive := fun oo => ObsRun G B₀ π (pre ++ [oo]) x) hObs
                (.step (ih prev hPrev) hStep))
    exact hFwd hist s,
   fun hRun => by
    induction hRun with
    | init hs₀ => exact hs₀
    | @step pre prev cur _ hStep ih =>
      have hMem : beliefNext G (beliefAlong G B₀ π pre) (π pre) (G.obs cur) cur :=
        ⟨rfl, prev, ih, hStep⟩
      exact Eq.subst (motive := fun B => B cur) (beliefAlongSnoc G B₀ π pre (G.obs cur)).symm hMem⟩

/-- Forward post-image operator restricted to observation `o` (alias of `beliefNext`). -/
def postBelief {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) (B : BeliefSet S) : BeliefSet S :=
  beliefNext G B a o

/-- Backward weakest-precondition operator for action `a` conditioned on reading `o`. -/
def preObs {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) (X : BeliefSet S) : BeliefSet S :=
  fun s => ∀ s', G.step s a s' → G.obs s' = o → X s'

theorem postBeliefMono {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) {B₁ B₂ : BeliefSet S}
    (hSub : SubBelief B₁ B₂) : SubBelief (postBelief G a o B₁) (postBelief G a o B₂) :=
  beliefNextMono G hSub a o

theorem preObsMono {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) {X₁ X₂ : BeliefSet S}
    (hSub : SubBelief X₁ X₂) : SubBelief (preObs G a o X₁) (preObs G a o X₂) :=
  fun _ hPre s' hStep hObs => hSub s' (hPre s' hStep hObs)

/-- **Mother Law 1 (Exact Galois Adjunction, `#[]`):**
forward belief update lands inside `X` iff the prior belief lies inside `preObs` of `X`
(every successor reading `o` belongs to `X`). -/
theorem beliefForwardPostSubIffPre {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) (B X : BeliefSet S) :
    SubBelief (postBelief G a o B) X ↔ SubBelief B (preObs G a o X) :=
  ⟨fun hPost _ hB s' hStep hObs => hPost s' ⟨hObs, _, hB, hStep⟩,
   fun hPre _ ⟨hObs, s, hB, hStep⟩ => hPre s hB _ hStep hObs⟩

theorem beliefGaloisUnit {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) (B : BeliefSet S) :
    SubBelief B (preObs G a o (postBelief G a o B)) :=
  (beliefForwardPostSubIffPre G a o B (postBelief G a o B)).mp (subBeliefRefl _)

theorem beliefGaloisCounit {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) (X : BeliefSet S) :
    SubBelief (postBelief G a o (preObs G a o X)) X :=
  (beliefForwardPostSubIffPre G a o (preObs G a o X) X).mpr (subBeliefRefl _)

/-! ## 2. History-Lossless Criterion & Concrete Witnesses -/

/-- The full observation fiber of reading `o`. -/
def obsFiber {S : Type u} {O : Type w} (obs : S → O) (o : O) : BeliefSet S :=
  fun s => obs s = o

/-- Forward fiber-lift commutation (`SameObs ; R ⊆ R ; SameObs`). -/
def FiberLift {S : Type u} {O : Type w} (R : S → S → Prop) (obs : S → O) : Prop :=
  ∀ s₁ s₂ t₁, obs s₁ = obs s₂ → R s₁ t₁ → ∃ t₂, R s₂ t₂ ∧ obs t₁ = obs t₂

/-- Reverse fiber commutation (`R ; SameObs ⊆ SameObs ; R`): exact direction governing
history-lossless full-fiber belief updates (opposite to `FiberLift`). -/
def RevFiberComm {S : Type u} {O : Type w} (R : S → S → Prop) (obs : S → O) : Prop :=
  ∀ s₁ t₁ t₂, R s₁ t₁ → obs t₁ = obs t₂ → ∃ s₂, obs s₁ = obs s₂ ∧ R s₂ t₂

/-- Full-fiber update property for a single transition step relation `R` under `obs`:
whenever a transition from `obsFiber o` can reach `obsFiber o'`, it reaches every state of `obsFiber o'`. -/
def FullFiberUpdate {S : Type u} {O : Type w} (R : S → S → Prop) (obs : S → O) : Prop :=
  ∀ o o', (∃ t₁, obs t₁ = o' ∧ ∃ s₁, obs s₁ = o ∧ R s₁ t₁) →
    ∀ t₂, obs t₂ = o' → ∃ s₂, obs s₂ = o ∧ R s₂ t₂

/-- **Mother Law 2 (History-Lossless Criterion, `#[]`):**
dropping the previous observation fiber never loses current-step information iff
the transition relation satisfies reverse fiber commutation `RevFiberComm`. -/
theorem historyLosslessIff {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) :
    (∀ o o',
      NonemptyBelief (beliefNext G (obsFiber G.obs o) a o') →
      SubBelief (obsFiber G.obs o') (beliefNext G (obsFiber G.obs o) a o')) ↔
    RevFiberComm (fun s t => G.step s a t) G.obs :=
  ⟨fun hFull s₁ t₁ t₂ hStep hObs =>
     match hFull (G.obs s₁) (G.obs t₁) ⟨t₁, rfl, s₁, rfl, hStep⟩ t₂ hObs.symm with
     | ⟨_, s₂, hObsS, hStep₂⟩ => ⟨s₂, hObsS.symm, hStep₂⟩,
   fun hRev _ _ ⟨t₁, ht₁, s₁, hs₁, hStep⟩ t₂ ht₂ =>
     match hRev s₁ t₁ t₂ hStep (ht₁.trans ht₂.symm) with
     | ⟨s₂, hObsS, hStep₂⟩ => ⟨ht₂, s₂, hObsS.symm.trans hs₁, hStep₂⟩⟩

private theorem historyLosslessPrefix {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (π : ObsPolicy O A)
    (hRev : ∀ a, RevFiberComm (fun s t => G.step s a t) G.obs) (o₀ : O) :
    ∀ (hist : List O),
      NonemptyBelief (beliefAlong G (obsFiber G.obs o₀) π hist) →
      ∃ oCur, SameBelief (beliefAlong G (obsFiber G.obs o₀) π hist) (obsFiber G.obs oCur) :=
  listRevInd
    (fun hist =>
      NonemptyBelief (beliefAlong G (obsFiber G.obs o₀) π hist) →
      ∃ oCur, SameBelief (beliefAlong G (obsFiber G.obs o₀) π hist) (obsFiber G.obs oCur))
    (fun _ => ⟨o₀, sameBeliefRefl _⟩)
    (fun pre o ih hNe =>
      have hNeNext : NonemptyBelief
          (beliefNext G (beliefAlong G (obsFiber G.obs o₀) π pre) (π pre) o) :=
        match hNe with
        | ⟨x, hx⟩ =>
          ⟨x, Eq.subst (motive := fun B => B x) (beliefAlongSnoc G (obsFiber G.obs o₀) π pre o) hx⟩
      have hNePre : NonemptyBelief (beliefAlong G (obsFiber G.obs o₀) π pre) :=
        beliefNonemptyOfBeliefNextNonempty hNeNext
      match ih hNePre with
      | ⟨oPrev, hPrevEq⟩ =>
        have hCongNe : NonemptyBelief (beliefNext G (obsFiber G.obs oPrev) (π pre) o) :=
          match hNeNext with
          | ⟨x, hx⟩ => ⟨x, (beliefNextCongr G hPrevEq (π pre) o x).mp hx⟩
        have hSubFull :
            SubBelief (obsFiber G.obs o) (beliefNext G (obsFiber G.obs oPrev) (π pre) o) :=
          (historyLosslessIff G (π pre)).mpr (hRev (π pre)) oPrev o hCongNe
        ⟨o, fun s =>
          have hSnoc : beliefAlong G (obsFiber G.obs o₀) π (pre ++ [o]) s ↔
              beliefNext G (beliefAlong G (obsFiber G.obs o₀) π pre) (π pre) o s :=
            Eq.subst (motive := fun B => B s ↔
              beliefNext G (beliefAlong G (obsFiber G.obs o₀) π pre) (π pre) o s)
              (beliefAlongSnoc G (obsFiber G.obs o₀) π pre o).symm Iff.rfl
          ⟨fun hs => (hSnoc.mp hs).1,
           fun hObs => hSnoc.mpr ((beliefNextCongr G hPrevEq (π pre) o s).mpr (hSubFull s hObs))⟩⟩)

/-- Multi-step corollary: when every action satisfies `RevFiberComm`, the belief along any
reachable history starting from a full observation fiber collapses identically to the
current observation fiber (dropping history loses zero current information). -/
theorem historyLosslessAlongRun {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (π : ObsPolicy O A)
    (hRev : ∀ a, RevFiberComm (fun s t => G.step s a t) G.obs)
    (hist : List O) (o₀ oCur : O)
    (hNe : NonemptyBelief (beliefAlong G (obsFiber G.obs o₀) π (hist ++ [oCur]))) :
    SameBelief (beliefAlong G (obsFiber G.obs o₀) π (hist ++ [oCur])) (obsFiber G.obs oCur) :=
  match historyLosslessPrefix G π hRev o₀ (hist ++ [oCur]) hNe, hNe with
  | ⟨o', hEq⟩, ⟨x, hx⟩ =>
    have hxNext : beliefNext G (beliefAlong G (obsFiber G.obs o₀) π hist) (π hist) oCur x :=
      Eq.subst (motive := fun B => B x) (beliefAlongSnoc G (obsFiber G.obs o₀) π hist oCur) hx
    have hOeq : o' = oCur := ((hEq x).mp hx).symm.trans hxNext.1
    Eq.subst (motive := fun o =>
      SameBelief (beliefAlong G (obsFiber G.obs o₀) π (hist ++ [oCur])) (obsFiber G.obs o))
      hOeq hEq

/-- Two-state separation witness 1: constant observation `()` on `Bool` with reset transition
`R s t := (t = false)` satisfies `FiberLift` yet **fails** `RevFiberComm`. -/
theorem fiberLiftNotRevFiberComm :
    let obs : Bool → Unit := fun _ => ()
    let R : Bool → Bool → Prop := fun _ t => t = false
    FiberLift R obs ∧ ¬ RevFiberComm R obs :=
  ⟨fun _ _ _ _ _ => ⟨false, rfl, rfl⟩,
   fun hRev =>
     match hRev false false true rfl rfl with
     | ⟨_, _, hTrue⟩ => Bool.noConfusion hTrue⟩

/-- Two-state separation witness 2: constant observation `()` on `Bool` with source transition
`R s t := (s = false)` satisfies `RevFiberComm` yet **fails** `FiberLift`. -/
theorem revFiberCommNotFiberLift :
    let obs : Bool → Unit := fun _ => ()
    let R : Bool → Bool → Prop := fun s _ => s = false
    RevFiberComm R obs ∧ ¬ FiberLift R obs :=
  ⟨fun _ _ _ _ _ => ⟨false, rfl, rfl⟩,
   fun hLift =>
     match hLift false true false rfl rfl with
     | ⟨_, hTrue, _⟩ => Bool.noConfusion hTrue⟩

/-! ### Concrete 4-State "Reveal Zero / Reveal One -> Choose Now" Scenario -/

/-- States for the reveal-then-choose scenario (4 active states after `start`, plus `bad`). -/
inductive RevealState where
  | start
  | showZero
  | showOne
  | pickZero
  | pickOne
  | bad
  deriving BEq, DecidableEq

/-- Observations for the reveal-then-choose scenario: `pickZero` and `pickOne` share `pickObs`. -/
inductive RevealObs where
  | startObs
  | zeroObs
  | oneObs
  | pickObs
  | badObs
  deriving BEq, DecidableEq

/-- Two choices at the merged observation `pickObs`. -/
inductive RevealAct where
  | actZero
  | actOne
  deriving BEq, DecidableEq

def revealObsFn : RevealState → RevealObs
  | .start => .startObs
  | .showZero => .zeroObs
  | .showOne => .oneObs
  | .pickZero => .pickObs
  | .pickOne => .pickObs
  | .bad => .badObs

def revealStepFn : RevealState → RevealAct → RevealState → Prop
  | .start, _, .showZero => True
  | .start, _, .showOne => True
  | .showZero, _, .pickZero => True
  | .showOne, _, .pickOne => True
  | .pickZero, .actZero, .pickZero => True
  | .pickZero, .actOne, .bad => True
  | .pickOne, .actOne, .pickOne => True
  | .pickOne, .actZero, .bad => True
  | .bad, _, .bad => True
  | _, _, _ => False

def revealSystem : ObsStep RevealState RevealAct RevealObs :=
  ⟨revealStepFn, revealObsFn⟩

def revealSafe : RevealState → Prop
  | .bad => False
  | _ => True

def revealStartBelief : BeliefSet RevealState :=
  fun s => s = .start

/-- The last observation seen in `hist`, falling back to `startObs` on the empty history. -/
def lastRevealObs : List RevealObs → RevealObs
  | [] => .startObs
  | [o] => o
  | _ :: rest => lastRevealObs rest

/-- History-aware policy: remembers the previous reveal observation (`zeroObs` vs `oneObs`). -/
def revealHistoryPolicy : ObsPolicy RevealObs RevealAct
  | .zeroObs :: _ => .actZero
  | .oneObs :: _ => .actOne
  | _ => .actZero

private def revealSafeAtHist : List RevealObs → RevealState → Prop
  | [], s => s = .start
  | [.zeroObs], s => s = .showZero
  | [.oneObs], s => s = .showOne
  | .zeroObs :: .pickObs :: _, s => s = .pickZero
  | .oneObs :: .pickObs :: _, s => s = .pickOne
  | _, _ => False

private theorem revealHistoryRunInv :
    ∀ {hist : List RevealObs} {s : RevealState},
      ObsRun revealSystem revealStartBelief revealHistoryPolicy hist s →
      revealSafeAtHist hist s
  | _, _, .init hs => hs
  | _, s', .step (hist := hist) (s := s) hPrev hStep =>
    have hInv := revealHistoryRunInv hPrev
    match hist, s, s', hInv, hStep with
    | [], .start, .showZero, _, _ => rfl
    | [], .start, .showOne, _, _ => rfl
    | [.zeroObs], .showZero, .pickZero, _, _ => rfl
    | [.oneObs], .showOne, .pickOne, _, _ => rfl
    | .zeroObs :: .pickObs :: rest, .pickZero, .pickZero, _, _ => by
      show revealSafeAtHist (.zeroObs :: .pickObs :: (rest ++ [.pickObs])) .pickZero
      rfl
    | .oneObs :: .pickObs :: rest, .pickOne, .pickOne, _, _ => by
      show revealSafeAtHist (.oneObs :: .pickObs :: (rest ++ [.pickObs])) .pickOne
      rfl

private theorem revealSafeAtHistImpliesSafe :
    ∀ {hist : List RevealObs} {s : RevealState}, revealSafeAtHist hist s → revealSafe s
  | [], _, h => by cases h; trivial
  | [.zeroObs], _, h => by cases h; trivial
  | [.oneObs], _, h => by cases h; trivial
  | .zeroObs :: .pickObs :: _, _, h => by cases h; trivial
  | .oneObs :: .pickObs :: _, _, h => by cases h; trivial

/-- Step-indexed memoryless policy: sees BOTH step count `hist.length` AND current observation. -/
def mkStepMemorylessPolicy (m : Nat → RevealObs → RevealAct) : ObsPolicy RevealObs RevealAct :=
  fun hist => m hist.length (lastRevealObs hist)

/-- **History-Drop Breaks Safety Witness (`#[]`):**
in the reveal-zero / reveal-one -> choose-now scenario:
1. `pickZero` and `pickOne` share `pickObs` yet split safety under `actZero` (`FiberSplit`).
2. `revealHistoryPolicy` keeps every admissible `ObsRun` inside `revealSafe`.
3. **Every** step-indexed memoryless policy `m : Nat → RevealObs → RevealAct`
   (even knowing the exact step count!) reaches `bad` (`¬ revealSafe`) on some admissible `ObsRun`.
4. In particular, **every** pure memoryless policy `m₀ : RevealObs → RevealAct` fails. -/
theorem historyDropBreaksSafetyWitness :
    FiberSplit revealObsFn (fun s => ∀ s', revealStepFn s .actZero s' → revealSafe s') ∧
    (∀ hist s, ObsRun revealSystem revealStartBelief revealHistoryPolicy hist s → revealSafe s) ∧
    (∀ m : Nat → RevealObs → RevealAct,
      ∃ hist s,
        ObsRun revealSystem revealStartBelief (mkStepMemorylessPolicy m) hist s ∧
        ¬ revealSafe s) ∧
    (∀ m₀ : RevealObs → RevealAct,
      ∃ hist s,
        ObsRun revealSystem revealStartBelief (fun h => m₀ (lastRevealObs h)) hist s ∧
        ¬ revealSafe s) := by
  have hSplit : FiberSplit revealObsFn (fun s => ∀ s', revealStepFn s .actZero s' → revealSafe s') :=
    ⟨.pickZero, .pickOne, rfl,
     fun s' hStep => match s', hStep with
       | .pickZero, _ => trivial,
     fun hAll => hAll .bad trivial⟩
  have hHistWins : ∀ hist s, ObsRun revealSystem revealStartBelief revealHistoryPolicy hist s → revealSafe s :=
    fun _ _ hRun => revealSafeAtHistImpliesSafe (revealHistoryRunInv hRun)
  have hStepMemFails : ∀ m : Nat → RevealObs → RevealAct,
      ∃ hist s,
        ObsRun revealSystem revealStartBelief (mkStepMemorylessPolicy m) hist s ∧
        ¬ revealSafe s := fun m =>
    let π := mkStepMemorylessPolicy m
    match hAct : m 2 .pickObs with
    | .actZero =>
      have h0 : ObsRun revealSystem revealStartBelief π [] .start := .init rfl
      have hs1 : revealSystem.step .start (π []) .showOne := trivial
      have h1 : ObsRun revealSystem revealStartBelief π [.oneObs] .showOne := .step h0 hs1
      have hs2 : revealSystem.step .showOne (π [.oneObs]) .pickOne := trivial
      have h2 : ObsRun revealSystem revealStartBelief π [.oneObs, .pickObs] .pickOne := .step h1 hs2
      have hStepBad : revealStepFn .pickOne (π [.oneObs, .pickObs]) .bad := by
        show revealStepFn .pickOne (m 2 .pickObs) .bad
        exact Eq.subst (motive := fun a => revealStepFn .pickOne a .bad) hAct.symm trivial
      ⟨[.oneObs, .pickObs, .badObs], .bad, .step h2 hStepBad, fun h => h⟩
    | .actOne =>
      have h0 : ObsRun revealSystem revealStartBelief π [] .start := .init rfl
      have hs1 : revealSystem.step .start (π []) .showZero := trivial
      have h1 : ObsRun revealSystem revealStartBelief π [.zeroObs] .showZero := .step h0 hs1
      have hs2 : revealSystem.step .showZero (π [.zeroObs]) .pickZero := trivial
      have h2 : ObsRun revealSystem revealStartBelief π [.zeroObs, .pickObs] .pickZero := .step h1 hs2
      have hStepBad : revealStepFn .pickZero (π [.zeroObs, .pickObs]) .bad := by
        show revealStepFn .pickZero (m 2 .pickObs) .bad
        exact Eq.subst (motive := fun a => revealStepFn .pickZero a .bad) hAct.symm trivial
      ⟨[.zeroObs, .pickObs, .badObs], .bad, .step h2 hStepBad, fun h => h⟩
  exact ⟨hSplit, hHistWins, hStepMemFails, fun m₀ => hStepMemFails (fun _ => m₀)⟩

/-! ## 3. Explicit Belief Safety Certificate (`Fixpoint.Gfp`) -/

/-- Explicit belief-state action selector: selects an action directly from a `BeliefSet`
without invoking `Classical.choice`. -/
abbrev ExplicitBeliefPolicy (S : Type u) (A : Type v) : Type (max u v) :=
  BeliefSet S → A

/-- Anti-deadlock admissibility: action `a` admits at least one successor from every state in `B`. -/
def AdmissibleAct {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B : BeliefSet S) (a : A) : Prop :=
  ∀ s, B s → ∃ s', G.step s a s'

theorem admissibleActMono {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) {B₁ B₂ : BeliefSet S} {a : A}
    (hSub : SubBelief B₁ B₂) (hAdm : AdmissibleAct G B₂ a) : AdmissibleAct G B₁ a :=
  fun s hB => hAdm s (hSub s hB)

/-- One-step guarded belief operator parameterized by an explicit action selector `sel`. -/
def BeliefGuardOp {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A)
    (W : BeliefSet S → Prop) (B : BeliefSet S) : Prop :=
  (∀ s, B s → safe s) ∧
  AdmissibleAct G B (sel B) ∧
  ∀ o : O, NonemptyBelief (beliefNext G B (sel B) o) → W (beliefNext G B (sel B) o)

theorem beliefGuardOpMono {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A) :
    MonotoneOp (BeliefGuardOp G safe sel) :=
  fun _ _ hSub _ ⟨hSafe, hAdm, hNext⟩ => ⟨hSafe, hAdm, fun o hNe => hSub _ (hNext o hNe)⟩

/-- Greatest fixed point of `BeliefGuardOp`, defined directly via `Fixpoint.Gfp` (`#[]`). -/
def WinningBelief {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A) :
    BeliefSet S → Prop :=
  Gfp (BeliefGuardOp G safe sel)

theorem winningBeliefUnfold {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A)
    (B : BeliefSet S) :
    WinningBelief G safe sel B ↔ BeliefGuardOp G safe sel (WinningBelief G safe sel) B :=
  gfpFixed (beliefGuardOpMono G safe sel) B

theorem postFixedSubWinningBelief {S : Type u} {A : Type v} {O : Type w}
    {G : ObsStep S A O} {safe : S → Prop} {sel : ExplicitBeliefPolicy S A}
    {W : BeliefSet S → Prop} (hPost : PostFixed (BeliefGuardOp G safe sel) W) :
    ∀ B, W B → WinningBelief G safe sel B :=
  gfpGreatest hPost

theorem winningBeliefSafe {S : Type u} {A : Type v} {O : Type w}
    {G : ObsStep S A O} {safe : S → Prop} {sel : ExplicitBeliefPolicy S A}
    {B : BeliefSet S} (hWin : WinningBelief G safe sel B) :
    ∀ s, B s → safe s :=
  (gfpPostfixed (beliefGuardOpMono G safe sel) B hWin).1

theorem winningBeliefAdmissible {S : Type u} {A : Type v} {O : Type w}
    {G : ObsStep S A O} {safe : S → Prop} {sel : ExplicitBeliefPolicy S A}
    {B : BeliefSet S} (hWin : WinningBelief G safe sel B) :
    AdmissibleAct G B (sel B) :=
  (gfpPostfixed (beliefGuardOpMono G safe sel) B hWin).2.1

theorem winningBeliefStep {S : Type u} {A : Type v} {O : Type w}
    {G : ObsStep S A O} {safe : S → Prop} {sel : ExplicitBeliefPolicy S A}
    {B : BeliefSet S} (hWin : WinningBelief G safe sel B)
    (o : O) (hNe : NonemptyBelief (beliefNext G B (sel B) o)) :
    WinningBelief G safe sel (beliefNext G B (sel B) o) :=
  (gfpPostfixed (beliefGuardOpMono G safe sel) B hWin).2.2 o hNe

/-- Direct belief evolution driven by an explicit selector `sel` (independent of prefix history). -/
def beliefAtHist {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (sel : ExplicitBeliefPolicy S A) :
    List O → BeliefSet S
  | [] => B₀
  | o :: rest => beliefAtHist G (beliefNext G B₀ (sel B₀) o) sel rest

theorem beliefAtHistNil {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (sel : ExplicitBeliefPolicy S A) :
    beliefAtHist G B₀ sel [] = B₀ := rfl

theorem beliefAtHistAppend {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (sel : ExplicitBeliefPolicy S A) :
    ∀ (xs ys : List O) (B₀ : BeliefSet S),
      beliefAtHist G B₀ sel (xs ++ ys) = beliefAtHist G (beliefAtHist G B₀ sel xs) sel ys
  | [], _, _ => rfl
  | o :: xs, ys, B₀ => beliefAtHistAppend G sel xs ys (beliefNext G B₀ (sel B₀) o)

theorem beliefAtHistSnoc {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (sel : ExplicitBeliefPolicy S A)
    (hist : List O) (o : O) :
    beliefAtHist G B₀ sel (hist ++ [o]) =
      beliefNext G (beliefAtHist G B₀ sel hist) (sel (beliefAtHist G B₀ sel hist)) o :=
  beliefAtHistAppend G sel hist [o] B₀

/-- Observation-history policy induced directly by an explicit belief selector `sel`. -/
def obsPolicyFromBelief {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (sel : ExplicitBeliefPolicy S A) :
    ObsPolicy O A :=
  fun hist => sel (beliefAtHist G B₀ sel hist)

theorem memBeliefAtHistIffObsRun {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (B₀ : BeliefSet S) (sel : ExplicitBeliefPolicy S A)
    (hist : List O) (s : S) :
    beliefAtHist G B₀ sel hist s ↔ ObsRun G B₀ (obsPolicyFromBelief G B₀ sel) hist s :=
  ⟨by
    have hFwd : ∀ h : List O, ∀ x : S,
        beliefAtHist G B₀ sel h x → ObsRun G B₀ (obsPolicyFromBelief G B₀ sel) h x :=
      listRevInd (fun h => ∀ x : S,
        beliefAtHist G B₀ sel h x → ObsRun G B₀ (obsPolicyFromBelief G B₀ sel) h x)
        (fun _ hx => .init hx)
        (fun pre o ih x hx => by
          have hx' : beliefNext G (beliefAtHist G B₀ sel pre)
              (sel (beliefAtHist G B₀ sel pre)) o x :=
            Eq.subst (motive := fun B => B x) (beliefAtHistSnoc G B₀ sel pre o) hx
          exact match hx' with
            | ⟨hObs, prev, hPrev, hStep⟩ =>
              Eq.subst (motive := fun oo => ObsRun G B₀ (obsPolicyFromBelief G B₀ sel) (pre ++ [oo]) x)
                hObs (.step (ih prev hPrev) hStep))
    exact hFwd hist s,
   fun hRun => by
    induction hRun with
    | init hs₀ => exact hs₀
    | @step pre prev cur _ hStep ih =>
      have hMem : beliefNext G (beliefAtHist G B₀ sel pre)
          (sel (beliefAtHist G B₀ sel pre)) (G.obs cur) cur :=
        ⟨rfl, prev, ih, hStep⟩
      exact Eq.subst (motive := fun B => B cur) (beliefAtHistSnoc G B₀ sel pre (G.obs cur)).symm hMem⟩

/-- Step-indexed safety and deadlock-freedom along every admissible `ObsRun`. -/
def GuardPreserving {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (B₀ : BeliefSet S) (π : ObsPolicy O A) : Prop :=
  ∀ (n : Nat) (hist : List O) (s : S),
    hist.length = n → ObsRun G B₀ π hist s → safe s ∧ ∃ s', G.step s (π hist) s'

/-- **Mother Law 3a (`winningBeliefGfpSafe`, `#[]`):**
starting from `WinningBelief G safe sel B₀`, the explicit selector preserves membership in
`WinningBelief` and keeps every reachable state safe and deadlock-free at every horizon. -/
theorem winningBeliefGfpSafe {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A)
    {B₀ : BeliefSet S} (hWin : WinningBelief G safe sel B₀) :
    ∀ (hist : List O) (s : S),
      ObsRun G B₀ (obsPolicyFromBelief G B₀ sel) hist s →
      WinningBelief G safe sel (beliefAtHist G B₀ sel hist) ∧
      safe s ∧
      ∃ s', G.step s (obsPolicyFromBelief G B₀ sel hist) s' := by
  intro hist s hRun
  induction hRun with
  | init hs₀ =>
    exact ⟨hWin, winningBeliefSafe hWin _ hs₀, winningBeliefAdmissible hWin _ hs₀⟩
  | @step pre prev cur hPrev hStep ih =>
    have hWinPrev := ih.1
    have hMemNext : beliefNext G (beliefAtHist G B₀ sel pre)
        (sel (beliefAtHist G B₀ sel pre)) (G.obs cur) cur :=
      ⟨rfl, prev, (memBeliefAtHistIffObsRun G B₀ sel pre prev).mpr hPrev, hStep⟩
    have hWinNext : WinningBelief G safe sel (beliefAtHist G B₀ sel (pre ++ [G.obs cur])) :=
      Eq.subst (motive := WinningBelief G safe sel) (beliefAtHistSnoc G B₀ sel pre (G.obs cur)).symm
        (winningBeliefStep hWinPrev (G.obs cur) ⟨cur, hMemNext⟩)
    have hMemAtHist : beliefAtHist G B₀ sel (pre ++ [G.obs cur]) cur :=
      Eq.subst (motive := fun B => B cur) (beliefAtHistSnoc G B₀ sel pre (G.obs cur)).symm hMemNext
    exact ⟨hWinNext, winningBeliefSafe hWinNext cur hMemAtHist,
      winningBeliefAdmissible hWinNext cur hMemAtHist⟩

/-- **Mother Law 3b (`safePolicyFromWinningBelief`, `#[]`):**
any initial belief in `WinningBelief G safe sel` yields a globally `GuardPreserving`
observation-history policy for all step counts `n : Nat`, with zero `Classical.choice`. -/
theorem safePolicyFromWinningBelief {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A)
    {B₀ : BeliefSet S} (hWin : WinningBelief G safe sel B₀) :
    GuardPreserving G safe B₀ (obsPolicyFromBelief G B₀ sel) :=
  fun _ hist s _ hRun => (winningBeliefGfpSafe G safe sel hWin hist s hRun).2

/-- **Exact Choice-Free Characterization (`safePolicyIffWinningBelief`, `#[]`):**
`B₀` lies in `WinningBelief G safe sel` iff the induced explicit policy is `GuardPreserving`
for all horizons `n : Nat`. -/
theorem safePolicyIffWinningBelief {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (safe : S → Prop) (sel : ExplicitBeliefPolicy S A)
    (B₀ : BeliefSet S) :
    WinningBelief G safe sel B₀ ↔ GuardPreserving G safe B₀ (obsPolicyFromBelief G B₀ sel) :=
  ⟨safePolicyFromWinningBelief G safe sel,
   fun hPres =>
     let W : BeliefSet S → Prop := fun B => ∃ hist, B = beliefAtHist G B₀ sel hist
     have hPost : PostFixed (BeliefGuardOp G safe sel) W := by
       intro B ⟨hist, hEq⟩
       refine Eq.subst (motive := fun B' => BeliefGuardOp G safe sel W B') hEq.symm ?_
       refine ⟨?_, ?_, ?_⟩
       · intro s hs
         exact (hPres hist.length hist s rfl ((memBeliefAtHistIffObsRun G B₀ sel hist s).mp hs)).1
       · intro s hs
         exact (hPres hist.length hist s rfl ((memBeliefAtHistIffObsRun G B₀ sel hist s).mp hs)).2
       · intro o _
         exact ⟨hist ++ [o], (beliefAtHistSnoc G B₀ sel hist o).symm⟩
     postFixedSubWinningBelief hPost B₀ ⟨[], rfl⟩⟩

/-! ## 4. Coarsest Separating Probe & Irreversible Deadline Witness -/

/-- Extended observation window pairing old readout `obs` with Boolean probe `probe`. -/
def extendObs {S : Type u} {O : Type w} (obs : S → O) (probe : S → Bool) : S → O × Bool :=
  fun s => (obs s, probe s)

/-- Refinement preorder between observation maps: `qFine` makes every distinction `qCoarse` makes. -/
def Refines {S : Type u} {O₁ : Type w} {O₂ : Type z}
    (qFine : S → O₁) (qCoarse : S → O₂) : Prop :=
  ∀ x y, qFine x = qFine y → qCoarse x = qCoarse y

/-- Specification of a Boolean probe extending `obs` to exactly resolve target `P`. -/
structure CoarsestProbe {S : Type u} {O : Type w}
    (obs : S → O) (P : S → Prop) (probe : S → Bool) : Prop where
  readsTarget : ∀ s, probe s = true ↔ P s
  preservesOld : Refines (extendObs obs probe) obs
  targetClosed : Closed (fun x y => extendObs obs probe x = extendObs obs probe y) P

theorem extendObsPreservesOld {S : Type u} {O : Type w}
    (obs : S → O) (probe : S → Bool) : Refines (extendObs obs probe) obs :=
  fun _ _ hEq => congrArg Prod.fst hEq

/-- Construct a `CoarsestProbe` constructively from a decidable target predicate `P`. -/
def coarsestProbeOfDecidable {S : Type u} {O : Type w}
    (obs : S → O) (P : S → Prop) (decP : ∀ s, Decidable (P s)) :
    { probe : S → Bool // CoarsestProbe obs P probe } :=
  let probe : S → Bool := fun s => match decP s with
    | isTrue _ => true
    | isFalse _ => false
  have hReads : ∀ s, probe s = true ↔ P s := fun s => by
    show (match decP s with | isTrue _ => true | isFalse _ => false) = true ↔ P s
    cases decP s with
    | isTrue hP => exact ⟨fun _ => hP, fun _ => rfl⟩
    | isFalse hNotP => exact ⟨fun h => Bool.noConfusion h, fun hP => False.elim (hNotP hP)⟩
  ⟨probe,
   ⟨hReads,
    extendObsPreservesOld obs probe,
    fun x hx y hEq =>
      (hReads y).mp ((congrArg Prod.snd hEq).symm.trans ((hReads x).mpr hx))⟩⟩

/-- **Universal Coarseness / Minimality Property (`coarsestProbeMinimal`, `#[]`):**
every observation window `q` that preserves all `obs` distinctions and makes `P` closed
refines `extendObs obs probe` — so adjoining the single bit `probe` is the exact coarsest
refining window resolving `P`. -/
theorem coarsestProbeMinimal {S : Type u} {O : Type w} {O' : Type z}
    {obs : S → O} {P : S → Prop} {probe : S → Bool}
    (hProbe : CoarsestProbe obs P probe)
    (q : S → O') (hRefOld : Refines q obs)
    (hClosed : Closed (fun x y => q x = q y) P) :
    Refines q (extendObs obs probe) :=
  fun x y hq =>
    have hOld : obs x = obs y := hRefOld x y hq
    have hBit : probe x = probe y :=
      match hx : probe x, hy : probe y with
      | true, true => rfl
      | false, false => rfl
      | true, false =>
        have hPy : P y := hClosed x ((hProbe.readsTarget x).mp hx) y hq
        Bool.noConfusion (hy.symm.trans ((hProbe.readsTarget y).mpr hPy))
      | false, true =>
        have hPx : P x := hClosed y ((hProbe.readsTarget y).mp hy) x hq.symm
        Bool.noConfusion (hx.symm.trans ((hProbe.readsTarget x).mpr hPx))
    (congrArg (fun a => (a, probe x)) hOld).trans (congrArg (fun b => (obs y, b)) hBit)

/-- Any `CoarsestProbe` for `P` separates a `FiberSplit obs P` witness and strictly refines `obs`,
while remaining exact for reading off `P`. -/
theorem coarsestProbeSeparatesSplit {S : Type u} {O : Type w}
    {obs : S → O} {P : S → Prop} {probe : S → Bool}
    (hProbe : CoarsestProbe obs P probe)
    (hSplit : FiberSplit obs P) :
    (∃ s₁ s₂, obs s₁ = obs s₂ ∧ extendObs obs probe s₁ ≠ extendObs obs probe s₂) ∧
    ¬ Refines obs (extendObs obs probe) ∧
    (∃ d : O × Bool → Prop, ∀ s, P s ↔ d (extendObs obs probe s)) :=
  match hSplit with
  | ⟨s₁, s₂, hObsEq, hP₁, hNotP₂⟩ =>
    have hNe : extendObs obs probe s₁ ≠ extendObs obs probe s₂ := fun hEq =>
      have hBit : probe s₁ = probe s₂ := congrArg Prod.snd hEq
      have hT : probe s₁ = true := (hProbe.readsTarget s₁).mpr hP₁
      hNotP₂ ((hProbe.readsTarget s₂).mp (hBit.symm.trans hT))
    ⟨⟨s₁, s₂, hObsEq, hNe⟩,
     fun hRef => hNe (hRef s₁ s₂ hObsEq),
     ⟨fun p => p.2 = true, fun s => (hProbe.readsTarget s).symm⟩⟩

/-! ### Concrete Irreversible Deadline Witness -/

/-- States for the irreversible cut witness:
- `preStart b`: before observing, before the irreversible cut
- `pre b`: after observing (`seenZero`/`seenOne`), still BEFORE the irreversible cut
- `post b`: after the irreversible cut, emitting the **exact same observation** (`seenZero`/`seenOne`)
- `safeEnd`: safe absorbing state
- `badEnd`: unsafe absorbing state -/
inductive CutState where
  | preStart (kind : Bool)
  | pre (kind : Bool)
  | post (kind : Bool)
  | safeEnd
  | badEnd
  deriving BEq, DecidableEq

inductive CutObs where
  | blind
  | seenZero
  | seenOne
  | safeObs
  | badObs
  deriving BEq, DecidableEq

inductive CutAct where
  | sense
  | chooseZero
  | chooseOne
  deriving BEq, DecidableEq

def cutObsFn : CutState → CutObs
  | .preStart _ => .blind
  | .pre false => .seenZero
  | .pre true => .seenOne
  | .post false => .seenZero
  | .post true => .seenOne
  | .safeEnd => .safeObs
  | .badEnd => .badObs

def cutStepFn : CutState → CutAct → CutState → Prop
  | .preStart b, .sense, .pre b' => b = b'
  | .preStart b, .chooseZero, .post b' => b = b'
  | .preStart b, .chooseOne, .post b' => b = b'
  | .pre false, .chooseZero, .safeEnd => True
  | .pre false, .chooseOne, .badEnd => True
  | .pre false, .sense, .post false => True
  | .pre true, .chooseOne, .safeEnd => True
  | .pre true, .chooseZero, .badEnd => True
  | .pre true, .sense, .post true => True
  | .post _, _, .badEnd => True
  | .safeEnd, _, .safeEnd => True
  | .badEnd, _, .badEnd => True
  | _, _, _ => False

def cutSystem : ObsStep CutState CutAct CutObs :=
  ⟨cutStepFn, cutObsFn⟩

def cutSafe : CutState → Prop
  | .badEnd => False
  | _ => True

/-- Observation-history policy that senses before the irreversible cut, reads the
revelation, and picks the matching safe action. -/
def cutBeforeHistoryPolicy : ObsPolicy CutObs CutAct
  | [.seenZero] => .chooseZero
  | [.seenOne] => .chooseOne
  | _ => .sense

def cutStartBelief : BeliefSet CutState :=
  fun s => s = .preStart false ∨ s = .preStart true

private def cutBeforeInv : List CutObs → CutState → Prop
  | [], s => s = .preStart false ∨ s = .preStart true
  | o :: [], s => match o with
    | .seenZero => s = .pre false
    | .seenOne => s = .pre true
    | _ => False
  | _ :: _ :: _, s => s = .safeEnd

private theorem cutBeforeRunInv :
    ∀ {hist : List CutObs} {s : CutState},
      ObsRun cutSystem cutStartBelief cutBeforeHistoryPolicy hist s →
      cutBeforeInv hist s
  | _, _, .init hs => hs
  | _, s', .step (hist := hist) (s := s) hPrev hStep =>
    have hInv := cutBeforeRunInv hPrev
    match hist, s, s', hInv, hStep with
    | [], .preStart false, .pre false, _, _ => rfl
    | [], .preStart false, .pre true, _, hEq => Bool.noConfusion hEq
    | [], .preStart true, .pre false, _, hEq => Bool.noConfusion hEq
    | [], .preStart true, .pre true, _, _ => rfl
    | [.seenZero], .pre false, .safeEnd, _, _ => rfl
    | [.seenOne], .pre true, .safeEnd, _, _ => rfl
    | o₁ :: o₂ :: rest, .safeEnd, .safeEnd, _, _ =>
      have h : cutBeforeInv (o₁ :: (o₂ :: (rest ++ [.safeObs]))) .safeEnd :=
        (rfl : CutState.safeEnd = CutState.safeEnd)
      h

/-- **Irreversible Deadline Witness (`#[]`):**
- Before and after the irreversible cut, the observation map emits the **exact same** readout
  (`cutObsFn (pre b) = cutObsFn (post b)` for every `b : Bool`).
- Starting blind before the cut, observing before the cut yields a globally `GuardPreserving`
  policy (`cutBeforeHistoryPolicy`), and at `pre b` an explicit belief selector wins `WinningBelief`.
- Starting **after** the cut from `{post b}`, even with exact knowledge of `b` and the identical
  observation, **no** explicit belief policy wins `WinningBelief`, and **no** observation-history
  policy is `GuardPreserving`. -/
theorem deadlineIrreversibleWitness :
    (∀ b : Bool, cutObsFn (.pre b) = cutObsFn (.post b)) ∧
    GuardPreserving cutSystem cutSafe cutStartBelief cutBeforeHistoryPolicy ∧
    (∀ b : Bool, ∃ sel : ExplicitBeliefPolicy CutState CutAct,
      WinningBelief cutSystem cutSafe sel (fun s => s = .pre b)) ∧
    (∀ (b : Bool) (sel : ExplicitBeliefPolicy CutState CutAct),
      ¬ WinningBelief cutSystem cutSafe sel (fun s => s = .post b)) ∧
    (∀ (b : Bool) (π : ObsPolicy CutObs CutAct),
      ¬ GuardPreserving cutSystem cutSafe (fun s => s = .post b) π) := by
  have hSameObs : ∀ b : Bool, cutObsFn (.pre b) = cutObsFn (.post b)
    | false => rfl
    | true => rfl
  have hBlindBeforeSafe : GuardPreserving cutSystem cutSafe cutStartBelief cutBeforeHistoryPolicy :=
    fun _ hist s _ hRun =>
      have hInv := cutBeforeRunInv hRun
      match hist, s, hInv with
      | [], .preStart b, _ => ⟨trivial, .pre b, rfl⟩
      | [.seenZero], .pre false, _ => ⟨trivial, .safeEnd, trivial⟩
      | [.seenOne], .pre true, _ => ⟨trivial, .safeEnd, trivial⟩
      | _ :: _ :: _, .safeEnd, _ => ⟨trivial, .safeEnd, trivial⟩
  have hPreWin : ∀ b : Bool, ∃ sel : ExplicitBeliefPolicy CutState CutAct,
      WinningBelief cutSystem cutSafe sel (fun s => s = .pre b)
    | false =>
      let sel : ExplicitBeliefPolicy CutState CutAct := fun _ => .chooseZero
      let W : BeliefSet CutState → Prop := fun B =>
        (∀ s, B s → s = .pre false) ∨ (∀ s, B s → s = .safeEnd)
      have hPost : PostFixed (BeliefGuardOp cutSystem cutSafe sel) W := fun B hB =>
        match hB with
        | Or.inl hPre =>
          ⟨fun s hs => Eq.subst (motive := cutSafe) (hPre s hs).symm trivial,
           fun s hs => Eq.subst (motive := fun x => ∃ s', cutStepFn x .chooseZero s') (hPre s hs).symm ⟨.safeEnd, trivial⟩,
           fun _ _ => Or.inr fun s' ⟨_, s, hs, hStep⟩ =>
             match s', Eq.subst (motive := fun x => cutStepFn x .chooseZero s') (hPre s hs) hStep with
             | .safeEnd, _ => rfl⟩
        | Or.inr hEnd =>
          ⟨fun s hs => Eq.subst (motive := cutSafe) (hEnd s hs).symm trivial,
           fun s hs => Eq.subst (motive := fun x => ∃ s', cutStepFn x .chooseZero s') (hEnd s hs).symm ⟨.safeEnd, trivial⟩,
           fun _ _ => Or.inr fun s' ⟨_, s, hs, hStep⟩ =>
             match s', Eq.subst (motive := fun x => cutStepFn x .chooseZero s') (hEnd s hs) hStep with
             | .safeEnd, _ => rfl⟩
      ⟨sel, postFixedSubWinningBelief hPost (fun s => s = .pre false) (Or.inl fun _ h => h)⟩
    | true =>
      let sel : ExplicitBeliefPolicy CutState CutAct := fun _ => .chooseOne
      let W : BeliefSet CutState → Prop := fun B =>
        (∀ s, B s → s = .pre true) ∨ (∀ s, B s → s = .safeEnd)
      have hPost : PostFixed (BeliefGuardOp cutSystem cutSafe sel) W := fun B hB =>
        match hB with
        | Or.inl hPre =>
          ⟨fun s hs => Eq.subst (motive := cutSafe) (hPre s hs).symm trivial,
           fun s hs => Eq.subst (motive := fun x => ∃ s', cutStepFn x .chooseOne s') (hPre s hs).symm ⟨.safeEnd, trivial⟩,
           fun _ _ => Or.inr fun s' ⟨_, s, hs, hStep⟩ =>
             match s', Eq.subst (motive := fun x => cutStepFn x .chooseOne s') (hPre s hs) hStep with
             | .safeEnd, _ => rfl⟩
        | Or.inr hEnd =>
          ⟨fun s hs => Eq.subst (motive := cutSafe) (hEnd s hs).symm trivial,
           fun s hs => Eq.subst (motive := fun x => ∃ s', cutStepFn x .chooseOne s') (hEnd s hs).symm ⟨.safeEnd, trivial⟩,
           fun _ _ => Or.inr fun s' ⟨_, s, hs, hStep⟩ =>
             match s', Eq.subst (motive := fun x => cutStepFn x .chooseOne s') (hEnd s hs) hStep with
             | .safeEnd, _ => rfl⟩
      ⟨sel, postFixedSubWinningBelief hPost (fun s => s = .pre true) (Or.inl fun _ h => h)⟩
  have hPostLose : ∀ (b : Bool) (sel : ExplicitBeliefPolicy CutState CutAct),
      ¬ WinningBelief cutSystem cutSafe sel (fun s => s = .post b) := fun b sel hWin =>
    have hBadMem : beliefNext cutSystem (fun s => s = .post b) (sel (fun s => s = .post b)) .badObs .badEnd :=
      ⟨rfl, .post b, rfl, trivial⟩
    have hWinBad : WinningBelief cutSystem cutSafe sel
        (beliefNext cutSystem (fun s => s = .post b) (sel (fun s => s = .post b)) .badObs) :=
      winningBeliefStep hWin .badObs ⟨.badEnd, hBadMem⟩
    winningBeliefSafe hWinBad .badEnd hBadMem
  have hPostPolicyLose : ∀ (b : Bool) (π : ObsPolicy CutObs CutAct),
      ¬ GuardPreserving cutSystem cutSafe (fun s => s = .post b) π := fun b π hPres =>
    have hRun0 : ObsRun cutSystem (fun s => s = .post b) π [] (.post b) := .init rfl
    have hStepBad : cutSystem.step (.post b) (π []) .badEnd := trivial
    have hRunBad : ObsRun cutSystem (fun s => s = .post b) π [.badObs] .badEnd :=
      .step hRun0 hStepBad
    (hPres 1 [.badObs] .badEnd rfl hRunBad).1
  exact ⟨hSameObs, hBlindBeforeSafe, hPreWin, hPostLose, hPostPolicyLose⟩

end Dao.Core.Kernel.BeliefFilter
