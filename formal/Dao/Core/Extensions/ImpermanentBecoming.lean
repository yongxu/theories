import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.ZiOperator
import Dao.Core.Extensions.AttentionAndCompression
import Dao.Core.Extensions.IntersubjectiveField

set_option genInjectivity false

/-!
# Impermanent Becoming, Complementary Cuts & Decoupled Drain

**Main theorem.** `impermanenceBreaksFrozenName`: once drift at epoch `T` splits a constituent slice across a predicate `ViableT`, a token compiled from epoch `0` still merges the two states, refuting every token-closed certificate and frozen decoder.

Pure, domain-agnostic module that builds on
`AttentionAndCompression` and `IntersubjectiveField`, with 6 separate groups of results:

1. **Impermanence & Shifting Cuts (`道可道，非常道` / Temporary Factorization):**
   - `TimeSliceFamily`: epoch-indexed observational slice family `Nat → SliceFamily S I Obs`.
   - `temporaryIsExactAtEpoch`: while `focusFiber (F t) C.dims`
     remains aligned with `C.family`, `C.token` matches the epoch's focal fiber and closes predicates.
   - `impermanenceBreaksFrozenName`:
     once temporal drift splits `d ∈ C.dims` at epoch `T` across `ViableT`, the frozen token
     compiled at `t = 0` collapses `(s₁, s₂)`, refuting every `C.token`-closed certificate and every
     frozen decoder.
   - `shiftingCutLanguageWitness`: finite witness on `Bool × Bool` invoking both theorems.
2. **Non-Commuting Complementary Cuts (`波粒/测不准` Conceptual Relational Geometry):**
   - `DisturbingCut` & `nonCommutingCutsRefuteStaticProperties`:
     order-dependent intervention/readout cuts admit no static simultaneous value map matching
     both observation orders.
   - `RelCut`, `IsSharp`, `HasSpread`, & `complementaryCutsForbidJointSharpness`:
     mutual complementarity forbids joint sharpness and forces spread on post-measurement states.
   - `CompState` & `complementaryFourStateWitness`: concrete 4-state witness verifying
     mutual complementarity, no joint sharpness, and sequential non-commutativity `P → P` vs `P → W → P`.
3. **Three Separate Cases (`恒僵` / `纯乱` / `生生不息`), With No Range Between Them Proved:**
   - `frozenWorldTrivialReflexSuffices`: in a totally static world,
     a fixed reflex sustains `Gfp` viability forever with zero need for adaptation.
   - `unsafeFiberRefutesSlicePolicy`: if the fiber of one state holds, for each action, a safe
     state from which that action can leave `Safe`, no `focusFiber`-respecting policy keeps `Safe`
     for 1 step at every safe state.
   - `chaoticFiberSplitRefutesCert`: an alias of `IntersubjectiveField.emergentNodeSplitRefutesClosedCert`
     (fiber splits in `Box` refute all `focusFiber`-closed certificates), kept for a paper's citations.
   - `pureChaosWitness` & `staleTokenFactsTogether`:
     two finite examples. In the first, one slice hides which action is safe. The second lists facts
     about one token: its cost at `t = 0`, what it misses at `t = 1`, and what adding a slice
     restores. It ends with a separate fact, without the token: a given probe adds a coordinate.
4. **A Rule That Never Reads the Other Part, and Rollouts That Come Apart:**
   - `fixationSelfSealingBlindCycle`:
     combining `Unread` (`unreadCourse`) and `Locked` (`lockedStays`) proves a self-sealed cycle
     stays locked forever while blinding every `(share, rule)`-only certificate to failing `B`.
   - `apartRolloutsShowReadingBeyond`:
     if two rollouts that start with the same local summary come apart, `Unread` fails
     (`readsBeyondOfApart`). That they come apart, and that the rollout decides `Viable`, are
     premises. Nothing is concluded about `Locked`.
   - `fixationVsCoBecomingWitness`: concrete witness contrasting both regimes.
5. **Decoupled Proliferation & Host-Substrate Drain (`癌` as Abstract Multi-Scale Case):**
   - `HostSubState`, `coupledFeedbackPreservesHostGfp`:
     if no step takes the host from at or above its floor to below it, a state that starts at or
     above the floor stays in `Gfp` indefinitely.
   - `decoupledProliferationExhaustsHostAndSelf`:
     monotone local `subMass` growth decoupled from `hostReserve` drains the host strictly to `0`
     at step `(run 0).hostReserve`, keeps it `0`, and destroys `SubViable`.
   - `subMassOnlyProxyBlindToHostCollapse` & `decoupledProliferationWitness`: concrete
     witness contrasting coupled permanence vs. finite-step host-and-self collapse.
6. **Permanent Epistemic Firewall (`验 ⊭`):**
   - `subMassPrefixBlindToHostDrain`: concrete `subMass` prefix split between a coupled
     `Gfp`-viable trajectory and a decoupled trajectory exhausting `hostReserve` at `T + 1`
     (`coupledFeedbackPreservesHostGfp`, `decoupledProliferationExhaustsHostAndSelf`,
     `Boundaries.soundPrefixMonitorPassesBad`, `Boundaries.prefixMonitorRefutesClosedCert`;
     generic `独 ⊭` lives in `Dao.Core.Kernel.Boundaries`).
-/

namespace Dao.Core.Extensions.ImpermanentBecoming

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.ZiOperator
open Dao.Core.Extensions.AttentionAndCompression
open Dao.Core.Extensions.IntersubjectiveField

universe u v w z

/-! ## 1. Impermanence & Shifting Cuts (`道可道，非常道` / Temporary Factorization) -/

/-- Epoch-indexed family of observational slices capturing temporal drift of relevant distinctions. -/
def TimeSliceFamily (S : Type u) (I : Type v) (Obs : Type w) : Type (max u v w) :=
  Nat → SliceFamily S I Obs

/-- **Temporary Factorization (`temporaryIsExactAtEpoch`, P1 construction, `0` axioms):**
during any epoch `t` in which `focusFiber (F t) C.dims` remains aligned with compile-time
`focusFiber C.family C.dims`, the compiled token `C.token` matches `focusFiber (F t) C.dims`
and preserves closure of any epoch-closed predicate `P`. -/
@[pillar P1 construction]
theorem temporaryIsExactAtEpoch
    {S : Type u} {I : Type v} {Obs : Type w} {Code : Type z}
    (F : TimeSliceFamily S I Obs) (C : CompiledToken S I Obs Code)
    (t : Nat) (P : S → Prop)
    (hAlign : ∀ s₁ s₂ : S, focusFiber (F t) C.dims s₁ s₂ ↔ focusFiber C.family C.dims s₁ s₂)
    (hClosed : Closed (focusFiber (F t) C.dims) P) :
    (∀ s₁ s₂ : S, C.token s₁ = C.token s₂ ↔ focusFiber (F t) C.dims s₁ s₂) ∧
    Closed (fun s₁ s₂ => C.token s₁ = C.token s₂) P := by
  have hTokenEquiv : ∀ s₁ s₂ : S, C.token s₁ = C.token s₂ ↔ focusFiber (F t) C.dims s₁ s₂ :=
    fun s₁ s₂ => (C.exactFactor s₁ s₂).trans (hAlign s₁ s₂).symm
  refine ⟨hTokenEquiv, ?_⟩
  intro x hx y hTokEq
  exact hClosed x hx y ((hTokenEquiv x y).mp hTokEq)

/-- **Impermanence Breaks Frozen Naming (`impermanenceBreaksFrozenName`, P1 obstruction, `0` axioms):**
when a compiled token `C` is exact for `F 0` (`hInit : C.family = F 0`) and agrees on `(s₁, s₂)`
at epoch `0`, any epoch `T` at which some constituent slice `d ∈ C.dims` drifts to split `(s₁, s₂)`
while splitting `ViableT`:
(1) leaves `C.token s₁ = C.token s₂` frozen by `C.exactFactor`;
(2) breaks `focusFiber (F T) C.dims s₁ s₂`;
(3) refutes every `C.token`-closed certificate for `ViableT`;
(4) defeats every frozen boolean decoder `dec : Code → Bool`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem impermanenceBreaksFrozenName
    {S : Type u} {I : Type v} {Obs : Type w} {Code : Type z}
    (F : TimeSliceFamily S I Obs) (C : CompiledToken S I Obs Code)
    (hInit : C.family = F 0) (T : Nat) (d : I) (hd : d ∈ C.dims)
    (ViableT : S → Prop) {s₁ s₂ : S}
    (hAgree0 : focusFiber (F 0) C.dims s₁ s₂)
    (hDriftT : (F T).slice d s₁ ≠ (F T).slice d s₂)
    (hV1 : ViableT s₁) (hnV2 : ¬ ViableT s₂) :
    (C.token s₁ = C.token s₂) ∧
    (¬ focusFiber (F T) C.dims s₁ s₂) ∧
    (∀ cert : S → Prop, Closed (fun x y => C.token x = C.token y) cert →
      ¬ ((∀ u, ViableT u → cert u) ∧ (∀ u, cert u → ViableT u))) ∧
    (∀ decode : Code → Bool, ¬ (decode (C.token s₁) = true ∧ decode (C.token s₂) = false)) := by
  have hPreFam : focusFiber C.family C.dims s₁ s₂ := by
    rw [hInit]
    exact hAgree0
  have hTokEq : C.token s₁ = C.token s₂ := (C.exactFactor s₁ s₂).mpr hPreFam
  have hNotFibT : ¬ focusFiber (F T) C.dims s₁ s₂ :=
    fun hFib => hDriftT (hFib d hd).symm
  refine ⟨hTokEq, hNotFibT,
    fun cert hClosed => (agreeRefutesClosedCert
      (Agree := fun x y => C.token x = C.token y) (PropU := ViableT)
      hTokEq hV1 hnV2 cert hClosed).2.2,
    fun decode hBoth => Bool.noConfusion (hBoth.1.symm.trans ((congrArg decode hTokEq).trans hBoth.2))⟩

private def shiftingCutFamily : TimeSliceFamily (Bool × Bool) TwoAxis Bool
  | 0 => staleTwoAxisFamily
  | _ + 1 => twoAxisFamily

/-- Concrete `0`-axiom witness on `Bool × Bool`: at epoch `0`, `staleCompiledToken` is an exact
factorization closing `u.1 = true`; at epoch `1`, `ax1` shifts to `u.2`, breaking all
`staleCompiledToken.token`-closed certificates and frozen decoders on `u.2 = true`. -/
theorem shiftingCutLanguageWitness :
    (∀ s₁ s₂ : Bool × Bool,
      staleCompiledToken.token s₁ = staleCompiledToken.token s₂ ↔
      focusFiber (shiftingCutFamily 0) staleCompiledToken.dims s₁ s₂) ∧
    Closed (fun s₁ s₂ => staleCompiledToken.token s₁ = staleCompiledToken.token s₂)
      (fun u : Bool × Bool => u.1 = true) ∧
    (staleCompiledToken.token (true, true) = staleCompiledToken.token (true, false)) ∧
    (¬ focusFiber (shiftingCutFamily 1) staleCompiledToken.dims (true, true) (true, false)) ∧
    (∀ cert : Bool × Bool → Prop,
      Closed (fun x y => staleCompiledToken.token x = staleCompiledToken.token y) cert →
      ¬ ((∀ u, u.2 = true → cert u) ∧ (∀ u, cert u → u.2 = true))) ∧
    (∀ decode : Bool → Bool,
      ¬ (decode (staleCompiledToken.token (true, true)) = true ∧
         decode (staleCompiledToken.token (true, false)) = false)) := by
  have hClosed0 : Closed (focusFiber (shiftingCutFamily 0) staleCompiledToken.dims)
      (fun u : Bool × Bool => u.1 = true) := by
    intro x hx y hFib
    have hAx0 := hFib .ax0 (List.mem_cons_self ..)
    exact hAx0.trans hx
  have hExact := temporaryIsExactAtEpoch shiftingCutFamily staleCompiledToken 0
    (fun u : Bool × Bool => u.1 = true) (fun _ _ => Iff.rfl) hClosed0
  have hAgree0 : focusFiber (shiftingCutFamily 0) staleCompiledToken.dims (true, true) (true, false) := by
    intro i hi
    cases hi with
    | head => rfl
    | tail _ h2 =>
      cases h2 with
      | head => rfl
      | tail _ hN => cases hN
  have hBroken := impermanenceBreaksFrozenName shiftingCutFamily staleCompiledToken
    rfl 1 .ax1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun u : Bool × Bool => u.2 = true) hAgree0 (fun h => Bool.noConfusion h)
    rfl (fun h => Bool.noConfusion h)
  exact ⟨hExact.1, hExact.2, hBroken.1, hBroken.2.1, hBroken.2.2.1, hBroken.2.2.2⟩

/-! ## 2. Non-Commuting Complementary Cuts (`波粒/测不准` Conceptual Relational Geometry) -/

/-- A disturbing observational cut yielding a readout `read : S → Obs` and a post-cut state `post : S → S`. -/
structure DisturbingCut (S : Type u) (Obs : Type v) where
  read : S → Obs
  post : S → S

/-- **Order-Dependent Cuts Refute Static Simultaneous Properties (`nonCommutingCutsRefuteStaticProperties`, P1 obstruction, `0` axioms):**
whenever measuring `A` shifts `B`'s subsequent readout (or symmetrically `B` shifts `A`'s readout),
no static simultaneous property map `prop : S → ObsA × ObsB` reproduces both sequential measurement
orders `(A then B)` and `(B then A)`. -/
@[pillar P1 obstruction]
theorem nonCommutingCutsRefuteStaticProperties
    {S : Type u} {ObsA : Type v} {ObsB : Type w}
    (A : DisturbingCut S ObsA) (B : DisturbingCut S ObsB) {s : S}
    (hNonComm : B.read (A.post s) ≠ B.read s ∨ A.read (B.post s) ≠ A.read s) :
    ¬ ∃ prop : S → ObsA × ObsB,
      prop s = (A.read s, B.read (A.post s)) ∧
      prop s = (A.read (B.post s), B.read s) := by
  intro ⟨prop, hAB, hBA⟩
  have hEq : (A.read s, B.read (A.post s)) = (A.read (B.post s), B.read s) :=
    hAB.symm.trans hBA
  cases hNonComm with
  | inl hB => exact hB (congrArg Prod.snd hEq)
  | inr hA => exact hA (congrArg Prod.fst hEq).symm

/-- Concrete `0`-axiom witness invoking `nonCommutingCutsRefuteStaticProperties` on `Bool × Bool`:
when `cutA` writes `.1` into `.2` and `cutB` writes `.2` into `.1`, no static property map on
`(true, false)` matches both sequential readout orders. -/
theorem disturbingCutTwoBitWitness :
    let cutA : DisturbingCut (Bool × Bool) Bool := ⟨fun p => p.1, fun p => (p.1, p.1)⟩
    let cutB : DisturbingCut (Bool × Bool) Bool := ⟨fun p => p.2, fun p => (p.2, p.2)⟩
    ¬ ∃ prop : Bool × Bool → Bool × Bool,
      prop (true, false) = (cutA.read (true, false), cutB.read (cutA.post (true, false))) ∧
      prop (true, false) = (cutA.read (cutB.post (true, false)), cutB.read (true, false)) := by
  intro cutA cutB
  exact nonCommutingCutsRefuteStaticProperties cutA cutB (s := (true, false))
    (Or.inl (fun h => Bool.noConfusion h))

/-- A relational disturbing cut yielding deterministic readout and non-deterministic post-cut support. -/
structure RelCut (S : Type u) (Obs : Type v) where
  read : S → Obs
  post : S → S → Prop

/-- A state `s` is sharp under relational cut `C` iff every post-`C` outcome preserves `C.read s`. -/
def IsSharp {S : Type u} {Obs : Type v} (C : RelCut S Obs) (s : S) : Prop :=
  ∀ s' : S, C.post s s' → C.read s' = C.read s

/-- A state `s` has spread under relational cut `C` iff `C.post s` supports two distinct readouts. -/
def HasSpread {S : Type u} {Obs : Type v} (C : RelCut S Obs) (s : S) : Prop :=
  ∃ s₁ s₂ : S, C.post s s₁ ∧ C.post s s₂ ∧ C.read s₁ ≠ C.read s₂

theorem notSharpOfHasSpread {S : Type u} {Obs : Type v}
    {C : RelCut S Obs} {s : S} (hSpread : HasSpread C s) : ¬ IsSharp C s := by
  intro hSharp
  rcases hSpread with ⟨s₁, s₂, hp1, hp2, hNe⟩
  exact hNe ((hSharp s₁ hp1).trans (hSharp s₂ hp2).symm)

/-- **Complementary Cuts Forbid Joint Sharpness (`complementaryCutsForbidJointSharpness`, P3 obstruction, `0` axioms):**
whenever sharpness under `A` forces spread under `B`, no state can be simultaneously sharp for
both cuts, and any cut `A` preparing `A`-sharp post-states drives every post-`A` outcome into
`HasSpread B`. -/
@[pillar P3 obstruction]
theorem complementaryCutsForbidJointSharpness
    {S : Type u} {ObsA : Type v} {ObsB : Type w}
    (A : RelCut S ObsA) (B : RelCut S ObsB)
    (hComp : ∀ s : S, IsSharp A s → HasSpread B s) :
    (∀ s : S, ¬ (IsSharp A s ∧ IsSharp B s)) ∧
    ((∀ s s' : S, A.post s s' → IsSharp A s') →
      ∀ s s' : S, A.post s s' → HasSpread B s') :=
  ⟨fun s ⟨hA, hB⟩ => notSharpOfHasSpread (hComp s hA) hB,
   fun hPrep s s' hPost => hComp s' (hPrep s s' hPost)⟩

/-- Four-state relational model for conjugate complementary cuts `cutP` and `cutW`. -/
inductive CompState where
  | p0
  | p1
  | w0
  | w1

private def compRead : CompState → Bool
  | .p0 => false
  | .p1 => true
  | .w0 => false
  | .w1 => true

private def cutP : RelCut CompState Bool where
  read := compRead
  post
    | .p0, s' => s' = .p0
    | .p1, s' => s' = .p1
    | .w0, s' => s' = .p0 ∨ s' = .p1
    | .w1, s' => s' = .p0 ∨ s' = .p1

private def cutW : RelCut CompState Bool where
  read := compRead
  post
    | .w0, s' => s' = .w0
    | .w1, s' => s' = .w1
    | .p0, s' => s' = .w0 ∨ s' = .w1
    | .p1, s' => s' = .w0 ∨ s' = .w1

private theorem cutPPostSharp : ∀ s s' : CompState, cutP.post s s' → IsSharp cutP s' := by
  intro s s' hPost u hu
  cases s with
  | p0 =>
    cases hPost
    cases hu
    rfl
  | p1 =>
    cases hPost
    cases hu
    rfl
  | w0 =>
    cases hPost with
    | inl h0 => subst h0; cases hu; rfl
    | inr h1 => subst h1; cases hu; rfl
  | w1 =>
    cases hPost with
    | inl h0 => subst h0; cases hu; rfl
    | inr h1 => subst h1; cases hu; rfl

private theorem cutWPostSharp : ∀ s s' : CompState, cutW.post s s' → IsSharp cutW s' := by
  intro s s' hPost u hu
  cases s with
  | w0 =>
    cases hPost
    cases hu
    rfl
  | w1 =>
    cases hPost
    cases hu
    rfl
  | p0 =>
    cases hPost with
    | inl h0 => subst h0; cases hu; rfl
    | inr h1 => subst h1; cases hu; rfl
  | p1 =>
    cases hPost with
    | inl h0 => subst h0; cases hu; rfl
    | inr h1 => subst h1; cases hu; rfl

/-- Concrete `0`-axiom 4-state witness proving mutual complementarity between `cutP` and `cutW`,
impossibility of joint sharpness at every state, preparation-spread reciprocity, and sequential
order non-commutativity (`cutP → cutP` yields only `false` from `.p0`, while `cutP → cutW → cutP`
reaches `.p1` with `true`). -/
theorem complementaryFourStateWitness :
    (∀ s : CompState, IsSharp cutP s → HasSpread cutW s) ∧
    (∀ s : CompState, IsSharp cutW s → HasSpread cutP s) ∧
    (∀ s : CompState, ¬ (IsSharp cutP s ∧ IsSharp cutW s)) ∧
    (∀ s s' : CompState, cutP.post s s' → HasSpread cutW s') ∧
    (∀ s₁ s₂ : CompState, cutP.post .p0 s₁ → cutP.post s₁ s₂ → cutP.read s₂ = false) ∧
    (∃ s₁ s₂ s₃ : CompState,
      cutP.post .p0 s₁ ∧ cutW.post s₁ s₂ ∧ cutP.post s₂ s₃ ∧ cutP.read s₃ = true) := by
  have hPW : ∀ s : CompState, IsSharp cutP s → HasSpread cutW s := by
    intro s hSharp
    cases s with
    | p0 => exact ⟨.w0, .w1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩
    | p1 => exact ⟨.w0, .w1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩
    | w0 =>
      exact False.elim (notSharpOfHasSpread
        ⟨.p0, .p1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩ hSharp)
    | w1 =>
      exact False.elim (notSharpOfHasSpread
        ⟨.p0, .p1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩ hSharp)
  have hWP : ∀ s : CompState, IsSharp cutW s → HasSpread cutP s := by
    intro s hSharp
    cases s with
    | w0 => exact ⟨.p0, .p1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩
    | w1 => exact ⟨.p0, .p1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩
    | p0 =>
      exact False.elim (notSharpOfHasSpread
        ⟨.w0, .w1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩ hSharp)
    | p1 =>
      exact False.elim (notSharpOfHasSpread
        ⟨.w0, .w1, Or.inl rfl, Or.inr rfl, fun h => Bool.noConfusion h⟩ hSharp)
  have hForbid := complementaryCutsForbidJointSharpness cutP cutW hPW
  refine ⟨hPW, hWP, hForbid.1, hForbid.2 cutPPostSharp, ?_, ?_⟩
  · intro s₁ s₂ h1 h2
    subst h1
    subst h2
    rfl
  · exact ⟨.p0, .w1, .p1, rfl, Or.inr rfl, Or.inr rfl, rfl⟩

/-! ## 3. Three Separate Cases (`恒僵` / `纯乱` / `生生不息`) -/

/-- Discrete deterministic orbit `t ↦ step^[t] s`. -/
def iterStep {S : Type u} (step : S → S) (s : S) : Nat → S
  | 0 => s
  | t + 1 => step (iterStep step s t)

/-- **Static Frozen World Needs No Adaptation (`frozenWorldTrivialReflexSuffices`, P2 construction, `0` axioms):**
whenever dynamics is everywhere stationary (`∀ s, step s = s`), every initial `Viable s₀` state
stays identical and inside `Gfp` forever with zero need for update or dimension opening. -/
@[pillar P2 construction]
theorem frozenWorldTrivialReflexSuffices {S : Type u}
    (step : S → S) (Viable : S → Prop)
    (hFrozen : ∀ s : S, step s = s)
    {s₀ : S} (hV0 : Viable s₀) :
    (∀ t : Nat, iterStep step s₀ t = s₀ ∧ Viable (iterStep step s₀ t)) ∧
    Gfp (guardBoxOp (fun x y => y = step x) Viable) s₀ := by
  have hIter : ∀ t : Nat, iterStep step s₀ t = s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show step (iterStep step s₀ k) = s₀
      rw [ih]
      exact hFrozen s₀
  have hPost : PostFixed (guardBoxOp (fun x y => y = step x) Viable) Viable := by
    intro x hx
    refine ⟨hx, ?_⟩
    intro y hy
    rw [hy, hFrozen x]
    exact hx
  refine ⟨fun t => ⟨hIter t, (hIter t).symm ▸ hV0⟩, gfpGreatest hPost s₀ hV0⟩

/-- **One Fiber Where Every Action Can Fail (`unsafeFiberRefutesSlicePolicy`):**
if, for one state `s₀` and each action `a`, the fiber `focusFiber F dims s₀` contains a `Safe` state
from which `a` can lead straight into `¬ Safe`, then no `focusFiber F dims`-respecting
policy `π : S → Act` can guarantee 1-step safety across `Safe`. The premise is about the fiber of
one state; the rest of the dynamics may be regular. -/
@[pillar P1 obstruction]
theorem unsafeFiberRefutesSlicePolicy
    {S : Type u} {I : Type v} {Obs : Type w} {Act : Type z}
    (F : SliceFamily S I Obs) (dims : List I)
    (dyn : S → Act → S → Prop) (Safe : S → Prop) (s₀ : S)
    (hChaos : ∀ a : Act, ∃ u u' : S,
      focusFiber F dims s₀ u ∧ Safe u ∧ dyn u a u' ∧ ¬ Safe u') :
    ¬ ∃ π : S → Act,
      (∀ x y : S, focusFiber F dims x y → π x = π y) ∧
      (∀ s : S, Safe s → ∀ s' : S, dyn s (π s) s' → Safe s') := by
  intro ⟨π, hResp, hSafePol⟩
  rcases hChaos (π s₀) with ⟨u, u', hFib, hSafeU, hDyn, hnSafeU'⟩
  have hAct : π u = π s₀ := (hResp s₀ u hFib).symm
  have hDynU : dyn u (π u) u' := hAct.symm ▸ hDyn
  exact hnSafeU' (hSafePol u hSafeU u' hDynU)

/-- The same statement as `IntersubjectiveField.emergentNodeSplitRefutesClosedCert`, proved by
applying it; kept under this name because a paper's citation list uses it. -/
theorem chaoticFiberSplitRefutesCert
    {S : Type u} {I : Type v} {Obs : Type w}
    (F : SliceFamily S I Obs) (dims : List I)
    (dyn : S → S → Prop) (Safe : S → Prop) {s₁ s₂ : S}
    (hFib : focusFiber F dims s₁ s₂)
    (hBox1 : Box dyn Safe s₁) (hnBox2 : ¬ Box dyn Safe s₂) :
    ∀ cert : S → Prop, Closed (focusFiber F dims) cert →
      ¬ ((∀ u, Box dyn Safe u → cert u) ∧ (∀ u, cert u → Box dyn Safe u)) :=
  emergentNodeSplitRefutesClosedCert F dims dyn Safe hFib hBox1 hnBox2

private def chaosDyn (s : Bool × Bool) (act : Bool) (s' : Bool × Bool) : Prop :=
  match s.2, act with
  | true, true => s' = (true, true)
  | false, false => s' = (true, false)
  | true, false => s' = (false, true)
  | false, true => s' = (false, false)

/-- Concrete `0`-axiom slice-blindness witness on `Bool × Bool`: an unblinded oracle
`πOracle p := p.2` keeps `Safe (p.1 = true)` forever, yet because `[.ax0]` merges `(true, true)`
and `(true, false)` across opposite safe actions, NO slice-respecting policy survives 1 step. -/
theorem pureChaosWitness :
    let Safe : Bool × Bool → Prop := fun p => p.1 = true
    (∃ πOracle : Bool × Bool → Bool,
      ∀ s : Bool × Bool, Safe s → ∀ s' : Bool × Bool, chaosDyn s (πOracle s) s' → Safe s') ∧
    (¬ ∃ π : Bool × Bool → Bool,
      (∀ x y : Bool × Bool, focusFiber twoAxisFamily [.ax0] x y → π x = π y) ∧
      (∀ s : Bool × Bool, Safe s → ∀ s' : Bool × Bool, chaosDyn s (π s) s' → Safe s')) := by
  intro Safe
  constructor
  · refine ⟨fun p => p.2, fun ⟨_, b⟩ _ s' hStep => ?_⟩
    cases b with
    | true =>
      subst hStep
      rfl
    | false =>
      subst hStep
      rfl
  · refine unsafeFiberRefutesSlicePolicy twoAxisFamily [.ax0] chaosDyn Safe (true, true) fun a => ?_
    cases a with
    | true =>
      refine ⟨(true, false), (false, false), ?_, rfl, rfl, fun h => Bool.noConfusion h⟩
      intro i hi
      cases hi with
      | head => rfl
      | tail _ hN => cases hN
    | false =>
      exact ⟨(true, true), (false, true),
        focusFiber_refl twoAxisFamily [.ax0] (true, true), rfl, rfl, fun h => Bool.noConfusion h⟩

/-- **Facts About One Token as the Slices Shift (`staleTokenFactsTogether`):**
lists separate facts. All but the last are about the token `staleCompiledToken` under
`shiftingCutFamily`. The last is about a stage on the same states that observes only the first bit,
and it is given a separating probe. No range or corridor between two extremes is stated:
(1) Coherent compression (`t = 0`): `staleCompiledToken` cuts cost strictly below online slice
    evaluation while closing `u.1 = true`;
(2) Impermanent drift (`t = 1`): `staleCompiledToken` goes blind to shifted `(shiftingCutFamily 1).slice .ax1`;
(3) Repair: reading `(staleCompiledToken.token, (shiftingCutFamily 1).slice .ax1)`
    restores an exact `Closed` certificate. Separately, on the stage that observes only `u.1`, with
    `u.2` as the given probe, `novelSplitOpenedByProbe` gives an `OpenDimExtension` that breaks
    sealing. The new bit is `u.2`, which the slice `.ax1` at `t = 1` already reads. -/
@[pillar P4 construction, refines Dao.Core.Kernel.Openness.openByProbe]
theorem staleTokenFactsTogether :
    (compiledLookupCost 1 < onlineSliceEvalCost (fun _ : TwoAxis => 1) staleCompiledToken.dims) ∧
    Closed (fun x y => staleCompiledToken.token x = staleCompiledToken.token y)
      (fun u : Bool × Bool => u.1 = true) ∧
    (∀ cert : Bool × Bool → Prop,
      Closed (fun x y => staleCompiledToken.token x = staleCompiledToken.token y) cert →
      ¬ ((∀ u, u.2 = true → cert u) ∧ (∀ u, cert u → u.2 = true))) ∧
    Closed (fun x y =>
      (staleCompiledToken.token x, (shiftingCutFamily 1).slice .ax1 x) =
      (staleCompiledToken.token y, (shiftingCutFamily 1).slice .ax1 y))
      (fun u : Bool × Bool => u.2 = true) ∧
    ¬ SealingConstraint
      (novelSplitOpenedByProbe
        (O := { State := Bool × Bool, Obs := Bool, Ctx := PUnit,
                obs := fun p => p.1, live := fun _ p => p.2 = true })
        (DynamicFiberSplit.ofAgreeWitness PUnit.unit (fun p => p.2) (fun _ => Iff.rfl)
          (a := (true, true)) (b := (true, false)) rfl rfl (fun h => Bool.noConfusion h))
        (fun b => b) rfl).base := by
  have hCost := compressionPreservesExactFocusAtUnitCost staleCompiledToken
    (Nat.le_refl 2) (fun _ => 1) (Nat.le_refl 1) (fun _ _ => Nat.le_refl 1)
  refine ⟨hCost.2.1,
    shiftingCutLanguageWitness.2.1,
    shiftingCutLanguageWitness.2.2.2.2.1,
    tokenDriftDecompressionWitness.2.2, ?_⟩
  exact (novelSplitOpenedByProbe _ _ rfl).breaksSealing

/-! ## 4. A Rule That Never Reads the Other Part, and Rollouts That Come Apart -/

/-- **Fixation Self-Sealing Blind Cycle (`fixationSelfSealingBlindCycle`, P1 obstruction, `0` axioms):**
when a two-level course `paced f h reads` satisfies `Unread f h` and starts in `Locked M favours h`:
(1) both healthy (`bGood`) and unhealthy (`bBad`) external contexts stay `Locked` at every step `t`;
(2) local state and rule `(share, rule)` evolve identically across `bGood` and `bBad` for all `t`;
(3) whenever external viability separates `cGood` and `cBad` at step `t`, every `(share, rule)`-closed
    certificate fails soundness/completeness (`agreeRefutesClosedCert`). -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem fixationSelfSealingBlindCycle
    {A : Type u} {B : Type v} {R : Type w}
    {P : (A × B) → (A × B) → Prop} {M : R → R → Prop}
    {favours : R → Prop} {f : (A × B) → R → (A × B)} {h : (A × B) → R → R}
    (hUnread : Unread f h)
    (hMRefl : ∀ g, M g g) (hMTrans : ∀ {x y z}, M x y → M y z → M x z)
    (hRaises : Raises P favours f) (hReads : ReadsShare P M h)
    (hUpper : ∀ {g g'}, M g g' → favours g → favours g')
    (reads : Nat → Bool) {a : A} {bGood bBad : B} {r : R}
    (hLockGood : Locked M favours h ((a, bGood), r))
    (hLockBad : Locked M favours h ((a, bBad), r)) :
    (∀ t : Nat,
      Locked M favours h (paced f h reads ((a, bGood), r) t) ∧
      Locked M favours h (paced f h reads ((a, bBad), r) t)) ∧
    (∀ t : Nat,
      (paced f h reads ((a, bGood), r) t).1.1 = (paced f h reads ((a, bBad), r) t).1.1 ∧
      (paced f h reads ((a, bGood), r) t).2 = (paced f h reads ((a, bBad), r) t).2) ∧
    (∀ (Viable : (A × B) × R → Prop) (t : Nat),
      Viable (paced f h reads ((a, bGood), r) t) →
      ¬ Viable (paced f h reads ((a, bBad), r) t) →
      ∀ cert : (A × B) × R → Prop,
        Closed (fun x y => x.1.1 = y.1.1 ∧ x.2 = y.2) cert →
        ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u))) := by
  refine ⟨fun t => ⟨?_, ?_⟩, fun t => ?_, fun Viable t hVG hnVB cert hClosed => ?_⟩
  · simpa using lockedStays hMRefl hMTrans hRaises hReads hUpper
      (reads := reads) (c := ((a, bGood), r)) (t := 0) hLockGood t
  · simpa using lockedStays hMRefl hMTrans hRaises hReads hUpper
      (reads := reads) (c := ((a, bBad), r)) (t := 0) hLockBad t
  · exact unreadCourse hUnread reads (c := ((a, bGood), r)) (c' := ((a, bBad), r)) rfl rfl t
  · have hMerge := unreadCourse hUnread reads
      (c := ((a, bGood), r)) (c' := ((a, bBad), r)) rfl rfl t
    exact (agreeRefutesClosedCert
      (Agree := fun x y : (A × B) × R => x.1.1 = y.1.1 ∧ x.2 = y.2) (PropU := Viable)
      hMerge hVG hnVB cert hClosed).2.2

/-- Local `(share, rule)` summary extracted after `t` steps of coupled trajectory rollout. -/
def localRollout {A : Type u} {B : Type v} {R : Type w}
    (f : (A × B) → R → (A × B)) (h : (A × B) → R → R)
    (reads : Nat → Bool) (t : Nat) (c : (A × B) × R) : A × R :=
  ((paced f h reads c t).1.1, (paced f h reads c t).2)

/-- **Rollouts That Come Apart Show That the Other Part Is Read
(`apartRolloutsShowReadingBeyond`):**
starting from two initial states `cGood := ((a, bGood), r)` and `cBad := ((a, bBad), r)` that
agree on `t = 0` local summary `(a, r)` while splitting `Viable`:
whenever `t`-step coupled dynamics pushes `localRollout` apart (`hApart`) and `Viable` factors
through `localRollout f h reads t` via `dec`:
(1) `¬ Unread f h` follows (`readsBeyondOfApart`); nothing is said about `Locked`;
(2) every coarse `t = 0` `(share, rule)`-closed cert fails to match `Viable`;
(3) adjoining the `t`-step coupled rollout strictly distinguishes `cGood` from `cBad`;
(4) `Viable` itself is `Closed` under the coupled rollout summary `((u.1.1, u.2), localRollout f h reads t u)`. -/
@[pillar P1 construction, refines Dao.Core.Kernel.Observation.wideningRefinesSeparates]
theorem apartRolloutsShowReadingBeyond
    {A : Type u} {B : Type v} {R : Type w}
    {f : (A × B) → R → (A × B)} {h : (A × B) → R → R}
    (reads : Nat → Bool) {a : A} {bGood bBad : B} {r : R} (t : Nat)
    (Viable : (A × B) × R → Prop) (dec : A × R → Prop)
    (hFactors : ∀ u : (A × B) × R, dec (localRollout f h reads t u) ↔ Viable u)
    (hVGood : Viable ((a, bGood), r)) (hnVBad : ¬ Viable ((a, bBad), r))
    (hApart : localRollout f h reads t ((a, bGood), r) ≠
      localRollout f h reads t ((a, bBad), r)) :
    (¬ Unread f h) ∧
    (¬ ∃ cert : (A × B) × R → Prop,
      Closed (fun x y => (x.1.1, x.2) = (y.1.1, y.2)) cert ∧ ∀ u, cert u ↔ Viable u) ∧
    (((a, r), localRollout f h reads t ((a, bGood), r)) ≠
     ((a, r), localRollout f h reads t ((a, bBad), r))) ∧
    Closed (fun x y => ((x.1.1, x.2), localRollout f h reads t x) =
      ((y.1.1, y.2), localRollout f h reads t y)) Viable := by
  have hApartPaced : ¬ ((paced f h reads ((a, bGood), r) t).1.1 =
      (paced f h reads ((a, bBad), r) t).1.1 ∧
      (paced f h reads ((a, bGood), r) t).2 =
      (paced f h reads ((a, bBad), r) t).2) := by
    intro ⟨h1, h2⟩
    apply hApart
    show ((paced f h reads ((a, bGood), r) t).1.1, (paced f h reads ((a, bGood), r) t).2) =
      ((paced f h reads ((a, bBad), r) t).1.1, (paced f h reads ((a, bBad), r) t).2)
    rw [h1, h2]
  have hNotUnread : ¬ Unread f h :=
    readsBeyondOfApart (c := ((a, bGood), r)) (c' := ((a, bBad), r)) rfl rfl hApartPaced
  have hWideClosed :
      Closed (fun x y => ((x.1.1, x.2), localRollout f h reads t x) =
        ((y.1.1, y.2), localRollout f h reads t y)) Viable := by
    intro x hx y hPairEq
    have hRollEq : localRollout f h reads t x = localRollout f h reads t y :=
      congrArg Prod.snd hPairEq
    exact (hFactors y).mp (hRollEq ▸ (hFactors x).mpr hx)
  have hSep := wideningRefinesSeparates
    (AgreeCoarse := fun x y : (A × B) × R => (x.1.1, x.2) = (y.1.1, y.2))
    (AgreeWide := fun x y : (A × B) × R =>
      ((x.1.1, x.2), localRollout f h reads t x) = ((y.1.1, y.2), localRollout f h reads t y))
    (PropU := Viable)
    (fun _ _ hEq => congrArg Prod.fst hEq)
    (u₁ := ((a, bGood), r)) (u₂ := ((a, bBad), r))
    rfl hVGood hnVBad
    ⟨Viable, hWideClosed, fun _ => Iff.rfl⟩
  exact ⟨hNotUnread, hSep.2.1, hSep.2.2.1, hWideClosed⟩

private def fixF : Nat × Bool → Nat → Nat × Bool
  | (a, b), _ => (a + 1, b)

private def fixH : Nat × Bool → Nat → Nat
  | _, r => r + 1

private def coF : Bool × Bool → Bool → Bool × Bool
  | (a, b), _ => (a, b)

private def coH : Bool × Bool → Bool → Bool
  | (_, b), _ => b

/-- Concrete `0`-axiom witness contrasting a non-stationary self-sealing fixated cycle
(`fixF (a, b) _ := (a + 1, b)`, `fixH _ r := r + 1`, monotonically growing while remaining `Unread`
and `Locked`, forever blind to failing `bBad = false`) vs. a rule `coH` defined to copy `B`,
whose `1`-step coupled rollout splits `((true, true), true)` from `((true, false), true)` and
closes `u.1.2 = true` via `apartRolloutsShowReadingBeyond`. -/
theorem fixationVsCoBecomingWitness :
    (∀ t : Nat,
      Locked Nat.le (fun r => 1 ≤ r) fixH (paced fixF fixH (fun _ => true) ((1, true), 1) t) ∧
      Locked Nat.le (fun r => 1 ≤ r) fixH (paced fixF fixH (fun _ => true) ((1, false), 1) t)) ∧
    (∀ t : Nat,
      (paced fixF fixH (fun _ => true) ((1, true), 1) t).1.1 =
      (paced fixF fixH (fun _ => true) ((1, false), 1) t).1.1 ∧
      (paced fixF fixH (fun _ => true) ((1, true), 1) t).2 =
      (paced fixF fixH (fun _ => true) ((1, false), 1) t).2) ∧
    (∀ cert : (Nat × Bool) × Nat → Prop,
      Closed (fun x y => x.1.1 = y.1.1 ∧ x.2 = y.2) cert →
      ¬ ((∀ u, u.1.2 = true → cert u) ∧ (∀ u, cert u → u.1.2 = true))) ∧
    (¬ Unread coF coH) ∧
    (localRollout coF coH (fun _ => true) 1 ((true, true), true) ≠
     localRollout coF coH (fun _ => true) 1 ((true, false), true)) ∧
    Closed (fun x y : (Bool × Bool) × Bool =>
      ((x.1.1, x.2), localRollout coF coH (fun _ => true) 1 x) =
      ((y.1.1, y.2), localRollout coF coH (fun _ => true) 1 y))
      (fun u : (Bool × Bool) × Bool => u.1.2 = true) := by
  have hFixUnread : Unread fixF fixH := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hFixRaises : Raises (fun x y : Nat × Bool => x.1 ≤ y.1) (fun r => 1 ≤ r) fixF :=
    fun (a, _) _ _ => Nat.le_succ a
  have hFixReads : ReadsShare (fun x y : Nat × Bool => x.1 ≤ y.1) Nat.le fixH :=
    fun _ _ _ _ _ hm => Nat.succ_le_succ hm
  have hFix := fixationSelfSealingBlindCycle
    (P := fun x y : Nat × Bool => x.1 ≤ y.1) (M := Nat.le) (favours := fun r => 1 ≤ r)
    hFixUnread Nat.le_refl Nat.le_trans hFixRaises hFixReads
    (fun hM hg => Nat.le_trans hg hM) (fun _ => true)
    (a := 1) (bGood := true) (bBad := false) (r := 1)
    ⟨Nat.le_refl 1, Nat.le_succ 1⟩ ⟨Nat.le_refl 1, Nat.le_succ 1⟩
  have hCoApart : localRollout coF coH (fun _ => true) 1 ((true, true), true) ≠
      localRollout coF coH (fun _ => true) 1 ((true, false), true) := by
    intro hEq
    exact Bool.noConfusion (congrArg Prod.snd hEq)
  have hCo := apartRolloutsShowReadingBeyond
    (reads := fun _ => true) (t := 1)
    (a := true) (bGood := true) (bBad := false) (r := true)
    (Viable := fun u : (Bool × Bool) × Bool => u.1.2 = true)
    (dec := fun p : Bool × Bool => p.2 = true)
    (hFactors := fun _ => Iff.rfl)
    rfl (fun h => Bool.noConfusion h) hCoApart
  refine ⟨hFix.1, hFix.2.1, fun cert hC => ?_, hCo.1, hCoApart, hCo.2.2.2⟩
  exact hFix.2.2 (fun u => u.1.2 = true) 0 rfl (fun hf => Bool.noConfusion hf) cert hC

/-! ## 5. Decoupled Proliferation & Host-Substrate Drain (`癌` as Abstract Multi-Scale Case) -/

/-- Joint state tracking shared host reserve and local subsystem mass. -/
structure HostSubState where
  hostReserve : Nat
  subMass : Nat

/-- **Coupled Feedback Preserves Host `Gfp` (`coupledFeedbackPreservesHostGfp`, P2 construction, `0` axioms):**
any coupled transition `R` respecting the host reserve floor keeps every starting state with
`floor ≤ s₀.hostReserve` inside the coinductive `Gfp` persistence basin forever. -/
@[pillar P2 construction, analogous_to Dao.Core.Dissipation.OrderedScale.neutralPairGfpViability]
theorem coupledFeedbackPreservesHostGfp
    (R : HostSubState → HostSubState → Prop) (floor : Nat)
    (hCoupled : ∀ s s' : HostSubState, R s s' → floor ≤ s.hostReserve → floor ≤ s'.hostReserve)
    {s₀ : HostSubState} (hInit : floor ≤ s₀.hostReserve) :
    Gfp (guardBoxOp R (fun s => floor ≤ s.hostReserve)) s₀ := by
  exact SoundFor.withinBest ⟨fun s hs s' hStep => hCoupled s s' hStep hs, fun _ h => h⟩ s₀ hInit

private theorem drainReachesZeroAux (run : Nat → HostSubState)
    (hDrain : ∀ t : Nat, 0 < (run t).hostReserve → (run (t + 1)).hostReserve + 1 ≤ (run t).hostReserve)
    (hZero : ∀ t : Nat, (run t).hostReserve = 0 → (run (t + 1)).hostReserve = 0) :
    ∀ (k t : Nat), (run t).hostReserve ≤ k → (run (t + k)).hostReserve = 0
  | 0, t, hLe => Nat.eq_zero_of_le_zero hLe
  | k + 1, t, hLe => by
    have hIdx : t + (k + 1) = (t + 1) + k := (Nat.add_succ t k).trans (Nat.succ_add t k).symm
    rw [hIdx]
    cases hRes : (run t).hostReserve with
    | zero =>
      have hNext0 : (run (t + 1)).hostReserve = 0 := hZero t hRes
      exact drainReachesZeroAux run hDrain hZero k (t + 1) (hNext0 ▸ Nat.zero_le k)
    | succ m =>
      have hStepDrain : (run (t + 1)).hostReserve + 1 ≤ m + 1 :=
        hRes ▸ hDrain t (hRes ▸ Nat.zero_lt_succ m)
      have hNextLeM : (run (t + 1)).hostReserve ≤ m := Nat.le_of_succ_le_succ hStepDrain
      have hSuccLe : m + 1 ≤ k + 1 := by
        rw [← hRes]
        exact hLe
      have hMLeK : m ≤ k := Nat.le_of_succ_le_succ hSuccLe
      exact drainReachesZeroAux run hDrain hZero k (t + 1) (Nat.le_trans hNextLeM hMLeK)

private theorem zeroStaysZero (run : Nat → HostSubState)
    (hZero : ∀ t : Nat, (run t).hostReserve = 0 → (run (t + 1)).hostReserve = 0)
    (t₀ : Nat) (hAt0 : (run t₀).hostReserve = 0) :
    ∀ k : Nat, (run (t₀ + k)).hostReserve = 0
  | 0 => hAt0
  | k + 1 =>
    have hNext := hZero (t₀ + k) (zeroStaysZero run hZero t₀ hAt0 k)
    (Nat.add_succ t₀ k).symm ▸ hNext

/-- **Decoupled Proliferation Exhausts Host and Self (`decoupledProliferationExhaustsHostAndSelf`, P2 obstruction, `0` axioms):**
when local `subMass` grows monotonically (`+1` or more per active step) while draining the shared
`hostReserve` (`+1` or more per step) with no coupled replenishment, and `SubViable` requires
`1 ≤ hostReserve`:
(1) `hostReserve` hits `0` in finite time `T = (run 0).hostReserve`;
(2) `hostReserve` stays `0` for all subsequent steps `T + k`;
(3) `¬ SubViable (run T)` (local proliferation destroys its own host substrate and itself);
(4) during every pre-collapse step (`0 < hostReserve`), `subMass` strictly rises while `hostReserve`
    strictly falls. -/
@[pillar P2 obstruction, analogous_to Dao.Core.Structure.ZiOperator.ziDiscreteUnfedExhausts]
theorem decoupledProliferationExhaustsHostAndSelf
    (run : Nat → HostSubState) (SubViable : HostSubState → Prop)
    (hDrain : ∀ t : Nat, 0 < (run t).hostReserve → (run (t + 1)).hostReserve + 1 ≤ (run t).hostReserve)
    (hZero : ∀ t : Nat, (run t).hostReserve = 0 → (run (t + 1)).hostReserve = 0)
    (hLocalRise : ∀ t : Nat, 0 < (run t).hostReserve → (run t).subMass + 1 ≤ (run (t + 1)).subMass)
    (hSubNeedsHost : ∀ s : HostSubState, SubViable s → 1 ≤ s.hostReserve) :
    ((run ((run 0).hostReserve)).hostReserve = 0) ∧
    (∀ k : Nat, (run ((run 0).hostReserve + k)).hostReserve = 0) ∧
    (¬ SubViable (run ((run 0).hostReserve))) ∧
    (∀ t : Nat, 0 < (run t).hostReserve →
      (run t).subMass < (run (t + 1)).subMass ∧ (run (t + 1)).hostReserve < (run t).hostReserve) := by
  have hHit0 : (run ((run 0).hostReserve)).hostReserve = 0 := by
    have hZ := drainReachesZeroAux run hDrain hZero ((run 0).hostReserve) 0 (Nat.le_refl _)
    rw [Nat.zero_add] at hZ
    exact hZ
  have hStay0 : ∀ k : Nat, (run ((run 0).hostReserve + k)).hostReserve = 0 :=
    zeroStaysZero run hZero ((run 0).hostReserve) hHit0
  have hDead : ¬ SubViable (run ((run 0).hostReserve)) := fun hV => by
    have h1 : 1 ≤ 0 := hHit0 ▸ hSubNeedsHost _ hV
    exact Nat.not_succ_le_zero 0 h1
  refine ⟨hHit0, hStay0, hDead, fun t hPos => ⟨?_, ?_⟩⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hLocalRise t hPos)
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hDrain t hPos)

/-- Any proxy certificate reading only `subMass` fails whenever a coupled viable state and a
collapsed zero-reserve state share the same `subMass` scalar. -/
theorem subMassOnlyProxyBlindToHostCollapse
    (SubViable : HostSubState → Prop) {sHealthy sCollapsed : HostSubState}
    (hSameMass : sHealthy.subMass = sCollapsed.subMass)
    (hYes : SubViable sHealthy) (hNo : ¬ SubViable sCollapsed) :
    ∀ cert : HostSubState → Prop,
      Closed (fun x y => x.subMass = y.subMass) cert →
      ¬ ((∀ s, SubViable s → cert s) ∧ (∀ s, cert s → SubViable s)) :=
  fun cert hClosed =>
    (agreeRefutesClosedCert
      (Agree := fun x y : HostSubState => x.subMass = y.subMass) (PropU := SubViable)
      hSameMass hYes hNo cert hClosed).2.2

private def coupledHostRun : HostSubState → HostSubState → Prop
  | ⟨_, m⟩, ⟨h', m'⟩ => h' = 3 ∧ m' = m + 1

private def drainRun : Nat → HostSubState
  | 0 => ⟨3, 1⟩
  | 1 => ⟨2, 2⟩
  | 2 => ⟨1, 3⟩
  | _ + 3 => ⟨0, 4⟩

/-- Concrete `0`-axiom witness starting from `⟨3, 1⟩`: dynamic coupled feedback grows `subMass`
while preserving `3 ≤ hostReserve` in `Gfp` forever, whereas decoupled proliferation drives
`subMass` `1 → 2 → 3 → 4` while draining `hostReserve` `3 → 2 → 1 → 0`, staying `0` thereafter,
killing `SubViable` at step `3`, and blinding every `subMass`-only certificate at `(⟨3, 4⟩, ⟨0, 4⟩)`. -/
theorem decoupledProliferationWitness :
    Gfp (guardBoxOp coupledHostRun (fun s => 3 ≤ s.hostReserve)) ⟨3, 1⟩ ∧
    ((drainRun 3).hostReserve = 0) ∧
    (∀ k : Nat, (drainRun (3 + k)).hostReserve = 0) ∧
    (¬ (fun s : HostSubState => 1 ≤ s.hostReserve) (drainRun 3)) ∧
    (∀ t : Nat, 0 < (drainRun t).hostReserve →
      (drainRun t).subMass < (drainRun (t + 1)).subMass ∧
      (drainRun (t + 1)).hostReserve < (drainRun t).hostReserve) ∧
    (∀ cert : HostSubState → Prop,
      Closed (fun x y => x.subMass = y.subMass) cert →
      ¬ ((∀ s, 1 ≤ s.hostReserve → cert s) ∧ (∀ s, cert s → 1 ≤ s.hostReserve))) := by
  have hGfp : Gfp (guardBoxOp coupledHostRun (fun s => 3 ≤ s.hostReserve)) ⟨3, 1⟩ :=
    coupledFeedbackPreservesHostGfp coupledHostRun 3
      (fun ⟨_, _⟩ ⟨h', _⟩ hStep _ => by rw [hStep.1]; exact Nat.le_refl 3)
      (Nat.le_refl 3)
  have hDrain : ∀ t : Nat, 0 < (drainRun t).hostReserve →
      (drainRun (t + 1)).hostReserve + 1 ≤ (drainRun t).hostReserve := by
    intro t hPos
    cases t with
    | zero => exact Nat.le_refl 3
    | succ t1 =>
      cases t1 with
      | zero => exact Nat.le_refl 2
      | succ t2 =>
        cases t2 with
        | zero => exact Nat.le_refl 1
        | succ _ => exact False.elim (Nat.lt_irrefl 0 hPos)
  have hZero : ∀ t : Nat, (drainRun t).hostReserve = 0 → (drainRun (t + 1)).hostReserve = 0 := by
    intro t hZ
    cases t with
    | zero => exact False.elim (Nat.noConfusion hZ)
    | succ t1 =>
      cases t1 with
      | zero => exact False.elim (Nat.noConfusion hZ)
      | succ t2 =>
        cases t2 with
        | zero => exact False.elim (Nat.noConfusion hZ)
        | succ _ => rfl
  have hRise : ∀ t : Nat, 0 < (drainRun t).hostReserve →
      (drainRun t).subMass + 1 ≤ (drainRun (t + 1)).subMass := by
    intro t hPos
    cases t with
    | zero => exact Nat.le_refl 2
    | succ t1 =>
      cases t1 with
      | zero => exact Nat.le_refl 3
      | succ t2 =>
        cases t2 with
        | zero => exact Nat.le_refl 4
        | succ _ => exact False.elim (Nat.lt_irrefl 0 hPos)
  have hCollapse := decoupledProliferationExhaustsHostAndSelf drainRun
    (fun s => 1 ≤ s.hostReserve) hDrain hZero hRise (fun _ h => h)
  have hBlind : ∀ cert : HostSubState → Prop,
      Closed (fun x y => x.subMass = y.subMass) cert →
      ¬ ((∀ s, 1 ≤ s.hostReserve → cert s) ∧ (∀ s, cert s → 1 ≤ s.hostReserve)) :=
    subMassOnlyProxyBlindToHostCollapse (fun s => 1 ≤ s.hostReserve)
      (sHealthy := ⟨3, 4⟩) (sCollapsed := drainRun 3) rfl (Nat.succ_le_succ (Nat.zero_le 2))
      hCollapse.2.2.1
  exact ⟨hGfp, hCollapse.1, hCollapse.2.1, hCollapse.2.2.1, hCollapse.2.2.2, hBlind⟩

/-! ## 6. Permanent Epistemic Firewall (`验 ⊭`) -/

/-- Finite prefix extractor reading only `subMass` across steps `0..T`. -/
def massPrefix : Nat → (Nat → HostSubState) → List Nat
  | 0, tr => [(tr 0).subMass]
  | n + 1, tr => (tr (n + 1)).subMass :: massPrefix n tr

private theorem massPrefixEqOfAgree {T : Nat} {tr₁ tr₂ : Nat → HostSubState} :
    ∀ n : Nat, n ≤ T → (∀ t, t ≤ T → (tr₁ t).subMass = (tr₂ t).subMass) →
      massPrefix n tr₁ = massPrefix n tr₂
  | 0, h0, hAgree => congrArg (fun x => [x]) (hAgree 0 h0)
  | n + 1, hSucc, hAgree => by
    have hSub : n ≤ T := Nat.le_trans (Nat.le_succ n) hSucc
    have ih := massPrefixEqOfAgree n hSub hAgree
    have hHead := hAgree (n + 1) hSucc
    change (tr₁ (n + 1)).subMass :: massPrefix n tr₁ = (tr₂ (n + 1)).subMass :: massPrefix n tr₂
    rw [hHead, ih]

private theorem natSubEqZeroOfLe : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => Nat.zero_sub _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h =>
    (Nat.succ_sub_succ a b).trans (natSubEqZeroOfLe (Nat.le_of_succ_le_succ h))

private theorem natSubPosOfLt {a b : Nat} (h : a < b) : 0 < b - a := by
  cases Nat.le.dest h with
  | intro r hr =>
    have hb : b = a + (r + 1) := by
      rw [← hr, Nat.succ_add a r, Nat.add_succ a r]
    rw [hb, Dao.Core.Kernel.Arithmetic.addSubCancelLeft]
    exact Nat.zero_lt_succ r

/-- **Sub-Mass Prefix Blind to Host Drain (`subMassPrefixBlindToHostDrain`, `0` axioms, `验 ⊭`):**
for any horizon `T`, define the unified legal trajectory class `Legal` from `⟨T + 1, 1⟩` generated by
either `coupledStep` or `drainStep`. Both `coupledTrace` and `drainTrace` lie in `Legal` and emit
identical `subMass` histories across `0..T`, while `drainTrace` exhausts `hostReserve` to `0` at
`T + 1`, fooling every `Legal`-sound alarm and refuting every `Closed` / prefix-factored cert. -/
theorem subMassPrefixBlindToHostDrain (T : Nat) :
    let coupledTrace : Nat → HostSubState := fun t => ⟨T + 1, t + 1⟩
    let drainTrace : Nat → HostSubState :=
      fun t => ⟨(T + 1) - t, cond (Nat.ble t (T + 1)) (t + 1) (T + 2)⟩
    let coupledStep : HostSubState → HostSubState → Prop :=
      fun s s' => s'.hostReserve = T + 1 ∧ s'.subMass = s.subMass + 1
    let drainStep : HostSubState → HostSubState → Prop := fun s s' =>
      (0 < s.hostReserve ∧ s'.hostReserve + 1 = s.hostReserve ∧ s'.subMass = s.subMass + 1) ∨
      (s.hostReserve = 0 ∧ s'.hostReserve = 0 ∧ s'.subMass = s.subMass)
    let Legal : (Nat → HostSubState) → Prop := fun tr =>
      tr 0 = ⟨T + 1, 1⟩ ∧
      ((∀ t, coupledStep (tr t) (tr (t + 1))) ∨ (∀ t, drainStep (tr t) (tr (t + 1))))
    (Legal coupledTrace ∧ Legal drainTrace) ∧
    massPrefix T coupledTrace = massPrefix T drainTrace ∧
    Gfp (guardBoxOp coupledStep (fun s => T + 1 ≤ s.hostReserve)) (coupledTrace 0) ∧
    (∀ t, 1 ≤ (coupledTrace t).hostReserve) ∧
    ((drainTrace (T + 1)).hostReserve = 0 ∧ ¬ (∀ t, 1 ≤ (drainTrace t).hostReserve)) ∧
    (∀ monitorFlags : List Nat → Bool,
      (∀ tr, Legal tr → (∀ t, 1 ≤ (tr t).hostReserve) → monitorFlags (massPrefix T tr) = false) →
      monitorFlags (massPrefix T drainTrace) = false) ∧
    (∀ cert : (Nat → HostSubState) → Prop,
      Closed (fun a b => massPrefix T a = massPrefix T b) cert →
      ¬ ((∀ tr, Legal tr → (∀ t, 1 ≤ (tr t).hostReserve) → cert tr) ∧
         (∀ tr, Legal tr → cert tr → (∀ t, 1 ≤ (tr t).hostReserve)))) ∧
    (∀ clf : List Nat → Prop,
      ¬ ((∀ tr, Legal tr → (∀ t, 1 ≤ (tr t).hostReserve) → clf (massPrefix T tr)) ∧
         (∀ tr, Legal tr → clf (massPrefix T tr) → (∀ t, 1 ≤ (tr t).hostReserve)))) := by
  intro coupledTrace drainTrace coupledStep drainStep Legal
  have hPrefixEq : massPrefix T coupledTrace = massPrefix T drainTrace :=
    massPrefixEqOfAgree T (Nat.le_refl T) fun t ht => by
      have hLe : t ≤ T + 1 := Nat.le_trans ht (Nat.le_succ T)
      have hBle : Nat.ble t (T + 1) = true := (Dao.Core.Kernel.Arithmetic.natBleTrueIff t (T + 1)).mpr hLe
      change t + 1 = cond (Nat.ble t (T + 1)) (t + 1) (T + 2)
      rw [hBle]
      rfl
  have hGfp : Gfp (guardBoxOp coupledStep (fun s => T + 1 ≤ s.hostReserve)) (coupledTrace 0) :=
    coupledFeedbackPreservesHostGfp coupledStep (T + 1)
      (fun _ s' hStep _ => by rw [hStep.1]; exact Nat.le_refl (T + 1))
      (Nat.le_refl (T + 1))
  have hGood : ∀ t, 1 ≤ (coupledTrace t).hostReserve :=
    fun _ => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le T)) (Nat.le_refl (T + 1))
  have hDrain : ∀ t : Nat, 0 < (drainTrace t).hostReserve →
      (drainTrace (t + 1)).hostReserve + 1 ≤ (drainTrace t).hostReserve := by
    intro t hPos
    have hLt : t < T + 1 := by
      cases Nat.lt_or_ge t (T + 1) with
      | inl h => exact h
      | inr hGe =>
        have hEq0 : (T + 1) - t = 0 := natSubEqZeroOfLe hGe
        exact False.elim (Nat.lt_irrefl 0 (hEq0 ▸ hPos))
    have hSub : (T + 1) - (t + 1) + 1 = (T + 1) - t := by
      have hLe : t + 1 ≤ T + 1 := hLt
      apply Dao.Core.Kernel.Arithmetic.addRightCancel t
      have h1 : (T + 1) - (t + 1) + 1 + t = (T + 1) - (t + 1) + (t + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 t]
      rw [h1, Dao.Core.Kernel.Arithmetic.subAddCancel hLe,
        Dao.Core.Kernel.Arithmetic.subAddCancel (Nat.le_of_lt hLt)]
    change (T + 1) - (t + 1) + 1 ≤ (T + 1) - t
    rw [hSub]
    exact Nat.le_refl _
  have hZero : ∀ t : Nat, (drainTrace t).hostReserve = 0 →
      (drainTrace (t + 1)).hostReserve = 0 := by
    intro t hZ
    have hGe : T + 1 ≤ t := by
      cases Nat.lt_or_ge t (T + 1) with
      | inr h => exact h
      | inl hLt =>
        have hPos : 0 < (T + 1) - t := natSubPosOfLt hLt
        exact False.elim (Nat.lt_irrefl 0 (hZ ▸ hPos))
    exact natSubEqZeroOfLe (Nat.le_trans hGe (Nat.le_succ t))
  have hLocalRise : ∀ t : Nat, 0 < (drainTrace t).hostReserve →
      (drainTrace t).subMass + 1 ≤ (drainTrace (t + 1)).subMass := by
    intro t hPos
    have hLt : t < T + 1 := by
      cases Nat.lt_or_ge t (T + 1) with
      | inl h => exact h
      | inr hGe =>
        have hEq0 : (T + 1) - t = 0 := natSubEqZeroOfLe hGe
        exact False.elim (Nat.lt_irrefl 0 (hEq0 ▸ hPos))
    have hBle1 : Nat.ble t (T + 1) = true :=
      (Dao.Core.Kernel.Arithmetic.natBleTrueIff t (T + 1)).mpr (Nat.le_of_lt hLt)
    have hBle2 : Nat.ble (t + 1) (T + 1) = true :=
      (Dao.Core.Kernel.Arithmetic.natBleTrueIff (t + 1) (T + 1)).mpr hLt
    change cond (Nat.ble t (T + 1)) (t + 1) (T + 2) + 1 ≤
      cond (Nat.ble (t + 1) (T + 1)) (t + 2) (T + 2)
    rw [hBle1, hBle2]
    exact Nat.le_refl (t + 2)
  have hLegalGood : Legal coupledTrace :=
    ⟨rfl, Or.inl fun _ => ⟨rfl, rfl⟩⟩
  have hDrainInit : drainTrace 0 = ⟨T + 1, 1⟩ := by
    have hBle0 : Nat.ble 0 (T + 1) = true :=
      (Dao.Core.Kernel.Arithmetic.natBleTrueIff 0 (T + 1)).mpr (Nat.zero_le (T + 1))
    change (⟨(T + 1) - 0, cond (Nat.ble 0 (T + 1)) 1 (T + 2)⟩ : HostSubState) = ⟨T + 1, 1⟩
    rw [Nat.sub_zero, hBle0]
    rfl
  have hLegalBad : Legal drainTrace := by
    refine ⟨hDrainInit, Or.inr fun t => ?_⟩
    cases Nat.lt_or_ge t (T + 1) with
    | inl hLt =>
      have hSub : (T + 1) - (t + 1) + 1 = (T + 1) - t := by
        apply Dao.Core.Kernel.Arithmetic.addRightCancel t
        have h1 : (T + 1) - (t + 1) + 1 + t = (T + 1) - (t + 1) + (t + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 t]
        rw [h1, Dao.Core.Kernel.Arithmetic.subAddCancel hLt,
          Dao.Core.Kernel.Arithmetic.subAddCancel (Nat.le_of_lt hLt)]
      have hBle1 : Nat.ble t (T + 1) = true :=
        (Dao.Core.Kernel.Arithmetic.natBleTrueIff t (T + 1)).mpr (Nat.le_of_lt hLt)
      have hBle2 : Nat.ble (t + 1) (T + 1) = true :=
        (Dao.Core.Kernel.Arithmetic.natBleTrueIff (t + 1) (T + 1)).mpr hLt
      have hMassInc : (drainTrace (t + 1)).subMass = (drainTrace t).subMass + 1 := by
        change cond (Nat.ble (t + 1) (T + 1)) (t + 2) (T + 2) =
          cond (Nat.ble t (T + 1)) (t + 1) (T + 2) + 1
        rw [hBle1, hBle2]
        rfl
      exact Or.inl ⟨natSubPosOfLt hLt, hSub, hMassInc⟩
    | inr hGe =>
      have hBleNext : Nat.ble (t + 1) (T + 1) = false :=
        (Dao.Core.Kernel.Arithmetic.natBleFalseIff (t + 1) (T + 1)).mpr (Nat.lt_succ_of_le hGe)
      have hMassConst : (drainTrace (t + 1)).subMass = (drainTrace t).subMass := by
        cases Nat.eq_or_lt_of_le hGe with
        | inl hEq =>
          have hBleCur : Nat.ble t (T + 1) = true :=
            (Dao.Core.Kernel.Arithmetic.natBleTrueIff t (T + 1)).mpr (Nat.le_of_eq hEq.symm)
          change cond (Nat.ble (t + 1) (T + 1)) (t + 2) (T + 2) =
            cond (Nat.ble t (T + 1)) (t + 1) (T + 2)
          rw [hBleNext, hBleCur]
          change T + 2 = t + 1
          rw [← hEq]
        | inr hGt =>
          have hBleCur : Nat.ble t (T + 1) = false :=
            (Dao.Core.Kernel.Arithmetic.natBleFalseIff t (T + 1)).mpr hGt
          change cond (Nat.ble (t + 1) (T + 1)) (t + 2) (T + 2) =
            cond (Nat.ble t (T + 1)) (t + 1) (T + 2)
          rw [hBleNext, hBleCur]
          rfl
      exact Or.inr ⟨natSubEqZeroOfLe hGe,
        natSubEqZeroOfLe (Nat.le_trans hGe (Nat.le_succ t)),
        hMassConst⟩
  have hCollapse := decoupledProliferationExhaustsHostAndSelf drainTrace
    (fun s => 1 ≤ s.hostReserve) hDrain hZero hLocalRise (fun _ h => h)
  have hHit0 : (drainTrace (T + 1)).hostReserve = 0 := by
    have hInit : (drainTrace 0).hostReserve = T + 1 := Nat.sub_zero (T + 1)
    exact hInit ▸ hCollapse.1
  have hNotBad : ¬ (∀ t, 1 ≤ (drainTrace t).hostReserve) := fun hAll => by
    have h1 := hAll (T + 1)
    rw [hHit0] at h1
    exact Nat.not_succ_le_zero 0 h1
  have hNoClosed : ∀ cert : (Nat → HostSubState) → Prop,
      Closed (fun a b => massPrefix T a = massPrefix T b) cert →
      ¬ ((∀ tr, Legal tr → (∀ t, 1 ≤ (tr t).hostReserve) → cert tr) ∧
         (∀ tr, Legal tr → cert tr → (∀ t, 1 ≤ (tr t).hostReserve))) :=
    fun cert hClosed ⟨hComp, hSound⟩ =>
      hNotBad (hSound drainTrace hLegalBad
        (hClosed coupledTrace (hComp coupledTrace hLegalGood hGood) drainTrace hPrefixEq))
  refine ⟨⟨hLegalGood, hLegalBad⟩, hPrefixEq, hGfp, hGood, ⟨hHit0, hNotBad⟩, ?_, hNoClosed, ?_⟩
  · intro monitorFlags hSound
    exact soundPrefixMonitorPassesBad massPrefix T
      (TailProp := fun tr => Legal tr ∧ ∀ t, 1 ≤ (tr t).hostReserve)
      hPrefixEq ⟨hLegalGood, hGood⟩ monitorFlags
      (fun tr ⟨hL, hS⟩ => hSound tr hL hS)
  · intro clf
    exact hNoClosed (fun tr => clf (massPrefix T tr)) (prefixFactoredClosed massPrefix T clf)

end Dao.Core.Extensions.ImpermanentBecoming
