import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Guarantee
import Dao.Core.Dissipation.Deadlines

set_option genInjectivity false

/-!
# Context-Keyed Serial Streams, Contractive Sync, and Non-Tree Crossing (`Dao.Core.Communication.SerialStream`)

Minimal `0`-axiom `Init`-only formalization of structural separations for serial
operator-stream dynamics and cross-model / staged correspondence:
1. Context-keyed transition steps `(cover, prior, alt)` are non-collapsible onto bare word streams.
2. Contractive synchronization (`Synced`) is equivalent to a joint non-injective task-quotient
   reset (`ResetsOn`), whereas surjective/bijective operator streams (`toggleStep`) never reset or sync.
3. Surface synchronization on a coarse quotient permits latent `Response.conflict` until an
   orthogonal pre-cut probe restores `Response.Shared`, while an absorbing post-cut state blocks return.
4. Crossing spans `(0, 2)` and `(1, 3)` refute proper LIFO nesting (`ProperlyNested`), and
   flattening them to a single flat scope induces `FiberSplit`.
5. Cross-model correspondence (`CrossModelCorrespondence`): non-alternating `BackwardStepCover`
   transfers `ViabilityKernel` (`□ Safe`), `ForwardStepWitness` transfers `Reach`, their combination
   transfers `OpenFuture`, and concrete witnesses refute alternating `Guarantee.Simulation` for
   `□ Safe` and forward-only simulation for `OpenFuture`.
6. Boundary seals (`LossyFaceSealSameTimed`): `SameTimed` preserves positive tests (`holds`,
   `Gfp`/`Lfp`), cross-space seals transfer guarantees under `Simulation`, and a `TimedState`
   counterexample shows Rule 1 (`face (embed z) = z`) alone fails bidirectional `SameTimed`.
7. Dimension-expanding stage migration (`ReflexiveEvolutionMigrate`): `StageMigration` preserves
   projection `ViabilityKernel` safety and prevents silent `false → true` obligation discharge,
   while resolving a prior `FiberSplit` via an explicit `regen` coordinate.
-/

namespace Dao.Core.Communication.SerialStream

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Observation Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Continuation Dao.Core.Dissipation.Deadlines

universe u v w z

section KeyedStreams

/-- Apply a context-keyed single-token operator step along a finite serial word. -/
def runUnder {K : Type u} {S : Type v} {W : Type w}
    (step : K → S → W → S) (k : K) (s : S) (ws : List W) : S :=
  ws.foldl (step k) s

/-- A bare (key-oblivious) transition function reproduces `runUnder` for all keys and words
iff `step` is already key-independent. -/
theorem bareStreamExactIffKeyIndep {K : Type u} {S : Type v} {W : Type w}
    (k₀ : K) (step : K → S → W → S) :
    (∃ bare : S → W → S, ∀ k s ws, ws.foldl bare s = runUnder step k s ws) ↔
      ∀ k₁ k₂ s w, step k₁ s w = step k₂ s w := by
  constructor
  · rintro ⟨bare, hbare⟩ k₁ k₂ s w
    have h1 : bare s w = step k₁ s w := hbare k₁ s [w]
    have h2 : bare s w = step k₂ s w := hbare k₂ s [w]
    exact h1.symm.trans h2
  · intro hindep
    refine ⟨step k₀, fun k s ws => ?_⟩
    induction ws generalizing s with
    | nil => rfl
    | cons w ws ih =>
      show ws.foldl (step k₀) (step k₀ s w) = ws.foldl (step k) (step k s w)
      have hs : step k₀ s w = step k s w := hindep k₀ k s w
      exact Eq.trans (ih (step k₀ s w)) (congrArg (fun x => ws.foldl (step k) x) hs)

/-- Minimal finite 3-key transition `(cover, prior, alt)` on `Bool` states. -/
def ablationStep (k : Bool × Bool × Bool) (s : Bool) (_ : Unit) : Bool :=
  Bool.xor k.1 (Bool.xor k.2.1 (Bool.xor k.2.2 s))

theorem coverAblationSplits :
    runUnder ablationStep (false, false, false) false [()] ≠
      runUnder ablationStep (true, false, false) false [()] :=
  fun h => Bool.noConfusion h

theorem priorAblationSplits :
    runUnder ablationStep (false, false, false) false [()] ≠
      runUnder ablationStep (false, true, false) false [()] :=
  fun h => Bool.noConfusion h

theorem altAblationSplits :
    runUnder ablationStep (false, false, false) false [()] ≠
      runUnder ablationStep (false, false, true) false [()] :=
  fun h => Bool.noConfusion h

theorem ablationNotBareRepresentable :
    ¬ ∃ bare : Bool → Unit → Bool,
        ∀ k s ws, ws.foldl bare s = runUnder ablationStep k s ws := by
  intro h
  have hindep := (bareStreamExactIffKeyIndep (false, false, false) ablationStep).mp h
  exact coverAblationSplits (hindep (false, false, false) (true, false, false) false ())

end KeyedStreams

section ContractiveSync

/-- A word `ws` resets every initial state to a single readout value `z`. -/
def ResetsOn {S : Type u} {W : Type v} {Z : Type w}
    (step : S → W → S) (q : S → Z) (ws : List W) (z : Z) : Prop :=
  ∀ s, q (ws.foldl step s) = z

/-- Two heterogeneous systems synchronize on word `ws` iff their readouts agree for all initial states. -/
def Synced {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (step₁ : S₁ → W → S₁) (step₂ : S₂ → W → S₂)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) : Prop :=
  ∀ s₁ s₂, q₁ (ws.foldl step₁ s₁) = q₂ (ws.foldl step₂ s₂)

/-- Joint synchronization on `ws` is equivalent to a joint quotient reset on both sides. -/
theorem syncedIffJointReset {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (s₁₀ : S₁) (s₂₀ : S₂)
    (step₁ : S₁ → W → S₁) (step₂ : S₂ → W → S₂)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) :
    Synced step₁ step₂ q₁ q₂ ws ↔
      ∃ z, ResetsOn step₁ q₁ ws z ∧ ResetsOn step₂ q₂ ws z := by
  constructor
  · intro hSync
    refine ⟨q₁ (ws.foldl step₁ s₁₀), ?_, ?_⟩
    · intro s₁
      exact (hSync s₁ s₂₀).trans (hSync s₁₀ s₂₀).symm
    · intro s₂
      exact (hSync s₁₀ s₂).symm
  · rintro ⟨z, h₁, h₂⟩ s₁ s₂
    exact (h₁ s₁).trans (h₂ s₂).symm

/-- A readout-preserving equivariant bridge between two state spaces. -/
def Bridge {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (step₁ : S₁ → W → S₁) (step₂ : S₂ → W → S₂)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (h : S₁ → S₂) : Prop :=
  (∀ s₁, q₂ (h s₁) = q₁ s₁) ∧ (∀ s₁ w, h (step₁ s₁ w) = step₂ (h s₁) w)

theorem bridgeFoldl {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    {step₁ : S₁ → W → S₁} {step₂ : S₂ → W → S₂}
    {q₁ : S₁ → Z} {q₂ : S₂ → Z} {h : S₁ → S₂}
    (hb : Bridge step₁ step₂ q₁ q₂ h) (ws : List W) (s₁ : S₁) :
    h (ws.foldl step₁ s₁) = ws.foldl step₂ (h s₁) := by
  induction ws generalizing s₁ with
  | nil => rfl
  | cons w ws ih =>
    show h (ws.foldl step₁ (step₁ s₁ w)) = ws.foldl step₂ (step₂ (h s₁) w)
    exact (ih (step₁ s₁ w)).trans (congrArg (fun x => ws.foldl step₂ x) (hb.2 s₁ w))

/-- A reset on side 1 propagates across a surjective equivariant bridge to yield joint sync. -/
theorem resetWithSurjBridgeSynced {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    {step₁ : S₁ → W → S₁} {step₂ : S₂ → W → S₂}
    {q₁ : S₁ → Z} {q₂ : S₂ → Z} {h : S₁ → S₂} {ws : List W} {z : Z}
    (hReset : ResetsOn step₁ q₁ ws z)
    (hb : Bridge step₁ step₂ q₁ q₂ h)
    (hSurj : ∀ s₂, ∃ s₁, h s₁ = s₂) :
    Synced step₁ step₂ q₁ q₂ ws := by
  intro s₁ s₂
  obtain ⟨u₁, hu⟩ := hSurj s₂
  have h1 : q₁ (ws.foldl step₁ s₁) = z := hReset s₁
  have h2 : q₂ (ws.foldl step₂ s₂) = z := by
    have hs₂ : ws.foldl step₂ s₂ = h (ws.foldl step₁ u₁) := by
      exact (congrArg (fun init => ws.foldl step₂ init) hu.symm).trans (bridgeFoldl hb ws u₁).symm
    exact (congrArg q₂ hs₂).trans ((hb.1 (ws.foldl step₁ u₁)).trans (hReset u₁))
  exact h1.trans h2.symm

/-- Every word built from surjective single-token steps remains globally surjective. -/
theorem surjStepFoldlSurj {S : Type u} {W : Type v}
    (step : S → W → S) (hSurj : ∀ w t, ∃ s, step s w = t) :
    ∀ ws : List W, ∀ t : S, ∃ s, ws.foldl step s = t
  | [], t => ⟨t, rfl⟩
  | w :: ws, t => by
    obtain ⟨u, hu⟩ := surjStepFoldlSurj step hSurj ws t
    obtain ⟨s, hs⟩ := hSurj w u
    refine ⟨s, ?_⟩
    show ws.foldl step (step s w) = t
    exact (congrArg (fun init => ws.foldl step init) hs).trans hu

/-- A surjective operator stream cannot reset any non-constant readout. -/
theorem surjectiveStreamNeverResets {S : Type u} {W : Type v} {Z : Type w}
    (step : S → W → S) (q : S → Z)
    (hSurj : ∀ w t, ∃ s, step s w = t)
    (hSep : ∃ a b, q a ≠ q b) :
    ∀ ws z, ¬ ResetsOn step q ws z := by
  rintro ws z hReset
  obtain ⟨a, b, hab⟩ := hSep
  obtain ⟨sa, hsa⟩ := surjStepFoldlSurj step hSurj ws a
  obtain ⟨sb, hsb⟩ := surjStepFoldlSurj step hSurj ws b
  have ha : q a = z := (congrArg q hsa.symm).trans (hReset sa)
  have hb : q b = z := (congrArg q hsb.symm).trans (hReset sb)
  exact hab (ha.trans hb.symm)

/-- When side 1 evolves by surjective steps with non-constant readout and side 2 is inhabited,
no finite word can ever achieve joint synchronization. -/
theorem surjectiveStreamNeverSyncs {S₁ : Type u} {S₂ : Type v} {W : Type w} {Z : Type z}
    (s₁₀ : S₁) (s₂₀ : S₂)
    (step₁ : S₁ → W → S₁) (step₂ : S₂ → W → S₂)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z)
    (hSurj : ∀ w t, ∃ s, step₁ s w = t)
    (hSep : ∃ a b, q₁ a ≠ q₁ b) :
    ∀ ws, ¬ Synced step₁ step₂ q₁ q₂ ws := by
  intro ws hSync
  obtain ⟨z, hReset, _⟩ := (syncedIffJointReset s₁₀ s₂₀ step₁ step₂ q₁ q₂ ws).mp hSync
  exact surjectiveStreamNeverResets step₁ q₁ hSurj hSep ws z hReset

/-- Concrete witness: a bijective/involution toggle operator never synchronizes two agents. -/
def toggleStep (s : Bool) (_ : Unit) : Bool := !s

theorem involutionNeverSyncs :
    ∀ ws : List Unit, ¬ Synced toggleStep toggleStep id id ws :=
  surjectiveStreamNeverSyncs false false toggleStep toggleStep id id
    (fun _ t => ⟨!t, Bool.casesOn t rfl rfl⟩)
    ⟨false, true, fun h => Bool.noConfusion h⟩

end ContractiveSync

section FalseConsensusAndCuts

/-- Slogan operator resets the public coordinate `Prod.fst` while leaving latent `Prod.snd` intact. -/
def sloganStep (s : Bool × Bool) (_ : Unit) : Bool × Bool := (true, s.2)

theorem sloganSyncsSurface : Synced sloganStep sloganStep Prod.fst Prod.fst [()] :=
  fun _ _ => rfl

/-- Even on the post-slogan synchronized fiber `s.1 = true`, surface-only rules hit `Response.conflict`. -/
theorem surfaceSyncAllowsDecisionConflict :
    ¬ Response.Shared (fun s : Bool × Bool => s.1 = true) Prod.fst (fun s a => a = s.2) :=
  Response.conflict (s := (true, false)) (t := (true, true))
    rfl rfl rfl (fun _ h1 h2 => Bool.noConfusion (h1.symm.trans h2))

/-- An orthogonal pre-cut probe exposing `s.2` restores `Response.Shared`. -/
theorem preCutProbeRestoresShared :
    Response.Shared (fun s : Bool × Bool => s.1 = true) (fun s : Bool × Bool => (s.1, s.2))
      (fun s a => a = s.2) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

/-- Any state reached from an absorbing state remains equal to that absorbing state. -/
theorem traceFromAbsorbing {S : Type u} {A : Type v} {P : Process S A} {dead : S}
    (hAbs : ∀ a t, P.step dead a t → t = dead) {as : List A} {x : S}
    (tr : Trace P dead as x) : x = dead := by
  have inv : Invariant P (fun s => s = dead) := by
    intro s a t hs hEq
    subst s
    exact hAbs a t hs
  exact inv.trace tr rfl

/-- Once an irreversible cut lands in an absorbing state distinct from `alive`, no admissible
path can return to `alive`. -/
theorem absorbingCutBlocksReturn {S : Type u} {A : Type v} {P : Process S A}
    {dead alive : S} (hAbs : ∀ a t, P.step dead a t → t = dead) (hDiff : dead ≠ alive) :
    ¬ Reach P dead alive := by
  rintro ⟨as, tr⟩
  exact hDiff (traceFromAbsorbing hAbs tr).symm

end FalseConsensusAndCuts

section CrossingVsStack

/-- An interval span `[lo, hi]` along a 1D serial stream. -/
structure Span where
  lo : Nat
  hi : Nat

/-- Standard tree / LIFO nesting: spans are either disjoint or one encloses the other. -/
def ProperlyNested (a b : Span) : Prop :=
  a.hi ≤ b.lo ∨ b.hi ≤ a.lo ∨ (a.lo ≤ b.lo ∧ b.hi ≤ a.hi) ∨ (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

def spanA : Span := ⟨0, 2⟩
def spanB : Span := ⟨1, 3⟩

/-- Crossing spans `(0, 2)` and `(1, 3)` (abstracting 互文 / interleaved binding) defeat LIFO nesting. -/
theorem crossingSpansNotProperlyNested : ¬ ProperlyNested spanA spanB := by
  intro h
  rcases h with h | h | ⟨_, h⟩ | ⟨h, _⟩
  · exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)
  · exact Nat.not_succ_le_zero 2 h
  · exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))
  · exact Nat.not_succ_le_zero 0 h

/-- Flattening the 4 crossing positions into a single uniform scope induces `FiberSplit`. -/
theorem flatteningCrossingCreatesFiberSplit :
    FiberSplit (fun (_ : Nat) => ()) (fun i : Nat => i = 0 ∨ i = 2) := by
  refine ⟨0, 1, rfl, .inl rfl, ?_⟩
  intro h
  rcases h with h | h
  · exact Nat.noConfusion (show (1 : Nat) = 0 from h)
  · exact @Nat.noConfusion.{0} False 1 2 h (fun e => Nat.noConfusion e)

end CrossingVsStack

section ScopedCharts

universe r

/-- State of an explicit LIFO scoped chart: current inner state `cur` and saved outer frames `stack`. -/
structure ScopedState (S : Type u) (F : Type v) where
  cur : S
  stack : List F

/-- Small-step scoped chart operations: inner step, push new scope frame, or pop with boundary seal. -/
inductive ChartOp (W : Type w) (F : Type v) (S : Type u) where
  | inner (w : W)
  | push (mkFrame : S → F) (enter : S → S)
  | pop (sealFn : F → S → S)

/-- Evaluate a single scoped chart operation on `ScopedState S F`. -/
def evalChartOp {S : Type u} {F : Type v} {W : Type w}
    (step : S → W → S) (st : ScopedState S F) : ChartOp W F S → ScopedState S F
  | .inner w => ⟨step st.cur w, st.stack⟩
  | .push mkFrame enter => ⟨enter st.cur, mkFrame st.cur :: st.stack⟩
  | .pop sealFn =>
    match st.stack with
    | [] => st
    | f :: fs => ⟨sealFn f st.cur, fs⟩

/-- Execute a finite list of inner steps `ws : List W` without pushing or popping outer frames. -/
def runInner {S : Type u} {F : Type v} {W : Type w}
    (step : S → W → S) (st : ScopedState S F) (ws : List W) : ScopedState S F :=
  ws.foldl (fun acc w => evalChartOp step acc (.inner w)) st

/-- Exact epistemic rollback seal (`fun saved _ => saved`): restores the saved parent state. -/
def rollbackSeal {S : Type u} : S → S → S :=
  fun saved _ => saved

/-- Lossy boundary seal: projects the inner outcome through `face : S → Q` and embeds back into `S`. -/
def lossyFaceSeal {F : Type v} {S : Type u} {Q : Type w}
    (face : S → Q) (embed : Q → S) : F → S → S :=
  fun _ inner => embed (face inner)

/-- Two-layer modal chart step: applies `ChartOp` to the epistemic `ScopedState` while leaving `World` untouched. -/
def modalChartStep {World : Type u} {Epi : Type v} {F : Type w} {W : Type z}
    (stepEpi : Epi → W → Epi) (op : ChartOp W F Epi)
    (st : World × ScopedState Epi F) : World × ScopedState Epi F :=
  (st.1, evalChartOp stepEpi st.2 op)

private theorem popConsEq {S : Type u} {F : Type v} {W : Type w}
    (step : S → W → S) (sealFn : F → S → S) (c : S) (stk : List F) (f : F) (fs : List F)
    (h : stk = f :: fs) :
    evalChartOp step ⟨c, stk⟩ (.pop sealFn) = ⟨sealFn f c, fs⟩ :=
  Eq.subst
    (motive := fun l =>
      (match l with | [] => (⟨c, l⟩ : ScopedState S F) | g :: gs => ⟨sealFn g c, gs⟩) =
        ⟨sealFn f c, fs⟩)
    h.symm rfl

/-- Running any finite list of inner steps `List W` leaves `stack` completely unchanged. -/
theorem outerFramesPreserved {S : Type u} {F : Type v} {W : Type w}
    (step : S → W → S) (st : ScopedState S F) (ws : List W) :
    (runInner step st ws).stack = st.stack := by
  induction ws generalizing st with
  | nil => rfl
  | cons w ws ih => exact ih ⟨step st.cur w, st.stack⟩

/-- Generalized exact push-run-pop restoration for any `(mkFrame, restore)` section pair. -/
theorem pushPopRestoreExact {S : Type u} {F : Type v} {W : Type w}
    (step : S → W → S) (mkFrame : S → F) (restore : F → S)
    (hRestore : ∀ s, restore (mkFrame s) = s)
    (enter : S → S) (st : ScopedState S F) (ws : List W) :
    evalChartOp step (runInner step (evalChartOp step st (.push mkFrame enter)) ws)
      (.pop (fun f _ => restore f)) = st :=
  have hStk : (runInner step (evalChartOp step st (.push mkFrame enter)) ws).stack =
      mkFrame st.cur :: st.stack :=
    outerFramesPreserved step (evalChartOp step st (.push mkFrame enter)) ws
  have hPop : evalChartOp step (runInner step (evalChartOp step st (.push mkFrame enter)) ws)
      (.pop (fun f _ => restore f)) = ⟨restore (mkFrame st.cur), st.stack⟩ :=
    popConsEq step (fun f _ => restore f) _ _ (mkFrame st.cur) st.stack hStk
  hPop.trans (congrArg (fun x => (⟨x, st.stack⟩ : ScopedState S F)) (hRestore st.cur))

/-- Pushing a frame saving `st.cur`, running any finite list of inner steps `ws : List W`, and
popping with rollback (`fun saved _ => saved`) restores the exact prior `ScopedState`. -/
theorem pushPopRollbackExact {S : Type u} {W : Type w}
    (step : S → W → S) (enter : S → S) (st : ScopedState S S) (ws : List W) :
    evalChartOp step (runInner step (evalChartOp step st (.push id enter)) ws)
      (.pop (fun saved _ => saved)) = st :=
  pushPopRestoreExact step id id (fun _ => rfl) enter st ws

/-- If a boundary summary `face : S → Q` conflates two inner outcomes `s₁, s₂` differing on `P`,
then `FiberSplit face P` holds and `P` is not `Closed` under `face`-indistinguishability. -/
theorem lossySealCreatesFiberSplit {S : Type u} {Q : Type v}
    (face : S → Q) (P : S → Prop) {s₁ s₂ : S}
    (hFace : face s₁ = face s₂) (hP₁ : P s₁) (hP₂ : ¬ P s₂) :
    FiberSplit face P ∧ ¬ Closed (fun x y => face x = face y) P :=
  have hSplit : FiberSplit face P := ⟨s₁, s₂, hFace, hP₁, hP₂⟩
  ⟨hSplit, notClosedOfFiberSplit hSplit⟩

/-- Concrete `Bool × Bool` witness where sealing to `Prod.fst` collapses distinct inner outcomes
`(true, true)` and `(true, false)`, hiding a conflict on `Prod.snd`. -/
theorem lossySealWitness :
    let step : Bool × Bool → Bool → Bool × Bool := fun s b => (s.1, b)
    let sealFn : Bool → Bool × Bool → Bool × Bool := lossyFaceSeal Prod.fst (fun b => (b, false))
    let entered := evalChartOp step (⟨(false, false), []⟩ : ScopedState (Bool × Bool) Bool)
      (.push Prod.fst (fun _ => (true, false)))
    let out₁ := runInner step entered [true]
    let out₂ := runInner step entered [false]
    (evalChartOp step out₁ (.pop sealFn)).cur = (evalChartOp step out₂ (.pop sealFn)).cur ∧
      FiberSplit Prod.fst (fun s : Bool × Bool => s.2 = true) ∧
      ¬ Closed (fun x y : Bool × Bool => Prod.fst x = Prod.fst y) (fun s : Bool × Bool => s.2 = true) :=
  let step : Bool × Bool → Bool → Bool × Bool := fun s b => (s.1, b)
  let entered := evalChartOp step (⟨(false, false), []⟩ : ScopedState (Bool × Bool) Bool)
    (.push Prod.fst (fun _ => (true, false)))
  let out₁ := runInner step entered [true]
  let out₂ := runInner step entered [false]
  ⟨rfl, lossySealCreatesFiberSplit Prod.fst (fun s : Bool × Bool => s.2 = true)
    (s₁ := out₁.cur) (s₂ := out₂.cur) rfl rfl (fun h => Bool.noConfusion h)⟩

/-- For decidable `P`, closure under `face`-equality holds iff `face` has no `FiberSplit` on `P`. -/
theorem exactSealIffNoFiberSplit {S : Type u} {Q : Type v}
    (face : S → Q) (P : S → Prop) [∀ s, Decidable (P s)] :
    Closed (fun x y => face x = face y) P ↔ ¬ FiberSplit face P :=
  closedIffNotFiberSplit face P

/-- On a 2-layer modal state `World × ScopedState Epi F` where `World` evolves via an absorbing
process `P : Process World A`, once a world cut enters `dead ≠ alive`, executing an epistemic
rollback `pop` restores the epistemic `ScopedState` while `¬ Reach P dead alive` holds. -/
theorem irrevCutEscapesRollback {World : Type u} {A : Type v} {Epi : Type w} {F : Type z}
    {P : Process World A} {dead alive : World}
    (hAbs : ∀ a t, P.step dead a t → t = dead) (hDiff : dead ≠ alive)
    {W : Type r} (stepEpi : Epi → W → Epi)
    (mkFrame : Epi → F) (restore : F → Epi) (hRestore : ∀ e, restore (mkFrame e) = e)
    (enter : Epi → Epi) (epi₀ : ScopedState Epi F) (ws : List W) :
    let inner := runInner stepEpi (evalChartOp stepEpi epi₀ (.push mkFrame enter)) ws
    let afterRollback : World × ScopedState Epi F :=
      modalChartStep stepEpi (.pop (fun f _ => restore f)) (dead, inner)
    afterRollback.2 = epi₀ ∧ afterRollback.1 = dead ∧ ¬ Reach P dead alive :=
  ⟨pushPopRestoreExact stepEpi mkFrame restore hRestore enter epi₀ ws,
   rfl,
   absorbingCutBlocksReturn hAbs hDiff⟩

end ScopedCharts

section CrossModelCorrespondence

open  Dao.Core.Kernel.Guarantee

/-- Domain invariant on `P`: every admissible step preserves `D`. -/
def DomainInvariant {S : Type u} {A : Type v} (P : Process S A) (D : S → Prop) : Prop :=
  Invariant P D

/-- Non-alternating backward step cover from `W` (restricted to `D`) back to `M`. -/
def BackwardStepCover {S_W : Type u} {A_W : Type v} {S_M : Type w} {A_M : Type z}
    (W : Process S_W A_W) (M : Process S_M A_M)
    (D : S_W → Prop) (R : S_M → S_W → Prop) : Prop :=
  ∀ x a x', D x → W.step x a x' → ∀ s, R s x → ∃ b s', M.step s b s' ∧ R s' x'

private theorem backwardCoverLiftTrace {S_W : Type u} {A_W : Type v} {S_M : Type w} {A_M : Type z}
    {W : Process S_W A_W} {M : Process S_M A_M} {D : S_W → Prop} {R : S_M → S_W → Prop}
    (hInv : DomainInvariant W D) (hBack : BackwardStepCover W M D R)
    {x₀ x : S_W} {as : List A_W} (tr : Trace W x₀ as x) :
    ∀ {s₀ : S_M}, D x₀ → R s₀ x₀ → ∃ s, Reach M s₀ s ∧ R s x ∧ D x := by
  induction tr with
  | nil =>
    intro s₀ hD hR
    exact ⟨s₀, Reach.refl M s₀, hR, hD⟩
  | @cons _ mid _ a _ hStep _ ih =>
    intro s₀ hD hR
    have hDmid : D mid := hInv _ _ _ hStep hD
    obtain ⟨b, s₁, hStepM, hR₁⟩ := hBack _ a mid hD hStep s₀ hR
    obtain ⟨s, hReachM, hRs, hDx⟩ := ih hDmid hR₁
    exact ⟨s, Reach.trans (Reach.ofStep hStepM) hReachM, hRs, hDx⟩

/-- **Class 1 (`□ Safe`) transfer:** non-alternating backward step cover plus domain invariance
and safety pullback transfers `ViabilityKernel` from model `M` to world `W`. -/
theorem classOneBackwardCoverTransfersBoxSafe
    {S_W : Type u} {A_W : Type v} {S_M : Type w} {A_M : Type z}
    {W : Process S_W A_W} {M : Process S_M A_M}
    {D : S_W → Prop} {R : S_M → S_W → Prop}
    {Safe_M : S_M → Prop} {Safe_W : S_W → Prop}
    (hInv : DomainInvariant W D)
    (hBack : BackwardStepCover W M D R)
    (hSafe : ∀ s x, R s x → Safe_M s → Safe_W x)
    {s₀ : S_M} {x₀ : S_W} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hViabM : ViabilityKernel M Safe_M s₀) :
    ViabilityKernel W Safe_W x₀ := by
  rintro x ⟨as, tr⟩
  obtain ⟨s, hReachM, hRsx, _⟩ := backwardCoverLiftTrace hInv hBack tr hDx₀ hRel₀
  exact hSafe s x hRsx (hViabM s hReachM)

/-- **Class 1 separation witness:** `Guarantee.Simulation M W K` (alternating simulation)
plus safety pullback and `ViabilityKernel` on `M` does NOT suffice for `ViabilityKernel` on `W`
when `W` has an unchosen risky action (`false`). -/
theorem classOneAlternatingSimulationNotSufficientWitness :
    let M : System Unit Unit Unit Unit :=
      ⟨fun _ => ⟨fun _ _ _ => True⟩, fun _ _ => True⟩
    let W : System Bool Bool Unit Unit :=
      ⟨fun _ => ⟨fun x b y =>
        if x then y = b else y = false⟩,
       fun _ x => x = true⟩
    let K : Unit → Bool → Prop := fun _ x => x = true
    let Safe_M : Unit → Prop := fun _ => True
    let Safe_W : Bool → Prop := fun x => x = true
    Simulation M W K ∧
      K () true ∧
      (∀ s x, K s x → Safe_M s → Safe_W x) ∧
      ViabilityKernel (M.move ()) Safe_M () ∧
      ¬ ViabilityKernel (W.move ()) Safe_W true := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · rintro _ x hx
    subst hx
    refine ⟨fun _ _ => rfl, ?_⟩
    intro _ _ _
    refine ⟨true, ⟨true, rfl⟩, ?_⟩
    intro y hy
    exact ⟨(), trivial, hy⟩
  · intro _ x hx _
    exact hx
  · intro _ _
    trivial
  · intro hViab
    have hReach : Reach
        (⟨fun x b y => if x then y = b else y = false⟩ : Process Bool Bool) true false :=
      Reach.ofStep (a := false) rfl
    exact Bool.noConfusion (hViab false hReach)

/-- Forward step witness from model `M` to world `W`: every step of `M` is witnessed by some
step of `W` preserving `R`. -/
def ForwardStepWitness {S_W : Type u} {A_W : Type v} {S_M : Type w} {A_M : Type z}
    (W : Process S_W A_W) (M : Process S_M A_M) (R : S_M → S_W → Prop) : Prop :=
  ∀ s x, R s x → ∀ a s', M.step s a s' → ∃ b x', W.step x b x' ∧ R s' x'

private theorem forwardWitnessLiftTrace {S_W : Type u} {A_W : Type v} {S_M : Type w} {A_M : Type z}
    {W : Process S_W A_W} {M : Process S_M A_M} {R : S_M → S_W → Prop}
    (hFwd : ForwardStepWitness W M R)
    {s u : S_M} {as : List A_M} (tr : Trace M s as u) :
    ∀ {x : S_W}, R s x → ∃ y, Reach W x y ∧ R u y := by
  induction tr with
  | nil =>
    intro x hR
    exact ⟨x, Reach.refl W x, hR⟩
  | @cons _ mid _ a _ hStep _ ih =>
    intro x hR
    obtain ⟨b, x₁, hStepW, hR₁⟩ := hFwd _ x hR a mid hStep
    obtain ⟨y, hReachW, hRy⟩ := ih hR₁
    exact ⟨y, Reach.trans (Reach.ofStep hStepW) hReachW, hRy⟩

/-- **Class 2a (`Reach`) transfer:** forward step witness and recovery pullback transfer
reachability of a recovery target from `M` to `W`. -/
theorem classTwoAForwardWitnessTransfersReach
    {S_W : Type u} {A_W : Type v} {S_M : Type w} {A_M : Type z}
    {W : Process S_W A_W} {M : Process S_M A_M} {R : S_M → S_W → Prop}
    {Recover_M : S_M → Prop} {Recover_W : S_W → Prop}
    (hFwd : ForwardStepWitness W M R)
    (hRec : ∀ s x, R s x → Recover_M s → Recover_W x)
    {s u : S_M} {x : S_W} (hRel : R s x)
    (hReach : Reach M s u) (hu : Recover_M u) :
    ∃ y, Reach W x y ∧ Recover_W y := by
  obtain ⟨as, tr⟩ := hReach
  obtain ⟨y, hReachW, hRuy⟩ := forwardWitnessLiftTrace hFwd tr hRel
  exact ⟨y, hReachW, hRec u y hRuy hu⟩

/-- **Class 2b (`OpenFuture`) transfer:** combining backward step cover (Class 1), forward step
witness (Class 2a), domain invariance, and both safety and recovery pullbacks transfers
`OpenFuture` (`AG EF`) from `M` to `W`. -/
theorem classTwoBCombinedTransfersOpenFuture
    {S_W : Type u} {A_W : Type v} {S_M : Type w} {A_M : Type z}
    {W : Process S_W A_W} {M : Process S_M A_M}
    {D : S_W → Prop} {R : S_M → S_W → Prop}
    {Safe_M Recover_M : S_M → Prop} {Safe_W Recover_W : S_W → Prop}
    (hInv : DomainInvariant W D)
    (hBack : BackwardStepCover W M D R)
    (hFwd : ForwardStepWitness W M R)
    (hSafe : ∀ s x, R s x → Safe_M s → Safe_W x)
    (hRec : ∀ s x, R s x → Recover_M s → Recover_W x)
    {s₀ : S_M} {x₀ : S_W} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hOpenM : OpenFuture M Safe_M Recover_M s₀) :
    OpenFuture W Safe_W Recover_W x₀ := by
  rintro x ⟨as, tr⟩
  obtain ⟨s, hReachMs, hRsx, _⟩ := backwardCoverLiftTrace hInv hBack tr hDx₀ hRel₀
  obtain ⟨hSafeM, u, hReachMu, hRecM⟩ := hOpenM s hReachMs
  exact ⟨hSafe s x hRsx hSafeM,
    classTwoAForwardWitnessTransfersReach hFwd hRec hRsx hReachMu hRecM⟩

/-- **Class 2b separation witness:** a forward-only step witness preserves `Reach` (Class 2a)
while failing `OpenFuture` on `W` when an unmodeled step drops into an unsafe absorbing trap. -/
theorem classTwoBForwardOnlyRefutesOpenFutureWitness :
    let M : Process Unit Unit := ⟨fun _ _ _ => True⟩
    let W : Process Bool Bool := ⟨fun x b y => if x then y = b else y = false⟩
    let R : Unit → Bool → Prop := fun _ x => x = true
    let Safe_M : Unit → Prop := fun _ => True
    let Recover_M : Unit → Prop := fun _ => True
    let Safe_W : Bool → Prop := fun x => x = true
    let Recover_W : Bool → Prop := fun x => x = true
    ForwardStepWitness W M R ∧
      (∀ s x, R s x → Safe_M s → Safe_W x) ∧
      (∀ s x, R s x → Recover_M s → Recover_W x) ∧
      OpenFuture M Safe_M Recover_M () ∧
      (∀ u, Reach M () u → Recover_M u → ∃ y, Reach W true y ∧ Recover_W y) ∧
      ¬ OpenFuture W Safe_W Recover_W true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ x hx _ _ _
    subst hx
    exact ⟨true, true, rfl, rfl⟩
  · intro _ x hx _; exact hx
  · intro _ x hx _; exact hx
  · intro t _
    exact ⟨trivial, t, Reach.refl _ t, trivial⟩
  · intro u hReach hu
    exact classTwoAForwardWitnessTransfersReach
      (W := ⟨fun x b y => if x then y = b else y = false⟩)
      (M := ⟨fun _ _ _ => True⟩)
      (R := fun _ x => x = true)
      (Recover_M := fun _ => True)
      (Recover_W := fun x => x = true)
      (fun _ x hx _ _ _ => by subst hx; exact ⟨true, true, rfl, rfl⟩)
      (fun _ x hx _ => hx)
      rfl hReach hu
  · intro hOpen
    have hReach : Reach (⟨fun x b y => if x then y = b else y = false⟩ : Process Bool Bool) true false :=
      Reach.ofStep (a := false) rfl
    exact Bool.noConfusion (hOpen false hReach).1

end CrossModelCorrespondence

section LossyFaceSealSameTimed

open Dao.Core.Kernel.Guarantee

/-- Bidirectional positive-test equivalence (`Transfers` in both directions) on `sys`. -/
def SameTimed {S A D C : Type u} (sys : System S A D C) (x y : S) : Prop :=
  Transfers sys sys x y ∧ Transfers sys sys y x

private theorem transfersSimulation {S A D C : Type u} (sys : System S A D C) :
    Simulation sys sys (Transfers sys sys) := by
  intro s t ⟨K, sim, hK⟩
  refine ⟨(sim s t hK).1, ?_⟩
  intro d a onA
  obtain ⟨b, onB, cover⟩ := (sim s t hK).2 d a onA
  refine ⟨b, onB, ?_⟩
  intro y hy
  obtain ⟨x, hx, hKxy⟩ := cover y hy
  exact ⟨x, hx, ⟨K, sim, hKxy⟩⟩

/-- **Rule 2 (positive test equivalence):** if `sealFn f s_in` and `idealUnseal f s_in` are
`SameTimed` in `sys_out`, then they agree on every `Guarantee.holds` test whose recursive
reference predicate `P` respects `Transfers sys_out sys_out`. (An unrestricted `P` on `.ref v`
can distinguish bisimilar states by state identity; see `lossyFaceSealRule2PreservesClosedTests`
and `lossyFaceSealRule2PreservesGfpLfp` for unrestricted closed and fixed-point tests.) -/
theorem lossyFaceSealRule2PreservesTests
    {S_in : Type u} {S_out A_out D C F V : Type u}
    (sys_out : System S_out A_out D C)
    (sealFn idealUnseal : F → S_in → S_out)
    (f : F) (s_in : S_in)
    (hSame : SameTimed sys_out (sealFn f s_in) (idealUnseal f s_in))
    (t : Test D C V) (P : V × S_out → Prop)
    (hResp : ∀ v a b, Transfers sys_out sys_out a b → P (v, a) → P (v, b)) :
    holds sys_out P t (sealFn f s_in) ↔ holds sys_out P t (idealUnseal f s_in) :=
  ⟨fun h => holdsTransfer sys_out sys_out (transfersSimulation sys_out) hResp t
      (sealFn f s_in) (idealUnseal f s_in) hSame.1 h,
   fun h => holdsTransfer sys_out sys_out (transfersSimulation sys_out) hResp t
      (idealUnseal f s_in) (sealFn f s_in) hSame.2 h⟩

/-- **Rule 2 (closed-test specialization):** for variable-free tests (`V := PEmpty`),
`SameTimed` preserves `Guarantee.holds` with no extra hypothesis on `P`. -/
theorem lossyFaceSealRule2PreservesClosedTests
    {S_in : Type u} {S_out A_out D C F : Type u}
    (sys_out : System S_out A_out D C)
    (sealFn idealUnseal : F → S_in → S_out)
    (f : F) (s_in : S_in)
    (hSame : SameTimed sys_out (sealFn f s_in) (idealUnseal f s_in))
    (t : Test D C PEmpty) (P : PEmpty × S_out → Prop) :
    holds sys_out P t (sealFn f s_in) ↔ holds sys_out P t (idealUnseal f s_in) :=
  lossyFaceSealRule2PreservesTests sys_out sealFn idealUnseal f s_in hSame t P
    (fun v => PEmpty.elim v)

/-- **Rule 2 (greatest and least fixed-point tests):** `SameTimed` preserves both `Gfp` and
`Lfp` solutions of every recursive test system `e : V → Test D C V`. -/
theorem lossyFaceSealRule2PreservesGfpLfp
    {S_in : Type u} {S_out A_out D C F V : Type u}
    (sys_out : System S_out A_out D C)
    (sealFn idealUnseal : F → S_in → S_out)
    (f : F) (s_in : S_in)
    (hSame : SameTimed sys_out (sealFn f s_in) (idealUnseal f s_in))
    (e : V → Test D C V) (v : V) :
    (Gfp (unfoldTest sys_out e) (v, sealFn f s_in) ↔
      Gfp (unfoldTest sys_out e) (v, idealUnseal f s_in)) ∧
    (Lfp (unfoldTest sys_out e) (v, sealFn f s_in) ↔
      Lfp (unfoldTest sys_out e) (v, idealUnseal f s_in)) :=
  ⟨⟨greatestTransfer sys_out sys_out hSame.1 e v,
    greatestTransfer sys_out sys_out hSame.2 e v⟩,
   ⟨leastTransfer sys_out sys_out hSame.1 e v,
    leastTransfer sys_out sys_out hSame.2 e v⟩⟩

/-- **Rule 3 (cross-space boundary seal):** when `sealFn : F → S_in → S_out` maps every
reachable inner state into a simulation relation `K` between `sys_in` and `sys_out`, every
reachable inner state transfers its positive guarantees to its sealed outer image. -/
theorem lossyFaceSealRule3CrossSpaceTransfers
    {S_in A_in S_out A_out D C F : Type u}
    (sys_in : System S_in A_in D C) (sys_out : System S_out A_out D C)
    (sealFn : F → S_in → S_out) (K : S_in → S_out → Prop)
    (Reach_in : S_in → Prop) (f : F)
    (hSim : Simulation sys_in sys_out K)
    (hSeal : ∀ s, Reach_in s → K s (sealFn f s)) :
    ∀ s, Reach_in s → Transfers sys_in sys_out s (sealFn f s) :=
  fun s hs => ⟨K, hSim, hSeal s hs⟩

/-- **Rule 1 vs Rule 2 counterexample:** a section pair `face (embed z) = z` (Rule 1) can drop
the outer deadline component `d` of `(clock, deadline, payload)`, failing `SameTimed` against
`idealUnseal` and showing Rule 2 is strictly required. -/
theorem lossyFaceSealSwapCounterexample :
    let face : Nat × Nat × Bool → Nat × Bool := fun s => (s.1, s.2.2)
    let embed : Nat × Bool → Nat × Nat × Bool := fun z => (z.1, 0, z.2)
    let sealFn : Unit → Nat × Nat × Bool → Nat × Nat × Bool := lossyFaceSeal face embed
    let idealUnseal : Unit → Nat × Nat × Bool → Nat × Nat × Bool := fun _ s => s
    let sys_out : System (Nat × Nat × Bool) Unit Unit Unit :=
      ⟨fun _ => ⟨fun s _ t => t = s⟩, fun _ s => s.1 ≤ s.2.1⟩
    let s_in : Nat × Nat × Bool := (1, 5, true)
    (∀ z, face (embed z) = z) ∧
      ¬ SameTimed sys_out (sealFn () s_in) (idealUnseal () s_in) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨_, ⟨K, hSim, hK⟩⟩
  have hAsk : (1 : Nat) ≤ 5 → (1 : Nat) ≤ 0 := (hSim (1, 5, true) (1, 0, true) hK).1 ()
  exact Nat.not_succ_le_zero 0 (hAsk (by decide))

end LossyFaceSealSameTimed

section ReflexiveEvolutionMigrate



/-- Dimension-expanding stage migration from Stage `k` (`S₁, P₁, obs₁, discharged₁`) to
Stage `k+1` (`S₂, P₂, obs₂, discharged₂`) with projection `π : S₂ → S₁`.
Requires `DomainInvariant P₂ D₂`, backward step cover along `π` (every `P₂`-step from `D₂`
projects to a valid `P₁`-step), and no silent `false → true` obligation discharge. -/
structure StageMigration
    {S₁ : Type u} {A₁ : Type v} {O₁ : Type w}
    {S₂ : Type u} {A₂ : Type v} {O₂ : Type w}
    {Obl : Type z}
    (P₁ : Process S₁ A₁) (obs₁ : S₁ → O₁) (discharged₁ : Obl → S₁ → Bool)
    (P₂ : Process S₂ A₂) (obs₂ : S₂ → O₂) (discharged₂ : Obl → S₂ → Bool)
    (π : S₂ → S₁) (D₂ : S₂ → Prop) : Prop where
  domainInv : DomainInvariant P₂ D₂
  stepCover : ∀ x a y, D₂ x → P₂.step x a y → ∃ b, P₁.step (π x) b (π y)
  noSilentDischarge : ∀ o x, D₂ x → discharged₁ o (π x) = false → discharged₂ o x = false

/-- **Stage 2 migration conservativity:** `StageMigration` preserves `ViabilityKernel` back
along `π` and preserves undischarged obligations both at the migrated state and across all
`P₂`-reachable states. -/
theorem migratePreservesSafetyAndNoSilentDischarge
    {S₁ : Type u} {A₁ : Type v} {O₁ : Type w}
    {S₂ : Type u} {A₂ : Type v} {O₂ : Type w}
    {Obl : Type z}
    {P₁ : Process S₁ A₁} {obs₁ : S₁ → O₁} {discharged₁ : Obl → S₁ → Bool}
    {P₂ : Process S₂ A₂} {obs₂ : S₂ → O₂} {discharged₂ : Obl → S₂ → Bool}
    {π : S₂ → S₁} {D₂ : S₂ → Prop}
    (mig : StageMigration P₁ obs₁ discharged₁ P₂ obs₂ discharged₂ π D₂)
    {x₀ : S₂} (hDx₀ : D₂ x₀) :
    (∀ Safe₁ : S₁ → Prop,
      ViabilityKernel P₁ Safe₁ (π x₀) → ViabilityKernel P₂ (fun y => Safe₁ (π y)) x₀) ∧
    (∀ o : Obl, discharged₁ o (π x₀) = false → discharged₂ o x₀ = false) ∧
    (∀ o : Obl,
      ViabilityKernel P₁ (fun s => discharged₁ o s = false) (π x₀) →
      ViabilityKernel P₂ (fun y => discharged₂ o y = false) x₀) := by
  have hBack : BackwardStepCover P₂ P₁ D₂ (fun s x => s = π x) := by
    intro x a y hD hStep s hs
    subst hs
    obtain ⟨b, hStep₁⟩ := mig.stepCover x a y hD hStep
    exact ⟨b, π y, hStep₁, rfl⟩
  refine ⟨?_, fun o h => mig.noSilentDischarge o x₀ hDx₀ h, ?_⟩
  · intro Safe₁ hViab₁
    exact classOneBackwardCoverTransfersBoxSafe mig.domainInv hBack
      (fun _ _ hs hSafe => hs ▸ hSafe) hDx₀ rfl hViab₁
  · intro o hViab₁ y hReach
    have hDy : D₂ y := mig.domainInv.reach hReach hDx₀
    have hProj : discharged₁ o (π y) = false :=
      classOneBackwardCoverTransfersBoxSafe mig.domainInv hBack
        (fun _ _ hs hSafe => hs ▸ hSafe) hDx₀ rfl hViab₁ y hReach
    exact mig.noSilentDischarge o y hDy hProj

/-- State of Stage `k+1` in the bay regeneration witness: Stage `k` bay state `(caughtOut, isOpenBay)`
extended with an explicit `regen` sensor/state coordinate tracking `isOpenBay`. -/
structure RegenBayState where
  bay : Bool × Bool
  regen : Bool
  regenMatch : regen = bay.2

/-- **Stage 2 resolution witness:** Stage `k` bay observation `obs₁ := Prod.fst` (seasonal
catch record only) suffers `FiberSplit obs₁ P` on regeneration viability `P := (·.2 = true)`.
Migrating to `RegenBayState` (opening the `regen` coordinate) conservatively preserves both
projection `ViabilityKernel` safety and undischarged obligations via `StageMigration`, while
making `Closed (fun x y => obs₂ x = obs₂ y) (P ∘ π)` hold. -/
theorem migrateResolvesOldFiberSplitWitness :
    let obs₁ : Bool × Bool → Bool := Prod.fst
    let P : Bool × Bool → Prop := fun s => s.2 = true
    let P₁ : Process (Bool × Bool) Unit :=
      ⟨fun s _ t => t.2 = s.2 ∧ t.1 = !s.2⟩
    let discharged₁ : Unit → Bool × Bool → Bool := fun _ s => s.2
    let π : RegenBayState → Bool × Bool := RegenBayState.bay
    let obs₂ : RegenBayState → Bool × Bool := fun x => (obs₁ x.bay, x.regen)
    let P₂ : Process RegenBayState Unit :=
      ⟨fun x _ y => P₁.step x.bay () y.bay⟩
    let discharged₂ : Unit → RegenBayState → Bool := fun _ x => x.regen
    let D₂ : RegenBayState → Prop := fun _ => True
    let closedBayInit : RegenBayState := ⟨(true, false), false, rfl⟩
    let openBayInit : RegenBayState := ⟨(true, true), true, rfl⟩
    FiberSplit obs₁ P ∧
      StageMigration P₁ obs₁ discharged₁ P₂ obs₂ discharged₂ π D₂ ∧
      Closed (fun x y => obs₂ x = obs₂ y) (fun x => P (π x)) ∧
      ViabilityKernel P₂ (fun y => P (π y)) openBayInit ∧
      discharged₂ () closedBayInit = false ∧
      ViabilityKernel P₂ (fun y => discharged₂ () y = false) closedBayInit := by
  let obs₁ : Bool × Bool → Bool := Prod.fst
  let P : Bool × Bool → Prop := fun s => s.2 = true
  let P₁ : Process (Bool × Bool) Unit := ⟨fun s _ t => t.2 = s.2 ∧ t.1 = !s.2⟩
  let discharged₁ : Unit → Bool × Bool → Bool := fun _ s => s.2
  let π : RegenBayState → Bool × Bool := RegenBayState.bay
  let obs₂ : RegenBayState → Bool × Bool := fun x => (obs₁ x.bay, x.regen)
  let P₂ : Process RegenBayState Unit := ⟨fun x _ y => P₁.step x.bay () y.bay⟩
  let discharged₂ : Unit → RegenBayState → Bool := fun _ x => x.regen
  let D₂ : RegenBayState → Prop := fun _ => True
  let closedBayInit : RegenBayState := ⟨(true, false), false, rfl⟩
  let openBayInit : RegenBayState := ⟨(true, true), true, rfl⟩
  have hSplit : FiberSplit obs₁ P :=
    ⟨(true, true), (true, false), rfl, rfl, fun h => Bool.noConfusion h⟩
  have hMig : StageMigration P₁ obs₁ discharged₁ P₂ obs₂ discharged₂ π D₂ :=
    { domainInv := fun _ _ _ _ _ => trivial
      stepCover := fun _ _ _ _ hStep => ⟨(), hStep⟩
      noSilentDischarge := fun _ x _ h => x.regenMatch.trans h }
  have hClosed : Closed (fun x y => obs₂ x = obs₂ y) (fun x => P (π x)) := by
    intro x hx y hObs
    have hReg : x.regen = y.regen := congrArg Prod.snd hObs
    exact y.regenMatch.symm.trans (hReg.symm.trans (x.regenMatch.trans hx))
  have hConsOpen := migratePreservesSafetyAndNoSilentDischarge hMig (x₀ := openBayInit) trivial
  have hConsClosed := migratePreservesSafetyAndNoSilentDischarge hMig (x₀ := closedBayInit) trivial
  have hInvOpen : Invariant P₁ P := fun s _ t hStep hs => hStep.1.trans hs
  have hViabOpen₁ : ViabilityKernel P₁ P (π openBayInit) :=
    fun t hReach => hInvOpen.reach hReach rfl
  have hInvClosed : Invariant P₁ (fun s => discharged₁ () s = false) :=
    fun s _ t hStep hs => hStep.1.trans hs
  have hViabClosed₁ : ViabilityKernel P₁ (fun s => discharged₁ () s = false) (π closedBayInit) :=
    fun t hReach => hInvClosed.reach hReach rfl
  exact ⟨hSplit, hMig, hClosed,
    hConsOpen.1 P hViabOpen₁,
    hConsClosed.2.1 () rfl,
    hConsClosed.2.2 () hViabClosed₁⟩

end ReflexiveEvolutionMigrate

end Dao.Core.Communication.SerialStream
