import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Expression
import Dao.Core.Structure.CausalCompression
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Communication.SharedSigns

set_option autoImplicit false
set_option genInjectivity false

/-!
# When Two Partitions Translate Into Each Other

**Main theorem.** `operationalEquivCoarsestAlignedCut`: any realization of operational equivalence is outcome-sound, factors uniquely through every section-backed outcome-sound partition, and yields a unique mutual bijection between any two section-backed realizations.

`Dao.Core.Communication.SharedSigns` assumes a pre-aligned shared meaning type `M` common to all
parties. This module assumes one shared world and one shared outcome function instead. The
translation result also assumes that both partitions realize the same `OpEquiv outcome`. The
setting: two tribes `A, B` inhabit a shared world `W` with
**independent local partitions** `qA : W → SigA`, `qB : W → SigB` (no shared dictionary, no
pre-aligned meaning type, no naming oracle) and interact solely through a joint operational outcome
function `outcome : W → ActA → ActB → Out`.

Main results:
1. `operationalEquivCoarsestAlignedCut`:
   Which partitions decode the outcome, and when two of them translate into each other:
   - `CanDecodeOutcome outcome q ↔ ∀ w₁ w₂, q w₁ = q w₂ → OpEquiv outcome w₁ w₂` (section-backed);
   - any realization `qMin : W → QMin` of `OpEquiv outcome` is outcome-sound and factors **uniquely**
     through every outcome-sound local partition `q : W → Sig` admitting a section;
   - if the local partitions of two tribes each already realize `OpEquiv outcome` and have sections,
     there is exactly one mutual translation `CarrierBijection SigA SigB` between them. How a tribe
     comes to such a partition is not modelled.
2. `automorphismRelabelingWall` (sharp obstruction):
   For any operational automorphism `σ : CarrierBijection W W` preserving `outcome` everywhere while
   moving a private predicate `Priv`, every adaptive two-tribe interaction protocol produces
   identical observations at `w` and `σ.toFun w` at every step `t : Nat` (finite or infinite
   horizon). Hence `Observation.FiberSplit` holds on operational history, no history-closed
   certificate is both sound and complete for `Priv` (`Observation.agreeRefutesClosedCert`), and
   interaction cannot tell a world from its image under such a `σ`.
3. `separatingPairRefutesGivenFeature`:
   If an accidental feature `acc` agrees with causal feature `caus` across Tribe A's isolated niche
   `WA`, then `acc` is niche-exact on `WA`. Here `caus` is given and assumed exact on `WA ∪ WB`,
   and the separating pair is given too. Contact with Tribe B's niche `WB` supplying a witness
   pair where `acc` merges two states separated by `outcome` yields an explicit
   `Observation.FiberSplit` on `WA ∪ WB`, so `acc` is not exact there. Only this one `acc` is
   refuted, and nothing singles out `caus` among the cuts that stay exact.
4. `writeIsolatedInterventionsFactorCuts`:
   On a product world `X × Y` equipped with a `ModularWriteIsolated` two-channel `ModularSystem`,
   commuting surgical updates `do₁, do₂` enable L-shaped anchor probing
   `{(x, y₀) | x ∈ xs} ∪ {(x₀, y) | y ∈ ys, y ≠ y₀}` of exact size `|xs| + |ys| - 1`
   (strictly below `|xs| * |ys|` for `2 ≤ |xs|, 2 ≤ |ys|`), which uniquely determines every
   additive factored outcome table and shows whether two values of a factor
   give the same outcome, whatever the value of the other factor. The two coordinates and the
   additive form of the outcome are given.
5. `adversarialStakesAndScrambledWorldWalls` (two sharp negative theorems):
   - `zeroSumStakesBlockCutAlignment`: in a parameterized zero-sum 2-state/2-signal signaling game
     (`uA s a + uB s a = K`, `K > 0`), every separating (truthful) signaling rule yields sender
     payoff `0` against a best-responding opponent and is strictly dominated by every pooling rule.
   - `scrambledWorldBlocksFactorDiscovery`: on coupled XOR outcomes over `Bool × Bool`, every
     single-channel cut induces `Observation.FiberSplit`, XOR admits no additive decomposition, and
     L-shaped probing fails to distinguish XOR from OR at the held-out corner `(true, true)`.
-/

namespace Dao.Core.Communication.TribalCutAlignment

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Expression
open Dao.Core.Structure.CausalCompression
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.WenSemantics.SituationOperator

universe u v w z q x y

/-! ## 1. Operational Equivalence & Coarsest Aligned Cut -/

section OperationalEquiv

variable {W : Type u} {ActA : Type v} {ActB : Type w} {Out : Type z}

/-- Two world states are operationally equivalent iff every joint action yields the same outcome. -/
def OpEquiv (outcome : W → ActA → ActB → Out) (w₁ w₂ : W) : Prop :=
  ∀ a b, outcome w₁ a b = outcome w₂ a b

theorem opEquivRefl (outcome : W → ActA → ActB → Out) (w : W) : OpEquiv outcome w w :=
  fun _ _ => rfl

theorem opEquivSymm {outcome : W → ActA → ActB → Out} {w₁ w₂ : W}
    (h : OpEquiv outcome w₁ w₂) : OpEquiv outcome w₂ w₁ :=
  fun a b => (h a b).symm

theorem opEquivTrans {outcome : W → ActA → ActB → Out} {w₁ w₂ w₃ : W}
    (h₁ : OpEquiv outcome w₁ w₂) (h₂ : OpEquiv outcome w₂ w₃) : OpEquiv outcome w₁ w₃ :=
  fun a b => (h₁ a b).trans (h₂ a b)

/-- A local partition `q : W → Sig` is outcome-sound when merged states are operationally
equivalent (zero false merges across joint actions). -/
def OutcomeSound (outcome : W → ActA → ActB → Out) {Sig : Type q} (q : W → Sig) : Prop :=
  ∀ w₁ w₂, q w₁ = q w₂ → OpEquiv outcome w₁ w₂

/-- A local partition `q : W → Sig` supports a total decoder predicting every joint outcome. -/
def CanDecodeOutcome (outcome : W → ActA → ActB → Out) {Sig : Type q} (q : W → Sig) : Prop :=
  ∃ dec : ActA → ActB → Sig → Out, ∀ w a b, dec a b (q w) = outcome w a b

/-- Contextual-summary link to `Observation.ExactSummary`: `q` is an exact summary of the
triple-indexed query family `(a, b, o) ↦ outcome w a b = o` iff `OutcomeSound outcome q`. -/
theorem exactSummaryIffOutcomeSound (outcome : W → ActA → ActB → Out)
    {Sig : Type q} (q : W → Sig) :
    ExactSummary (fun (k : ActA × ActB × Out) w => outcome w k.1 k.2.1 = k.2.2) q ↔
      OutcomeSound outcome q := by
  refine (exactSummaryIffFibers _ q).trans ?_
  constructor
  · intro hFib w₁ w₂ hq a b
    have hIff := hFib w₁ w₂ hq (a, b, outcome w₁ a b)
    exact (hIff.mp rfl).symm
  · intro hSound w₁ w₂ hq k
    have hEq := hSound w₁ w₂ hq k.1 k.2.1
    exact ⟨fun h1 => hEq.symm.trans h1, fun h2 => hEq.trans h2⟩

/-- With a constructive section `sec`, decodability of every joint outcome is equivalent to
`OutcomeSound` (zero `Classical.choice`). -/
theorem canDecodeOutcomeIffSound (outcome : W → ActA → ActB → Out)
    {Sig : Type q} (q : W → Sig) (sec : Sig → W) (hBack : ∀ k, q (sec k) = k) :
    CanDecodeOutcome outcome q ↔ OutcomeSound outcome q := by
  constructor
  · rintro ⟨dec, hDec⟩ w₁ w₂ hq a b
    exact (hDec w₁ a b).symm.trans ((congrArg (dec a b) hq).trans (hDec w₂ a b))
  · intro hSound
    exact ⟨fun a b k => outcome (sec k) a b,
      fun w a b => hSound (sec (q w)) w (hBack (q w)) a b⟩

/-- A partition `qMin : W → QMin` exactly realizes `OpEquiv outcome`. -/
def OpRealization (outcome : W → ActA → ActB → Out) {QMin : Type q} (qMin : W → QMin) : Prop :=
  ∀ w₁ w₂, qMin w₁ = qMin w₂ ↔ OpEquiv outcome w₁ w₂

/-- A joint policy `(polA, polB)` over local cuts `(qA, qB)` fails on any pair merged by both
tribes that admits no common winning action (`Observation.Response.conflict`). -/
theorem mergedPairBlocksJointWin {SigA : Type q} {SigB : Type x}
    (JointWin : W → ActA → ActB → Prop)
    (qA : W → SigA) (qB : W → SigB)
    {w₁ w₂ : W} (hA : qA w₁ = qA w₂) (hB : qB w₁ = qB w₂)
    (hApart : ∀ a b, JointWin w₁ a b → JointWin w₂ a b → False) :
    ¬ Response.Shared (fun _ => True)
        (fun w => (qA w, qB w)) (fun w (ab : ActA × ActB) => JointWin w ab.1 ab.2) :=
  Response.conflict trivial trivial
    (congrArg (fun p => (p, qB w₁)) hA |>.trans (congrArg (fun r => (qA w₂, r)) hB))
    (fun ab h1 h2 => hApart ab.1 ab.2 h1 h2)

/-- **Theorem 1 (`operationalEquivCoarsestAlignedCut`, `#[]`):**
Without any shared dictionary or pre-aligned meaning type:
1. Any realization `qMin : W → QMin` of `OpEquiv outcome` is outcome-sound (`OutcomeSound`) and
   supports outcome decoding whenever it has a section.
2. **Coarsest universal factorization**: for every outcome-sound local partition `q : W → Sig`
   admitting a section `sec`, there exists a **unique** map `factor : Sig → QMin` such that
   `∀ w, qMin w = factor (q w)`.
3. **Zero-dictionary mutual alignment**: if Tribe A's partition `qA : W → SigA` (with section
   `secA`) and Tribe B's partition `qB : W → SigB` (with section `secB`) both realize
   `OpEquiv outcome`, there exists a **unique** mutual translation bijection
   `align : CarrierBijection SigA SigB` with `∀ w, align.toFun (qA w) = qB w` and
   `∀ w, align.invFun (qB w) = qA w`.
4. **Cross-tribe transfer of any sound local refinement**: any sound `qA` with section `secA`
   translates uniquely into any realization `qB` of `OpEquiv outcome`. -/
theorem operationalEquivCoarsestAlignedCut (outcome : W → ActA → ActB → Out)
    {QMin : Type q} (qMin : W → QMin) (hReal : OpRealization outcome qMin) :
    OutcomeSound outcome qMin ∧
    (∀ (secMin : QMin → W), (∀ k, qMin (secMin k) = k) → CanDecodeOutcome outcome qMin) ∧
    (∀ {Sig : Type x} (q : W → Sig) (sec : Sig → W),
      OutcomeSound outcome q → (∀ k, q (sec k) = k) →
      ∃ factor : Sig → QMin,
        (∀ w, qMin w = factor (q w)) ∧
        (∀ g : Sig → QMin, (∀ w, qMin w = g (q w)) → ∀ k, g k = factor k)) ∧
    (∀ {SigA : Type x} {SigB : Type y}
      (qA : W → SigA) (secA : SigA → W), (∀ a, qA (secA a) = a) →
      ∀ (qB : W → SigB) (secB : SigB → W), (∀ b, qB (secB b) = b) →
      OpRealization outcome qA → OpRealization outcome qB →
      ∃ align : CarrierBijection SigA SigB,
        (∀ w, align.toFun (qA w) = qB w) ∧
        (∀ w, align.invFun (qB w) = qA w) ∧
        (∀ g : SigA → SigB, (∀ w, g (qA w) = qB w) → ∀ a, g a = align.toFun a)) := by
  have hSoundMin : OutcomeSound outcome qMin := fun w₁ w₂ hq => (hReal w₁ w₂).mp hq
  refine ⟨hSoundMin, ?_, ?_, ?_⟩
  · intro secMin hBack
    exact (canDecodeOutcomeIffSound outcome qMin secMin hBack).mpr hSoundMin
  · intro Sig q sec hSound hBack
    refine ⟨fun k => qMin (sec k), ?_, ?_⟩
    · intro w
      exact (hReal w (sec (q w))).mpr (hSound w (sec (q w)) (hBack (q w)).symm)
    · intro g hg k
      exact (congrArg g (hBack k)).symm.trans (hg (sec k)).symm
  · intro SigA SigB qA secA hBackA qB secB hBackB hRealA hRealB
    let f : SigA → SigB := fun a => qB (secA a)
    let fInv : SigB → SigA := fun b => qA (secB b)
    have hLeft : ∀ a : SigA, fInv (f a) = a := fun a => by
      have hOp : OpEquiv outcome (secB (qB (secA a))) (secA a) :=
        (hRealB _ _).mp (hBackB (qB (secA a)))
      exact ((hRealA _ _).mpr hOp).trans (hBackA a)
    have hRight : ∀ b : SigB, f (fInv b) = b := fun b => by
      have hOp : OpEquiv outcome (secA (qA (secB b))) (secB b) :=
        (hRealA _ _).mp (hBackA (qA (secB b)))
      exact ((hRealB _ _).mpr hOp).trans (hBackB b)
    refine ⟨⟨f, fInv, hLeft, hRight⟩, ?_, ?_, ?_⟩
    · intro w
      have hOp : OpEquiv outcome (secA (qA w)) w := (hRealA _ _).mp (hBackA (qA w))
      exact (hRealB _ _).mpr hOp
    · intro w
      have hOp : OpEquiv outcome (secB (qB w)) w := (hRealB _ _).mp (hBackB (qB w))
      exact (hRealA _ _).mpr hOp
    · intro g hg a
      exact (congrArg g (hBackA a)).symm.trans (hg (secA a))

/-- If two tribes maintain a shared operational cut `qMin` (with `secMin`) and speak each other's
aligned signs, every single-step operational question agrees identically (`SharedSigns` bridge). -/
theorem alignedCutsCarryOperationalDecode (outcome : W → ActA → ActB → Out)
    {SigA : Type x} {SigB : Type y}
    (qA : W → SigA) (secA : SigA → W) (hBackA : ∀ a, qA (secA a) = a)
    (qB : W → SigB) (secB : SigB → W) (hBackB : ∀ b, qB (secB b) = b)
    (hRealA : OpRealization outcome qA) (hRealB : OpRealization outcome qB) :
    ∃ (align : CarrierBijection SigA SigB)
      (decA : ActA → ActB → SigA → Out) (decB : ActA → ActB → SigB → Out),
      (∀ w a b, decA a b (qA w) = outcome w a b) ∧
      (∀ w a b, decB a b (align.toFun (qA w)) = decA a b (qA w)) ∧
      (∀ w a b, decA a b (align.invFun (qB w)) = decB a b (qB w)) := by
  obtain ⟨_, _, _, hAlign⟩ := operationalEquivCoarsestAlignedCut outcome qA hRealA
  obtain ⟨align, hFwd, hInv, _⟩ := hAlign qA secA hBackA qB secB hBackB hRealA hRealB
  let decA : ActA → ActB → SigA → Out := fun a b s => outcome (secA s) a b
  let decB : ActA → ActB → SigB → Out := fun a b s => outcome (secB s) a b
  have hDecA : ∀ w a b, decA a b (qA w) = outcome w a b :=
    fun w a b => (hRealA _ _).mp (hBackA (qA w)) a b
  have hDecB : ∀ w a b, decB a b (qB w) = outcome w a b :=
    fun w a b => (hRealB _ _).mp (hBackB (qB w)) a b
  refine ⟨align, decA, decB, hDecA, ?_, ?_⟩
  · intro w a b
    exact (congrArg (decB a b) (hFwd w)).trans ((hDecB w a b).trans (hDecA w a b).symm)
  · intro w a b
    exact (congrArg (decA a b) (hInv w)).trans ((hDecA w a b).trans (hDecB w a b).symm)

end OperationalEquiv

/-! ## 2. Automorphism Relabeling Wall (Sharp Obstruction) -/

section AutomorphismWall

variable {W : Type u} {ActA : Type v} {ActB : Type w} {Out : Type z}

/-- A bijection `σ : CarrierBijection W W` is an operational automorphism when it preserves
every joint operational outcome across all worlds and joint actions. -/
def IsOutcomeAuto (outcome : W → ActA → ActB → Out) (σ : CarrierBijection W W) : Prop :=
  ∀ w a b, outcome (σ.toFun w) a b = outcome w a b

/-- An adaptive two-tribe interaction protocol: given internal protocol state `P` (combining both
tribes' memories and turns), choose the next joint action pair `nextAct` and update memory solely
from the previous state, chosen actions, and observed outcome. -/
structure InteractionProtocol (ActA : Type v) (ActB : Type w) (Out : Type z) (P : Type q) where
  init : P
  nextAct : P → ActA × ActB
  update : P → ActA → ActB → Out → P

/-- Protocol state reached at step `t : Nat` in world `w`. -/
def protoStateAt {P : Type q}
    (outcome : W → ActA → ActB → Out) (proto : InteractionProtocol ActA ActB Out P)
    (w : W) : Nat → P
  | 0 => proto.init
  | t + 1 =>
    let st := protoStateAt outcome proto w t
    let ab := proto.nextAct st
    proto.update st ab.1 ab.2 (outcome w ab.1 ab.2)

/-- Observation triple emitted at step `t : Nat` in world `w`. -/
def protoObsAt {P : Type q}
    (outcome : W → ActA → ActB → Out) (proto : InteractionProtocol ActA ActB Out P)
    (w : W) (t : Nat) : ActA × ActB × Out :=
  let ab := proto.nextAct (protoStateAt outcome proto w t)
  (ab.1, ab.2, outcome w ab.1 ab.2)

/-- Full finite observation transcript of length `n` recorded by the tribes in world `w`. -/
def protoHistory {P : Type q}
    (outcome : W → ActA → ActB → Out) (proto : InteractionProtocol ActA ActB Out P)
    (w : W) : Nat → List (ActA × ActB × Out)
  | 0 => []
  | n + 1 => protoObsAt outcome proto w n :: protoHistory outcome proto w n

/-- Any two `OpEquiv` worlds produce identical protocol states at every step `t : Nat`. -/
theorem opEquivProtoStateEq {P : Type q}
    (outcome : W → ActA → ActB → Out) (proto : InteractionProtocol ActA ActB Out P)
    {w₁ w₂ : W} (hEq : OpEquiv outcome w₁ w₂) :
    ∀ t : Nat, protoStateAt outcome proto w₁ t = protoStateAt outcome proto w₂ t
  | 0 => rfl
  | t + 1 => by
    have ih := opEquivProtoStateEq outcome proto hEq t
    unfold protoStateAt
    rw [ih]
    let st := protoStateAt outcome proto w₂ t
    let ab := proto.nextAct st
    exact congrArg (proto.update st ab.1 ab.2) (hEq ab.1 ab.2)

/-- Any two `OpEquiv` worlds produce identical observation triples at every step `t : Nat`. -/
theorem opEquivProtoObsEq {P : Type q}
    (outcome : W → ActA → ActB → Out) (proto : InteractionProtocol ActA ActB Out P)
    {w₁ w₂ : W} (hEq : OpEquiv outcome w₁ w₂) (t : Nat) :
    protoObsAt outcome proto w₁ t = protoObsAt outcome proto w₂ t := by
  have hSt := opEquivProtoStateEq outcome proto hEq t
  unfold protoObsAt
  rw [hSt]
  let st := protoStateAt outcome proto w₂ t
  let ab := proto.nextAct st
  exact congrArg (fun o => (ab.1, ab.2, o)) (hEq ab.1 ab.2)

/-- Any two `OpEquiv` worlds produce identical finite transcripts of every length `n : Nat`. -/
theorem opEquivProtoHistoryEq {P : Type q}
    (outcome : W → ActA → ActB → Out) (proto : InteractionProtocol ActA ActB Out P)
    {w₁ w₂ : W} (hEq : OpEquiv outcome w₁ w₂) :
    ∀ n : Nat, protoHistory outcome proto w₁ n = protoHistory outcome proto w₂ n
  | 0 => rfl
  | n + 1 =>
    congrArg (fun hd => hd :: protoHistory outcome proto w₁ n)
      (opEquivProtoObsEq outcome proto hEq n) |>.trans
    (congrArg (fun tl => protoObsAt outcome proto w₂ n :: tl)
      (opEquivProtoHistoryEq outcome proto hEq n))

/-- **Theorem 2 (`automorphismRelabelingWall`, sharp obstruction, `#[]`):**
If an operational automorphism `σ : CarrierBijection W W` preserves all outcomes while moving a
private internal predicate `Priv` at some state `w₀` (`Priv w₀ ∧ ¬ Priv (σ.toFun w₀)`), then for
EVERY adaptive two-tribe interaction protocol `proto` of ANY state space `P`:
1. `OpEquiv outcome w₀ (σ.toFun w₀)` holds;
2. The infinite observation streams agree pointwise (`∀ t : Nat, protoObsAt ... w₀ t = protoObsAt ... (σ.toFun w₀) t`)
   and every finite transcript agrees identically (`∀ n : Nat, protoHistory ... w₀ n = protoHistory ... (σ.toFun w₀) n`);
3. `Observation.FiberSplit` holds on every finite transcript `protoHistory outcome proto · n`;
4. NO certificate closed under infinite operational agreement (`SameStream`) can be both sound and
   complete for `Priv` (`Observation.agreeRefutesClosedCert`), and no decoder from any finite
   transcript recovers `Priv` (`Observation.fiberSplitRefutesReadsOff`).
So interaction cannot tell a world from its image under such a `σ`. -/
theorem automorphismRelabelingWall {P : Type q}
    (outcome : W → ActA → ActB → Out)
    (σ : CarrierBijection W W) (hAuto : IsOutcomeAuto outcome σ)
    (Priv : W → Prop) {w₀ : W} (hYes : Priv w₀) (hNo : ¬ Priv (σ.toFun w₀))
    (proto : InteractionProtocol ActA ActB Out P) :
    let sameStream : W → W → Prop :=
      fun w₁ w₂ => ∀ t : Nat, protoObsAt outcome proto w₁ t = protoObsAt outcome proto w₂ t
    OpEquiv outcome w₀ (σ.toFun w₀) ∧
    sameStream w₀ (σ.toFun w₀) ∧
    (∀ n : Nat, protoHistory outcome proto w₀ n = protoHistory outcome proto (σ.toFun w₀) n) ∧
    (∀ n : Nat, FiberSplit (fun w => protoHistory outcome proto w n) Priv) ∧
    (∀ n : Nat, ¬ ∃ d : List (ActA × ActB × Out) → Prop,
      ∀ w, Priv w ↔ d (protoHistory outcome proto w n)) ∧
    (∀ cert : W → Prop, Closed sameStream cert →
      ¬ ((∀ w, Priv w → cert w) ∧ (∀ w, cert w → Priv w))) := by
  intro sameStream
  have hOp : OpEquiv outcome w₀ (σ.toFun w₀) := opEquivSymm (fun a b => hAuto w₀ a b)
  have hStream : sameStream w₀ (σ.toFun w₀) := fun t => opEquivProtoObsEq outcome proto hOp t
  have hHist : ∀ n : Nat,
      protoHistory outcome proto w₀ n = protoHistory outcome proto (σ.toFun w₀) n :=
    fun n => opEquivProtoHistoryEq outcome proto hOp n
  refine ⟨hOp, hStream, hHist, ?_, ?_, ?_⟩
  · intro n
    exact ⟨w₀, σ.toFun w₀, hHist n, hYes, hNo⟩
  · intro n
    exact fiberSplitRefutesReadsOff ⟨w₀, σ.toFun w₀, hHist n, hYes, hNo⟩
  · intro cert hClosed
    exact (agreeRefutesClosedCert hStream hYes hNo cert hClosed).2.2

/-- **Automorphism relabeling invariance of local partitions (`autoRelabeledCutStillRealizes`):**
Precomposing a realization `qB` with any operational automorphism `σ` yields an equally valid
realization `qB ∘ σ.toFun` of `OpEquiv outcome` — indistinguishable from `qB` via any joint
operational interaction. -/
theorem autoRelabeledCutStillRealizes (outcome : W → ActA → ActB → Out)
    {SigB : Type x} (qB : W → SigB) (hReal : OpRealization outcome qB)
    (σ : CarrierBijection W W) (hAuto : IsOutcomeAuto outcome σ) :
    OpRealization outcome (fun w => qB (σ.toFun w)) := by
  intro w₁ w₂
  refine (hReal (σ.toFun w₁) (σ.toFun w₂)).trans ?_
  constructor
  · intro h a b
    exact (hAuto w₁ a b).symm.trans ((h a b).trans (hAuto w₂ a b))
  · intro h a b
    exact (hAuto w₁ a b).trans ((h a b).trans (hAuto w₂ a b).symm)

end AutomorphismWall

/-! ## 3. A Given Pair Shows That One Given Feature Is Not Exact -/

section NicheContact

variable {W : Type u} {ActA : Type v} {ActB : Type w} {Out : Type z} {F : Type q}

/-- Niche-local exactness: on subworld `D ⊆ W`, partition `q` merges only operationally
equivalent states. -/
def NicheExact (outcome : W → ActA → ActB → Out) (D : W → Prop) (q : W → F) : Prop :=
  ∀ w₁ w₂, D w₁ → D w₂ → q w₁ = q w₂ → OpEquiv outcome w₁ w₂

/-- **Theorem 3 (`separatingPairRefutesGivenFeature`, `#[]`):**
Tribe A inhabits isolated niche `WA ⊆ W` where accidental feature `acc` agrees identically with
causal feature `caus` (`∀ w, WA w → acc w = caus w`), and `caus` is exact on `WA ∪ WB`.
When Tribe A contacts Tribe B on `WB ⊆ W` supplying a witness pair `w₁, w₂ ∈ WA ∪ WB` with
`acc w₁ = acc w₂` yet separated by some joint action `(a₀, b₀)` (`outcome w₁ a₀ b₀ ≠ outcome w₂ a₀ b₀`):
1. `acc` is niche-exact on Tribe A's isolated niche `WA`;
2. Contact creates an explicit `Observation.FiberSplit` for `acc` on the subtype `{w // WA w ∨ WB w}`;
3. No decoder over `acc` can read outcomes on `WA ∪ WB`, and `¬ NicheExact outcome (WA ∪ WB) acc`;
4. `caus` is `NicheExact` across `WA ∪ WB`; this is the premise `hCausExact`, returned unchanged.
Only the given `acc` is refuted. No other feature is considered, and nothing singles out `caus`. -/
theorem separatingPairRefutesGivenFeature
    (outcome : W → ActA → ActB → Out)
    (WA WB : W → Prop) (acc caus : W → F)
    (hAgreeNiche : ∀ w, WA w → acc w = caus w)
    (hCausExact : NicheExact outcome (fun w => WA w ∨ WB w) caus)
    {w₁ w₂ : W} (hMem₁ : WA w₁ ∨ WB w₁) (hMem₂ : WA w₂ ∨ WB w₂)
    (hAccMerge : acc w₁ = acc w₂)
    {a₀ : ActA} {b₀ : ActB} (hSep : outcome w₁ a₀ b₀ ≠ outcome w₂ a₀ b₀) :
    let Union := fun w => WA w ∨ WB w
    let P : {w : W // Union w} → Prop := fun s => outcome s.1 a₀ b₀ = outcome w₁ a₀ b₀
    NicheExact outcome WA acc ∧
    caus w₁ ≠ caus w₂ ∧
    FiberSplit (fun s : {w : W // Union w} => acc s.1) P ∧
    (¬ ∃ d : F → Prop, ∀ s : {w : W // Union w}, P s ↔ d (acc s.1)) ∧
    ¬ NicheExact outcome Union acc ∧
    NicheExact outcome Union caus := by
  intro Union P
  have hAccNiche : NicheExact outcome WA acc := by
    intro u v hu hv hEq
    have hCEq : caus u = caus v :=
      (hAgreeNiche u hu).symm.trans (hEq.trans (hAgreeNiche v hv))
    exact hCausExact u v (Or.inl hu) (Or.inl hv) hCEq
  have hCausApart : caus w₁ ≠ caus w₂ := fun hEq =>
    hSep (hCausExact w₁ w₂ hMem₁ hMem₂ hEq a₀ b₀)
  have hSplit : FiberSplit (fun s : {w : W // Union w} => acc s.1) P :=
    ⟨⟨w₁, hMem₁⟩, ⟨w₂, hMem₂⟩, hAccMerge, rfl, fun h => hSep h.symm⟩
  have hNoDecode : ¬ ∃ d : F → Prop, ∀ s : {w : W // Union w}, P s ↔ d (acc s.1) :=
    fiberSplitRefutesReadsOff hSplit
  have hNotExact : ¬ NicheExact outcome Union acc := fun hEx =>
    hSep (hEx w₁ w₂ hMem₁ hMem₂ hAccMerge a₀ b₀)
  exact ⟨hAccNiche, hCausApart, hSplit, hNoDecode, hNotExact, hCausExact⟩

/-- Suppose that on `U` states with different `caus` are never operationally equivalent, and that
equality of `caus` values is decidable. Then every code `q` that is exact on `U` determines `caus`
there. -/
theorem unionViabilityEliminatesAccidentalCodes
    (outcome : W → ActA → ActB → Out)
    (U : W → Prop) (caus : W → F)
    (hWitnesses : ∀ w₁ w₂, U w₁ → U w₂ → caus w₁ ≠ caus w₂ → ¬ OpEquiv outcome w₁ w₂)
    {G : Type x} (q : W → G) (hSurvives : NicheExact outcome U q)
    (decEqCaus : ∀ x y : F, Decidable (x = y)) :
    ∀ w₁ w₂, U w₁ → U w₂ → q w₁ = q w₂ → caus w₁ = caus w₂ := by
  intro w₁ w₂ h1 h2 hq
  match decEqCaus (caus w₁) (caus w₂) with
  | isTrue hEq => exact hEq
  | isFalse hNe => exact False.elim (hWitnesses w₁ w₂ h1 h2 hNe (hSurvives w₁ w₂ h1 h2 hq))

end NicheContact

/-! ## 4. Write-Isolated Interventions & L-Shaped Probes of Given Factors -/

section WriteIsolatedFactors

variable {X : Type u} {Y : Type u}

/-- Constructive two-channel product `ModularSystem` on `X × Y`: channel `false` is coordinate `X`
and channel `true` is coordinate `Y`, with independent constant overrides. -/
def productModularSystem (X : Type u) (Y : Type u) :
    ModularSystem (X × Y) Bool (fun b => Bool.casesOn b X Y) ((X × Y) → X ⊕ Y) where
  channel b s := Bool.casesOn b s.1 s.2
  mech b s := Bool.casesOn b (.inl s.1) (.inr s.2)
  stepOf sys s :=
    let x' := match sys false s with | .inl x => x | .inr _ => s.1
    let y' := match sys true s with | .inl _ => s.2 | .inr y => y
    (x', y')
  override sys i m' j :=
    Bool.casesOn i
      (Bool.casesOn j m' (sys true))
      (Bool.casesOn j (sys false) m')
  overrideEq _ i _ := by cases i <;> rfl
  overrideNe _ i _ j hne := by
    cases i <;> cases j
    · exact absurd rfl hne
    · rfl
    · rfl
    · exact absurd rfl hne

/-- Admissible single-channel surgical overrides `do₁(x')` and `do₂(y')`. -/
def productInterventions {X : Type u} {Y : Type u} (i : Bool) (m' : (X × Y) → X ⊕ Y) : Prop :=
  Bool.casesOn i (∃ x' : X, ∀ s, m' s = .inl x') (∃ y' : Y, ∀ s, m' s = .inr y')

/-- `productModularSystem` is strictly `ModularWriteIsolated` for diagonal scope `i = j`. -/
theorem productModularWriteIsolated (X : Type u) (Y : Type u) :
    ModularWriteIsolated (productModularSystem X Y) (productModularSystem X Y).mech
      (fun i j => i = j) (productInterventions (X := X) (Y := Y)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro i m' j s hi hNe
  cases i <;> cases j
  · exact False.elim (hNe rfl)
  · rfl
  · rfl
  · exact False.elim (hNe rfl)

/-- Channel-1 surgical update `do₁(x')` overwrites `X` and leaves `Y` untouched. -/
def doCh1 (x' : X) (s : X × Y) : X × Y :=
  doStep (productModularSystem X Y) (productModularSystem X Y).mech false (fun _ => .inl x') s

/-- Channel-2 surgical update `do₂(y')` overwrites `Y` and leaves `X` untouched. -/
def doCh2 (y' : Y) (s : X × Y) : X × Y :=
  doStep (productModularSystem X Y) (productModularSystem X Y).mech true (fun _ => .inr y') s

/-- Channel-1 and channel-2 surgical updates commute identically (`(x', y')`). -/
theorem doChCommute (x' : X) (y' : Y) (s : X × Y) :
    doCh1 x' (doCh2 y' s) = doCh2 y' (doCh1 x' s) := rfl

/-- Membership-free probe list: all pairs `(x, y₀)` with `x ∈ xs`, plus `(x₀, y)` for `y ∈ ys`
distinct from `y₀` (L-shaped spanning set anchored at `(x₀, y₀)`). -/
def filterNe {α : Type u} (decEq : ∀ a b : α, Decidable (a = b)) (target : α) : List α → List α
  | [] => []
  | a :: rest =>
    match decEq a target with
    | isTrue _ => filterNe decEq target rest
    | isFalse _ => a :: filterNe decEq target rest

/-- L-shaped spanning probe list: `{(x, y₀) | x ∈ xs} ∪ {(x₀, y) | y ∈ ys, y ≠ y₀}`. -/
def lShapeProbes (decEqY : ∀ a b : Y, Decidable (a = b))
    (xs : List X) (ys : List Y) (x₀ : X) (y₀ : Y) : List (X × Y) :=
  xs.map (fun x => (x, y₀)) ++ (filterNe decEqY y₀ ys).map (fun y => (x₀, y))

private theorem listMapLength {α : Type u} {β : Type v} (f : α → β) :
    ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (listMapLength f rest)

private theorem listLengthAppend {α : Type u} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

private theorem listMemAppendLeft {α : Type u} {a : α} :
    ∀ {xs : List α} (ys : List α), a ∈ xs → a ∈ xs ++ ys
  | _ :: _, _, .head _ => .head _
  | _ :: _, ys, .tail _ h => .tail _ (listMemAppendLeft ys h)

private theorem listMemAppendRight {α : Type u} {a : α} :
    ∀ (xs : List α) {ys : List α}, a ∈ ys → a ∈ xs ++ ys
  | [], _, h => h
  | _ :: xs, _, h => .tail _ (listMemAppendRight xs h)

private theorem listMemMap {α : Type u} {β : Type v} (f : α → β) {a : α} :
    ∀ {xs : List α}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (listMemMap f h)

/-- Constructive duplicate-freeness predicate (zero `propext`). -/
inductive NoDup {α : Type u} : List α → Prop where
  | nil : NoDup []
  | cons {a : α} {rest : List α} : (¬ a ∈ rest) → NoDup rest → NoDup (a :: rest)

/-- Exact count of `filterNe` when `target` appears exactly once in `ys`. -/
theorem filterNeLengthSucc (decEq : ∀ a b : Y, Decidable (a = b)) (target : Y) :
    ∀ ys : List Y, NoDup ys → target ∈ ys → (filterNe decEq target ys).length + 1 = ys.length
  | [], _, hMem => nomatch hMem
  | a :: rest, .cons hNotIn hND, hMem => by
    show (match decEq a target with
      | isTrue _ => filterNe decEq target rest
      | isFalse _ => a :: filterNe decEq target rest).length + 1 = rest.length + 1
    match decEq a target with
    | isTrue hEq =>
      have hRestZero : ∀ l : List Y, ¬ target ∈ l → filterNe decEq target l = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons b bs ih =>
          intro hNot
          show (match decEq b target with
            | isTrue _ => filterNe decEq target bs
            | isFalse _ => b :: filterNe decEq target bs) = b :: bs
          match decEq b target with
          | isTrue hBeq =>
            exact False.elim (hNot (Eq.subst (motive := fun z => z ∈ b :: bs) hBeq (.head _)))
          | isFalse _ =>
            exact congrArg (b :: ·) (ih (fun hm => hNot (.tail _ hm)))
      have hNoTgt : ¬ target ∈ rest := fun hm =>
        hNotIn (Eq.subst (motive := fun z => z ∈ rest) hEq.symm hm)
      exact congrArg (· + 1) (congrArg List.length (hRestZero rest hNoTgt))
    | isFalse hNe =>
      have hInRest : target ∈ rest := by
        cases hMem with
        | head => exact False.elim (hNe rfl)
        | tail _ hm => exact hm
      have ih := filterNeLengthSucc decEq target rest hND hInRest
      exact congrArg Nat.succ ih

/-- Membership characterization for `filterNe`. -/
theorem memFilterNe {α : Type u} (decEq : ∀ a b : α, Decidable (a = b)) (target : α) :
    ∀ (ys : List α) (y : α), y ∈ filterNe decEq target ys ↔ (y ∈ ys ∧ y ≠ target)
  | [], _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h.1)
  | a :: rest, y => by
    show y ∈ (match decEq a target with
      | isTrue _ => filterNe decEq target rest
      | isFalse _ => a :: filterNe decEq target rest) ↔ (y ∈ a :: rest ∧ y ≠ target)
    match decEq a target with
    | isTrue hEq =>
      refine (memFilterNe decEq target rest y).trans ?_
      constructor
      · intro ⟨hm, hne⟩; exact ⟨.tail _ hm, hne⟩
      · intro ⟨hm, hne⟩
        cases hm with
        | head => exact False.elim (hne hEq)
        | tail _ h => exact ⟨h, hne⟩
    | isFalse hNe =>
      constructor
      · intro hm
        cases hm with
        | head => exact ⟨.head _, hNe⟩
        | tail _ h =>
          obtain ⟨hr, hyn⟩ := (memFilterNe decEq target rest y).mp h
          exact ⟨.tail _ hr, hyn⟩
      · intro ⟨hm, hyn⟩
        cases hm with
        | head => exact .head _
        | tail _ h => exact .tail _ ((memFilterNe decEq target rest y).mpr ⟨h, hyn⟩)

/-- **Exact L-shape probe count (`lShapeProbesLength`, subtraction-free):**
`|lShapeProbes xs ys x₀ y₀| + 1 = xs.length + ys.length`, strictly fewer than the full table
`xs.length * ys.length` whenever `2 ≤ xs.length` and `2 ≤ ys.length`. -/
theorem lShapeProbesLength (decEqY : ∀ a b : Y, Decidable (a = b))
    (xs : List X) (ys : List Y) (x₀ : X) (y₀ : Y)
    (hND : NoDup ys) (hMem : y₀ ∈ ys) :
    (lShapeProbes decEqY xs ys x₀ y₀).length + 1 = xs.length + ys.length := by
  unfold lShapeProbes
  rw [listLengthAppend, listMapLength, listMapLength, Nat.add_assoc,
      filterNeLengthSucc decEqY y₀ ys hND hMem]

/-- Arithmetic strict savings: `m + n < m * n + 1` (i.e. `m + n - 1 < m * n`) for `2 ≤ m, 2 ≤ n`. -/
theorem lShapeStrictlyBeatsFullTable {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    m + n < m * n + 1 := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm))
  | succ m' =>
    cases m' with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hm))
    | succ a =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hn))
      | succ n' =>
        cases n' with
        | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hn))
        | succ b =>
          have hMul2L : ∀ k : Nat, 2 * k = k + k := fun k => by
            rw [Nat.succ_mul, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
          have hMul2R : ∀ k : Nat, k * 2 = k + k := fun k => by
            rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_zero, Nat.zero_add]
          have hAddMul : ∀ x y z : Nat, (x + y) * z = x * z + y * z := fun x y z => by
            induction z with
            | zero => rfl
            | succ k ih =>
              rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]
              calc (x * k + y * k) + (x + y)
                  = x * k + (y * k + (x + y)) := Nat.add_assoc _ _ _
                _ = x * k + (x + (y * k + y)) := congrArg (x * k + ·) (Nat.add_left_comm _ _ _)
                _ = (x * k + x) + (y * k + y) := (Nat.add_assoc _ _ _).symm
          have hExpand : (a + 2) * (b + 2) + 1 = ((a + 2) + (b + 2)) + (a * b + a + b + 1) := by
            calc (a + 2) * (b + 2) + 1
                = (a * (b + 2) + 2 * (b + 2)) + 1 := by rw [hAddMul]
              _ = ((a * b + a * 2) + ((b + 2) + (b + 2))) + 1 := by rw [Nat.mul_add, hMul2L]
              _ = ((a * b + (a + a)) + ((b + 2) + (b + 2))) + 1 := by rw [hMul2R]
              _ = (a * b + a) + a + ((b + 2) + (b + 2)) + 1 := by
                    rw [Nat.add_assoc (a * b) a a]
              _ = a + (a * b + a) + (b + 2 + (b + 2)) + 1 := by
                    rw [Nat.add_comm (a * b + a) a]
              _ = a + ((a * b + a) + (b + 2 + (b + 2))) + 1 := by
                    rw [Nat.add_assoc a]
              _ = a + (b + 2 + ((a * b + a) + (b + 2))) + 1 := by
                    rw [Nat.add_left_comm (a * b + a) (b + 2) (b + 2)]
              _ = a + (b + 2) + ((a * b + a) + (b + 2)) + 1 := by
                    rw [← Nat.add_assoc a (b + 2)]
              _ = a + (b + 2) + ((a * b + a) + b + 2) + 1 := by
                    rw [← Nat.add_assoc (a * b + a) b 2]
              _ = a + (b + 2) + (2 + ((a * b + a) + b)) + 1 := by
                    rw [Nat.add_comm ((a * b + a) + b) 2]
              _ = (a + (b + 2) + 2) + ((a * b + a) + b) + 1 := by
                    rw [← Nat.add_assoc (a + (b + 2)) 2]
              _ = ((a + 2) + (b + 2)) + (a * b + a + b + 1) := by
                    rw [Nat.add_assoc (a + (b + 2) + 2) (a * b + a + b) 1]
                    congr 1
                    rw [Nat.add_assoc a (b + 2) 2, Nat.add_comm (b + 2) 2,
                        ← Nat.add_assoc a 2 (b + 2)]
          rw [hExpand]
          exact Nat.add_lt_add_left (Nat.succ_pos (a * b + a + b)) ((a + 2) + (b + 2))

/-- Helper: cancellation of left addition in `Nat` (pure `#[]`). -/
private theorem natAddLeftCancel : ∀ {k a b : Nat}, k + a = k + b → a = b
  | 0, a, b, h => (Nat.zero_add a).symm.trans (h.trans (Nat.zero_add b))
  | k + 1, a, b, h =>
    have h' : (k + a) + 1 = (k + b) + 1 :=
      (Nat.succ_add k a).symm.trans (h.trans (Nat.succ_add k b))
    natAddLeftCancel (Nat.succ.inj h')

/-- Helper: cancellation of right addition in `Nat` (pure `#[]`). -/
private theorem natAddRightCancel {k a b : Nat} (h : a + k = b + k) : a = b :=
  natAddLeftCancel ((Nat.add_comm k a).trans (h.trans (Nat.add_comm b k)))

/-- **Additive factored outcome table**: there are `f : X → Nat` and `g : Y → Nat` with
`t (x, y) = f x + g y`. The two coordinates `X` and `Y` are given. -/
def IsAdditiveFactored (t : X × Y → Nat) : Prop :=
  ∃ (f : X → Nat) (g : Y → Nat), ∀ x y, t (x, y) = f x + g y

/-- Parallelogram identity for any additive factored outcome table anchored at `(x₀, y₀)`. -/
theorem additiveParallelogram {t : X × Y → Nat} (hAdd : IsAdditiveFactored t)
    (x₀ x : X) (y₀ y : Y) :
    t (x, y) + t (x₀, y₀) = t (x, y₀) + t (x₀, y) := by
  obtain ⟨f, g, hfg⟩ := hAdd
  rw [hfg x y, hfg x₀ y₀, hfg x y₀, hfg x₀ y]
  calc (f x + g y) + (f x₀ + g y₀)
      = f x + (g y + (f x₀ + g y₀)) := Nat.add_assoc _ _ _
    _ = f x + (f x₀ + (g y + g y₀)) := congrArg (f x + ·) (Nat.add_left_comm _ _ _)
    _ = f x + (f x₀ + (g y₀ + g y)) := congrArg (fun z => f x + (f x₀ + z)) (Nat.add_comm _ _)
    _ = f x + (g y₀ + (f x₀ + g y)) := congrArg (f x + ·) (Nat.add_left_comm _ _ _)
    _ = (f x + g y₀) + (f x₀ + g y) := (Nat.add_assoc _ _ _).symm

/-- **Theorem 4 (`writeIsolatedInterventionsFactorCuts`, `#[]`):**
On a `ModularWriteIsolated` two-channel product world `X × Y` anchored at `(x₀, y₀)`:
1. The two surgical updates `doCh1, doCh2` satisfy `ModularWriteIsolated` and commute identically.
2. For any finite grids `xs, ys` (`y₀ ∈ ys`, `NoDup ys`, `2 ≤ |xs|, 2 ≤ |ys|`), the L-shaped
   probe set `lShapeProbes` has exact size `|xs| + |ys| - 1` (`length + 1 = |xs| + |ys|`) and is
   strictly smaller than the full table `|xs| * |ys|`.
3. **Uniqueness from L-shaped probes**: any two additive factored outcome tables `t₁, t₂` agreeing
   on the L-shaped slice `{(x, y₀) | x ∈ xs} ∪ {(x₀, y) | y ∈ ys}` agree identically on ALL
   unseen cross pairs `(x, y) ∈ xs × ys`.
4. **The anchor does not matter for a given additive table**: for given `f` and `g`, whether `x₁`
   and `x₂` give the same sum `f x + g y` is the same for every `y`. Likewise, whether `y₁` and `y₂`
   give the same sum is the same for every `x`. The coordinates and the functions `f`, `g` are
   given; nothing is discovered. -/
theorem writeIsolatedInterventionsFactorCuts
    (decEqY : ∀ a b : Y, Decidable (a = b))
    (xs : List X) (ys : List Y) (x₀ : X) (y₀ : Y)
    (hND : NoDup ys) (hMemY : y₀ ∈ ys)
    (hm : 2 ≤ xs.length) (hn : 2 ≤ ys.length) :
    ModularWriteIsolated (productModularSystem X Y) (productModularSystem X Y).mech
      (fun i j => i = j) (productInterventions (X := X) (Y := Y)) ∧
    (∀ (x' : X) (y' : Y) (s : X × Y), doCh1 x' (doCh2 y' s) = doCh2 y' (doCh1 x' s)) ∧
    ((lShapeProbes decEqY xs ys x₀ y₀).length + 1 = xs.length + ys.length) ∧
    (xs.length + ys.length < xs.length * ys.length + 1) ∧
    (∀ t₁ t₂ : X × Y → Nat, IsAdditiveFactored t₁ → IsAdditiveFactored t₂ →
      (∀ p, p ∈ lShapeProbes decEqY xs ys x₀ y₀ → t₁ p = t₂ p) →
      x₀ ∈ xs →
      ∀ x y, x ∈ xs → y ∈ ys → t₁ (x, y) = t₂ (x, y)) ∧
    (∀ (f : X → Nat) (g : Y → Nat),
      (∀ x₁ x₂ y₁ y₂,
        (f x₁ + g y₁ = f x₂ + g y₁) ↔ (f x₁ + g y₂ = f x₂ + g y₂)) ∧
      (∀ x₁ x₂ y₁ y₂,
        (f x₁ + g y₁ = f x₁ + g y₂) ↔ (f x₂ + g y₁ = f x₂ + g y₂))) := by
  refine ⟨productModularWriteIsolated X Y, doChCommute,
    lShapeProbesLength decEqY xs ys x₀ y₀ hND hMemY,
    lShapeStrictlyBeatsFullTable hm hn, ?_, ?_⟩
  · intro t₁ t₂ hA₁ hA₂ hAgree hMemX x y hx hy
    have hRow : ∀ u, u ∈ xs → t₁ (u, y₀) = t₂ (u, y₀) := fun u hu =>
      hAgree (u, y₀) (listMemAppendLeft _ (listMemMap (fun z => (z, y₀)) hu))
    have hCol : ∀ v, v ∈ ys → t₁ (x₀, v) = t₂ (x₀, v) := fun v hv =>
      match decEqY v y₀ with
      | isTrue hEq => hEq ▸ hRow x₀ hMemX
      | isFalse hNe =>
        hAgree (x₀, v) (listMemAppendRight _
          (listMemMap (fun z => (x₀, z)) ((memFilterNe decEqY y₀ ys v).mpr ⟨hv, hNe⟩)))
    have h1 := additiveParallelogram hA₁ x₀ x y₀ y
    have h2 := additiveParallelogram hA₂ x₀ x y₀ y
    have hSameRHS : t₁ (x, y₀) + t₁ (x₀, y) = t₂ (x, y₀) + t₂ (x₀, y) := by
      rw [hRow x hx, hCol y hy]
    have hEqSum : t₁ (x, y) + t₁ (x₀, y₀) = t₂ (x, y) + t₁ (x₀, y₀) := by
      rw [h1, hSameRHS, ← h2, ← hRow x₀ hMemX]
    exact natAddRightCancel hEqSum
  · intro f g
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ y₁ y₂
      exact ⟨fun h => congrArg (· + g y₂) (natAddRightCancel h),
             fun h => congrArg (· + g y₁) (natAddRightCancel h)⟩
    · intro x₁ x₂ y₁ y₂
      exact ⟨fun h => congrArg (f x₂ + ·) (natAddLeftCancel h),
             fun h => congrArg (f x₁ + ·) (natAddLeftCancel h)⟩

/-- Paired outcomes: suppose a table `t` agrees with `(f x, g y)` on the L-shaped slice, and suppose
that each entry of `t` pairs the first part of its row entry with the second part of its column
entry. Then `t (x, y) = (f x, g y)` everywhere. That paired form is a premise. The last two parts
say that pairs with one equal member are equal iff the other members are. -/
theorem lShapeRecoversPairedFactors {Out₁ : Type z} {Out₂ : Type q}
    (f : X → Out₁) (g : Y → Out₂) (x₀ : X) (y₀ : Y) :
    (∀ t : X × Y → Out₁ × Out₂,
      (∀ x, t (x, y₀) = (f x, g y₀)) →
      (∀ y, t (x₀, y) = (f x₀, g y)) →
      (∀ x y, t (x, y) = ((t (x, y₀)).1, (t (x₀, y)).2)) →
      ∀ x y, t (x, y) = (f x, g y)) ∧
    (∀ x₁ x₂, (f x₁, g y₀) = (f x₂, g y₀) ↔ f x₁ = f x₂) ∧
    (∀ y₁ y₂, (f x₀, g y₁) = (f x₀, g y₂) ↔ g y₁ = g y₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t hRow hCol hFact x y
    rw [hFact x y, hRow x, hCol y]
  · intro x₁ x₂
    exact ⟨fun h => congrArg Prod.fst h, fun h => congrArg (·, g y₀) h⟩
  · intro y₁ y₂
    exact ⟨fun h => congrArg Prod.snd h, fun h => congrArg (f x₀, ·) h⟩

end WriteIsolatedFactors

/-! ## 5. Adversarial Stakes & Scrambled-World Walls -/

section NegativeWalls

/-- Receiver payoff in the parameterized zero-sum 2-state/2-action game (`K > 0`). -/
def zeroSumReceiver (K : Nat) (state act : Bool) : Nat :=
  Bool.casesOn state (Bool.casesOn act K 0) (Bool.casesOn act 0 K)

/-- Sender payoff in the parameterized zero-sum 2-state/2-action game (`uA + uB = K`). -/
def zeroSumSender (K : Nat) (state act : Bool) : Nat :=
  Bool.casesOn state (Bool.casesOn act 0 K) (Bool.casesOn act K 0)

/-- Exact zero-sum conservation law: `uA(s, a) + uB(s, a) = K` for all `(s, a)`. -/
theorem zeroSumConservation (K : Nat) (state act : Bool) :
    zeroSumSender K state act + zeroSumReceiver K state act = K := by
  cases state <;> cases act
  · exact Nat.zero_add K
  · exact Nat.add_zero K
  · exact Nat.add_zero K
  · exact Nat.zero_add K

/-- Total sender payoff over both states (scaled by 2 for exact `Nat` arithmetic). -/
def senderTotal (K : Nat) (sig resp : Bool → Bool) : Nat :=
  zeroSumSender K false (resp (sig false)) + zeroSumSender K true (resp (sig true))

/-- Total receiver payoff over both states (scaled by 2 for exact `Nat` arithmetic). -/
def receiverTotal (K : Nat) (sig resp : Bool → Bool) : Nat :=
  zeroSumReceiver K false (resp (sig false)) + zeroSumReceiver K true (resp (sig true))

/-- **Theorem 5a (`zeroSumStakesBlockCutAlignment`, `#[]`):**
In the parameterized zero-sum 2-state/2-signal signaling game (`uA + uB = K`, `0 < K`):
1. `uA + uB = K` pointwise and `senderTotal + receiverTotal = K + K`.
2. For EVERY separating (truthful cut-revealing) signaling map `sig` (`sig false ≠ sig true`),
   there exists a receiver best-response `resp` that decodes both states exactly, yielding
   `receiverTotal = K + K` and `senderTotal = 0`.
3. For EVERY pooling (uninformative constant) signaling map `pool` (`pool false = pool true`),
   EVERY receiver rule `resp` fails on at least one state, guaranteeing `senderTotal pool resp = K`
   and `receiverTotal pool resp = K`.
4. Hence truthful cut revelation is strictly dominated by pooling against a best-responding
   opponent: `0 = senderTotal sig bestResp < K = senderTotal pool resp`. -/
theorem zeroSumStakesBlockCutAlignment (K : Nat) (hK : 0 < K) :
    (∀ s a, zeroSumSender K s a + zeroSumReceiver K s a = K) ∧
    (∀ sig : Bool → Bool, sig false ≠ sig true →
      ∃ resp : Bool → Bool,
        (∀ s, resp (sig s) = s) ∧
        receiverTotal K sig resp = K + K ∧
        senderTotal K sig resp = 0) ∧
    (∀ pool : Bool → Bool, pool false = pool true →
      ∀ resp : Bool → Bool,
        (∃ s, resp (pool s) ≠ s) ∧
        senderTotal K pool resp = K ∧
        receiverTotal K pool resp = K) ∧
    (∀ (sig pool : Bool → Bool), sig false ≠ sig true → pool false = pool true →
      ∃ bestResp : Bool → Bool, ∀ resp : Bool → Bool,
        senderTotal K sig bestResp < senderTotal K pool resp) := by
  have hSep : ∀ sig : Bool → Bool, sig false ≠ sig true →
      ∃ resp : Bool → Bool,
        (∀ s, resp (sig s) = s) ∧
        receiverTotal K sig resp = K + K ∧
        senderTotal K sig resp = 0 := by
    intro sig hNe
    have hCases : (sig false = false ∧ sig true = true) ∨ (sig false = true ∧ sig true = false) := by
      cases hf : sig false <;> cases ht : sig true
      · exact False.elim (hNe (hf.trans ht.symm))
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hNe (hf.trans ht.symm))
    cases hCases with
    | inl hId =>
      refine ⟨fun b => b, ?_, ?_, ?_⟩
      · intro s
        cases s with
        | false => exact hId.1
        | true => exact hId.2
      · unfold receiverTotal; rw [hId.1, hId.2]; rfl
      · unfold senderTotal; rw [hId.1, hId.2]; rfl
    | inr hFlip =>
      refine ⟨fun b => !b, ?_, ?_, ?_⟩
      · intro s
        cases s with
        | false => exact congrArg Bool.not hFlip.1
        | true => exact congrArg Bool.not hFlip.2
      · unfold receiverTotal; rw [hFlip.1, hFlip.2]; rfl
      · unfold senderTotal; rw [hFlip.1, hFlip.2]; rfl
  have hPool : ∀ pool : Bool → Bool, pool false = pool true →
      ∀ resp : Bool → Bool,
        (∃ s, resp (pool s) ≠ s) ∧
        senderTotal K pool resp = K ∧
        receiverTotal K pool resp = K := by
    intro pool hEq resp
    have hRewriteS : senderTotal K pool resp =
        zeroSumSender K false (resp (pool false)) + zeroSumSender K true (resp (pool false)) := by
      unfold senderTotal; rw [hEq]
    have hRewriteR : receiverTotal K pool resp =
        zeroSumReceiver K false (resp (pool false)) + zeroSumReceiver K true (resp (pool false)) := by
      unfold receiverTotal; rw [hEq]
    cases hA : resp (pool false)
    · refine ⟨⟨true, fun h => ?_⟩, ?_, ?_⟩
      · rw [← hEq, hA] at h; exact Bool.noConfusion h
      · rw [hRewriteS, hA]; exact Nat.zero_add K
      · rw [hRewriteR, hA]; exact Nat.add_zero K
    · refine ⟨⟨false, fun h => ?_⟩, ?_, ?_⟩
      · rw [hA] at h; exact Bool.noConfusion h
      · rw [hRewriteS, hA]; exact Nat.add_zero K
      · rw [hRewriteR, hA]; exact Nat.zero_add K
  refine ⟨zeroSumConservation K, hSep, hPool, ?_⟩
  intro sig pool hNe hEq
  obtain ⟨bestResp, _, _, hZero⟩ := hSep sig hNe
  refine ⟨bestResp, fun resp => ?_⟩
  have hKVal := (hPool pool hEq resp).2.1
  rw [hZero, hKVal]
  exact hK

/-- Coupled non-write-isolated XOR outcome over `Bool × Bool`. -/
def xorOutcome (p : Bool × Bool) : Bool :=
  Bool.casesOn p.1 p.2 (!p.2)

/-- Coupled OR outcome over `Bool × Bool`, agreeing with `xorOutcome` on the entire L-shape. -/
def orOutcome (p : Bool × Bool) : Bool :=
  Bool.casesOn p.1 p.2 true

/-- Constructive zero-axiom decidable equality on `Bool`. -/
private def boolDecEq : ∀ a b : Bool, Decidable (a = b)
  | false, false => isTrue rfl
  | true, true => isTrue rfl
  | false, true => isFalse (fun h => Bool.noConfusion h)
  | true, false => isFalse (fun h => Bool.noConfusion h)

/-- **Theorem 5b (`scrambledWorldBlocksFactorDiscovery`, `#[]`):**
On the coupled non-write-isolated XOR world `xorOutcome` over `Bool × Bool`:
1. Every factored single-channel cut `q₁ (x, y) := f x` (ignoring `y`) induces an explicit
   `Observation.FiberSplit` and cannot decode `xorOutcome` (`Observation.fiberSplitRefutesReadsOff`),
   and symmetrically for every `q₂ (x, y) := g y` (ignoring `x`).
2. `xorOutcome` (encoded as `0`/`1` in `Nat`) admits **no** additive decomposition
   `f x + g y`.
3. **L-shaped probe failure**: `xorOutcome` and `orOutcome` agree identically on the entire
   L-shaped probe set `{(false, false), (true, false), (false, true)}` anchored at `(false, false)`,
   yet strictly disagree at the held-out corner `(true, true)`. -/
theorem scrambledWorldBlocksFactorDiscovery :
    (∀ {Sig : Type u} (f : Bool → Sig),
      FiberSplit (fun p : Bool × Bool => f p.1) (fun p => xorOutcome p = true) ∧
      ¬ ∃ d : Sig → Prop, ∀ p : Bool × Bool, xorOutcome p = true ↔ d (f p.1)) ∧
    (∀ {Sig : Type u} (g : Bool → Sig),
      FiberSplit (fun p : Bool × Bool => g p.2) (fun p => xorOutcome p = true) ∧
      ¬ ∃ d : Sig → Prop, ∀ p : Bool × Bool, xorOutcome p = true ↔ d (g p.2)) ∧
    (¬ ∃ (f g : Bool → Nat), ∀ x y : Bool, (Bool.casesOn (xorOutcome (x, y)) 0 1) = f x + g y) ∧
    ((∀ p, p ∈ lShapeProbes boolDecEq [false, true] [false, true] false false →
        xorOutcome p = orOutcome p) ∧
      xorOutcome (true, true) ≠ orOutcome (true, true)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Sig f
    have hSplit : FiberSplit (fun p : Bool × Bool => f p.1) (fun p => xorOutcome p = true) :=
      ⟨(false, true), (false, false), rfl, rfl, fun h => Bool.noConfusion h⟩
    exact ⟨hSplit, fiberSplitRefutesReadsOff hSplit⟩
  · intro Sig g
    have hSplit : FiberSplit (fun p : Bool × Bool => g p.2) (fun p => xorOutcome p = true) :=
      ⟨(true, false), (false, false), rfl, rfl, fun h => Bool.noConfusion h⟩
    exact ⟨hSplit, fiberSplitRefutesReadsOff hSplit⟩
  · rintro ⟨f, g, hfg⟩
    have h00 : f false + g false = 0 := (hfg false false).symm
    have h11 : f true + g true = 0 := (hfg true true).symm
    have h01 : f false + g true = 1 := (hfg false true).symm
    have hf0 : f false = 0 := Nat.eq_zero_of_add_eq_zero_right h00
    have hg1 : g true = 0 := Nat.eq_zero_of_add_eq_zero_left h11
    rw [hf0, hg1] at h01
    exact Nat.noConfusion h01
  · refine ⟨?_, fun h => Bool.noConfusion h⟩
    intro p hp
    cases hp with
    | head => rfl
    | tail _ hp =>
      cases hp with
      | head => rfl
      | tail _ hp =>
        cases hp with
        | head => rfl
        | tail _ hp => nomatch hp

/-- Combined statement of both negative obstructions (`zeroSumStakesBlockCutAlignment` and
`scrambledWorldBlocksFactorDiscovery`). -/
theorem adversarialStakesAndScrambledWorldWalls (K : Nat) (hK : 0 < K) :
    ((∀ s a, zeroSumSender K s a + zeroSumReceiver K s a = K) ∧
      (∀ (sig pool : Bool → Bool), sig false ≠ sig true → pool false = pool true →
        ∃ bestResp : Bool → Bool, ∀ resp : Bool → Bool,
          senderTotal K sig bestResp < senderTotal K pool resp)) ∧
    ((¬ ∃ (f g : Bool → Nat), ∀ x y : Bool, (Bool.casesOn (xorOutcome (x, y)) 0 1) = f x + g y) ∧
      ((∀ p, p ∈ lShapeProbes boolDecEq [false, true] [false, true] false false →
          xorOutcome p = orOutcome p) ∧
        xorOutcome (true, true) ≠ orOutcome (true, true))) :=
  ⟨⟨(zeroSumStakesBlockCutAlignment K hK).1, (zeroSumStakesBlockCutAlignment K hK).2.2.2⟩,
   ⟨scrambledWorldBlocksFactorDiscovery.{0}.2.2.1, scrambledWorldBlocksFactorDiscovery.{0}.2.2.2⟩⟩

end NegativeWalls

end Dao.Core.Communication.TribalCutAlignment
