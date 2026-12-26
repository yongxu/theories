## 1. Which Fable claims survive

**The centre survives as a theorem about the greatest observable invariant. `ReachLift` gives an exact criterion for one class of questions. The four-cause classification and the count of five substantive joints do not survive as mathematical conclusions.** The most useful positive change is that two questions left open in §8 now have checked answers: the readability criterion for continued operation, and a concrete two-site system in which Fable’s `persistencePipeline` premises are derived from local moves.

I read §8, including the newly added §8.9, both Fable reports, and the relevant Lean drafts. I worked alone. “Checked in scratch” below means I ran Lean on the [single scratch file](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean). “Argued” covers source readings, hand counterexamples and comparisons with the literature. I made no repository changes and ran no build or test suite.

### (a) One operator and the best readable certificate

**Argued from the Fable proofs.** `BestSound R G` is already `Gfp (guardBoxOp R G)` by definition. At the step relation, `kernelIffGfp` is an existing theorem identifying that fixed point with safety at every reachable state. At an observation fibre, the reduction to “every state in my fibre satisfies `G`” uses reflexivity and transitivity of equal observation. The common formulation is sound. As a map of `G`, it is an **interior** operator: it returns the greatest closed subset *inside* `G`. [BestSound](../../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [Step kernel](../../../../formal/Dao/Core/Kernel/Fixpoint.lean) · [Fable’s fibre proof](../../../../history/design-archive/formal-spine-review/round1/lean/arch-MotherA.lean)

`jointKernelLargest` is the valuable new statement. Its competitors are predicates `K` satisfying **three** conditions: `K` implies `G`, every physical step preserves `K`, and equal observations preserve `K`. Adding fibre jumps turns the last two into a single invariant condition. The proof then reuses the ordinary maximality of the safety kernel. This is a genuine universal property. The certificate it produces is `Prop`-valued. Executability would need more. [Joint construction and maximality](../../../../history/design-archive/formal-spine-review/round1/lean/pillars-Joint.lean)

The word **invariant** cannot be dropped from “best readable certificate”. Give four states self-loops, add `s → r` and `r′ → b`, identify only `r` and `r′` observationally, and let `G` exclude only `b`. The observation of `s` identifies it uniquely, and every physical future of `s` is safe. A sound one-time reader can therefore certify `s`. But `JointKernel` rejects it, because `s → r`, a fibre jump to `r′`, and `r′ → b` reach the breach. Thus a state can lose its invariant certificate even when **its own fibre contains no unsafe state**. This corrects the description of `K \ JointKernel` in the pillars report. [Fable’s interpretation](../round1/03-fable-pillars.md)

### (b) `ReachLift` and the exact trigger of blindness

**Argued from the proof.** The iff is correct, and its converse has content. Fix `s` and choose as the readable guard precisely the set of observation values reachable from `s`. Closure of that guard’s safety kernel forces an observational match for each endpoint reachable from any `t` in the same fibre. The resulting criterion is equality of **sets of reachable endpoint observations**. It quantifies over all `Prop`-valued guards on the observation space. [ReachLift iff](../../../../history/design-archive/formal-spine-review/round1/lean/pillars-Joint.lean)

“Exact trigger of blindness” should read **“exact condition for every readable guard’s all-reachable-states safety verdict to be readable.”** A particular guard such as `True` can remain readable when `ReachLift` fails. Conversely, take two directed three-cycles with observations `0,1,2` around one and `0,2,1` around the other. Every state can reach every observation, so `ReachLift` holds. From the two states reading `0`, the next reading and the observation trace differ. A still smaller example separates it from continued operation: a self-loop and a deadlock under one constant observation satisfy `ReachLift`.

**Checked in scratch, zero axioms.** Fable’s conjecture about continued operation is correct. With `CanStep P x := ∃ a t, P.step x a t`, the exact criterion is:

```lean
example {S : Type u} {A : Type v} {Z : Type w}
    (P : Process S A) (q : S → Z) :
    (∀ g : Z → Prop, Closed (fun s t => q s = q t)
      (ViabilityKernel P (fun x => g (q x) ∧ CanStep P x))) ↔
    (∀ s t, q s = q t → ViabilityKernel P (CanStep P) s →
      ∀ v, Reach P t v → CanStep P v ∧ ∃ u, Reach P s u ∧ q u = q v) :=
  readableLiveKernelsIff P q
```

The asymmetry is important. The matching obligation starts at a state `s` from which **every reachable state can step**. If neither representative has that property, all their continued-operation verdicts already fail, and those verdicts cannot distinguish their reachable observations. Requiring unconditional `ReachLift` would be too strong. [Checked proof](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean)

### (c) Failure paths and “three pillars, four causes”

**Argued.** The constructive statement is positive: the joint continued-operation certificate holds at `s` iff **every** endpoint reachable by physical steps and fibre jumps satisfies `G` and can take a **physical** step. `Live` must refer to the original process. In `withJumps`, every state can jump to itself, including a physically blocked state. For the ordinary guard-only kernel, a safe blocked singleton is already a counterexample to the prose classification.

A witnessed path to a bad endpoint refutes the continued-operation certificate constructively. Extracting such a path from the bare negation of the certificate is stronger. Fable’s detailed report acknowledges the classical direction. The consolidated §8.3 omits that qualification. There is a second constructive distinction between proving `G` and merely ruling out `¬G`. [Detailed qualification](../round1/03-fable-pillars.md) · [Consolidated classification](../SPINE-REVIEW.zh.md)

**Checked in scratch, zero axioms.** Even on the fixed clock `n → n+1`, a generic bad-endpoint extractor for decidable Boolean guards implies Markov’s principle:

```lean
∀ f : Nat → Bool, (¬¬ ∃ n, f n = true) → ∃ n, f n = true
```

Take `G n := f n = false`. Every natural is reachable from zero and every natural can step. Any extracted witness has to give an index where `f` is true. This identifies the logical price of the proposed wording. An exhaustively searchable finite model could pay it by search. [Checked reduction](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean)

The four entries also have different types. A **jump** is an edge in an explanation. A **breach** or **block** is a property of an endpoint. **Starvation** and **incompatible local moves** are possible explanations of a block in a specified implementation. A one-state process whose job has finished can be blocked with ample reserve and no other participant. A guard can refer to a diagonal representability condition if the modeler puts it there. The path theorem therefore supplies neither four exhaustive physical causes nor an impossibility of P4 contributing to a particular failure.

### (d) The six proposed joints

| Pair | Verdict from the source |
|---|---|
| **P1 × P2** | **Substantive.** The maximum jointly closed invariant, its exactness criterion, and `ReachLift` relate observation and dynamics on the same carrier. This is the strongest pair in §8. |
| **P1 × P3** | **A valid gluing characterization.** `patchForgetHorizon` retains `(claim, value)` and forgets the patch. For a fixed local family, closure of its graph predicate says that the patches agree on overlaps. Recovering a global section uses the existing gluing theorem, including locality, a chosen home patch for every claim, and coverage. The gloss “gluing failure is a fibre split” needs a family to exhibit. One patch that rejects every assignment has no global section and no family of local sections whose graph could split. [Checked Fable statement](../../../../history/design-archive/formal-spine-review/round1/lean/pillars-Glue.lean) · [Underlying gluing construction](../../../../formal/Dao/Core/Structure/ZiOperator.lean) |
| **P3 × P4** | **A valid reduction, with limited explanatory force.** `diagAtlas f` puts `v = f v` directly into one patch’s admissibility condition. The atlas has no dependence on `ψ` or `A`. The step `h a` is where self-application turns purported representation of the gap into a fixed point. Holonomy discharges the resulting contradiction. Thus the `same := Eq` gap has a one-patch encoding. No nontrivial transport cycle explains diagonalization, and the construction need not have invertible transport. The stronger joint to keep is `unfoldsStageNeedsMembers`: under `Moves`, symmetry and transitivity, continued retention of earlier gaps forces a finite list covering the carrier to have length at least the stage number. [One-patch reduction](../../../../history/design-archive/formal-spine-review/round1/lean/pillars-Glue.lean) · [Stage-size theorem](../../../../history/design-archive/formal-spine-review/round1/lean/pillars-Open.lean) |
| **P1 × P4** | **Some links exist. The advertised partition-refinement result is unfinished.** `minimalCausalQuotientUniversal` concerns passive evolution, specified interventions and an evaluation, given a realization of causal equivalence. It accepts no arbitrary starting window to refine. With constant evaluation and identical self-loop behavior on two states, the coarsest causal quotient can merge them even if an old window distinguishes them. Include the old observation in the evaluation to require its preservation. A refinement algorithm and its termination/correctness theorem are further work. [Actual universal property](../../../../formal/Dao/Core/Structure/CausalCompression.lean#L249) |
| **P2 × P3** | **Substantive in examples and budget laws.** For Fable’s `gluedProcess`, a step is defined as a common admissible assignment, so `gluedLiveIff` is mostly repackaging. The Möbius obstruction supplies actual content. Its pairwise premise allows a different pair of witnesses for each pair of patches. Global gluing needs one family working simultaneously. [Glued process and Möbius witness](../../../../history/design-archive/formal-spine-review/round1/lean/pillars-Glue.lean) |
| **P2 × P4** | **Conditional research direction.** Counting new representatives has a reserve consequence once a model charges for retaining them and specifies replenishment. Nothing in the bare unfolding charges a cost. The absence of such a general theorem is an open modeling question. |

I would remove the numerical headline **“five of six”**. The dossier has an exact characterization, a gluing equivalence, a reuse of the last line of two impossibility arguments, concrete countermodels, and an unproved refinement program. Listing those distinctions is more informative than counting them.

### (e) Fourteen atoms, four laws, three genera, four pillars

**Argued.** The four-law table groups the fourteen named entries as `4+4+4+2`. Fable’s three-genus table reallocates parts of 迭 and includes the two wings in the third genus. These are not literally partitions of one specified set until the treatment of the wings is fixed. Neither the typed signature and its interpretations nor a theorem of irreducibility is supplied by the counts. The pillar attribute classifies selected declarations editorially. [Four-law table](../../../../docs/ONTOLOGY-100.zh.md#L41) · [Three-genera account](../../../../docs/BREAKTHROUGH.zh.md#L53) · [Fable’s comparison](../round1/03-fable-pillars.md)

“No bijection” is false literally: two enumerated sets of four elements admit a bijection. The defensible statement is **“the documented uses do not induce a canonical, meaning-preserving bijection.”** 境 contributes to both window and gluing constructions, and 衡 supplies logical vocabulary throughout. A stronger impossibility claim would first have to specify what a correspondence must preserve.

### The coordinator’s doubt about `persistencePipeline`

**Argued.** The doubt is justified. For a fixed process, the global premises “the floor is invariant” and “every floor state can step” together are equivalent to “every floor state belongs to the kernel of floor-and-can-step”. The converse reads off enabledness at the zero-length path and floor preservation after a one-step path. The micro half of `persistencePipeline` is this certificate packaged for reuse. Its macro half transfers the certificate through an exact projection. Neither budgets nor a gluing problem occurs in the theorem’s type. [Pipeline](../../../../history/design-archive/formal-spine-review/round1/lean/pillars-Pipeline.lean)

Two asserted independence witnesses also need repair. `brokenPillarTwoSafeDeadlock` reaches a **floor-satisfying** blocked state. It therefore violates `hLive` and cannot isolate failure of `hInv`. And “there is no exact macro process” does not refute a conjunct about a *given* `Qp`. Clean removals exist. To drop `hInv`, use the identity projection of a live process with a good-to-bad edge and a bad self-loop. To drop `hLive`, use the identity projection of a guarded deadlock. To drop `hExact`, take a guarded micro self-loop and a macro deadlock. These show that deleting a premise can invalidate the implication. Labelled exactness can still be stronger than necessary for a particular guard. [Fable’s independence table](../round1/03-fable-pillars.md)

**Checked in scratch, zero axioms.** I built a positive instance rather than leaving this as a demand for a better example. Two sites hold natural-number reserves. They must agree on a transfer direction and proposed balances. One site donates exactly one unit and the other receives it. I proved:

- Positive pooled reserve **constructs** a global section by choosing a nonempty donor. At `(0,0)` each site could individually receive, but their proposals cannot agree.
- The two local balance equations imply conservation of the sum. The observation retains that sum and the parity of the left reserve. It genuinely merges states, and every macro step flips the visible parity.
- Every macro step lifts and every physical step projects. Applying Fable’s actual pipeline proof now yields continued-operation kernels on both carriers.

This is one working two-site mechanism. The local conservation law, the construction of a compatible move, and the exact projection each do distinct work. I would publish the pipeline as a lemma and this kind of application as the result. It does not establish the corresponding claim for arbitrary `CoupledZiWeb`s. [Atlas and compatible move](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean) · [Conservation](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean) · [Exact projection and pipeline application](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean)

## 2. M13 in Lean

**Checked in scratch.** The per-action KL bound, the Wald corollary, and the replacement theorem using the repository’s actual attention score and softmax functions all passed. Their axiom lists are the ordinary Analysis list `[propext, Classical.choice, Quot.sound]`. No missing KL or Mathlib lemma remains. `Synthesis.logSumIneq` was sufficient. I used weight equations so the probability result can live in `Synthesis` without importing the rational-slice module for its mixture constructor. [Complete proofs](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean) · [Existing log-sum inequality](../../../../formal/Dao/Analysis/Decision/SequentialDetection.lean)

The following are the checked interfaces, written using the scratch declarations.

```lean
def Mixed {Ω : Type*} [Fintype Ω] (w : ℝ) (B Q P : FinDist Ω) : Prop :=
  ∀ o, P.w o = (1 - w) * B.w o + w * Q.w o

example {Ω : Type*} [Fintype Ω] {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {B Q₁ Q₀ P₁ P₀ : FinDist Ω}
    (h₁ : Mixed w B Q₁ P₁) (h₀ : Mixed w B Q₀ P₀)
    (hQ : AbsCont Q₁ Q₀) :
    klDiv P₁ P₀ ≤ w * klDiv Q₁ Q₀ :=
  mixedKl hw hw1 h₁ h₀ hQ
```

At each observation, apply log-sum to two terms indexed by `Bool`: the common background mass and the signal mass. The background log difference vanishes. On positive signal support the two `log w` terms cancel. At zero numerator mass the entire contribution is zero. Summing gives the bound. The hypothesis `Q₁ ≪ Q₀` matters for this library: on opposite point masses its totalized real `klDiv` is zero, while adding a common full-support background with `0 < w < 1` produces distinct, mutually supported mixtures with positive KL. [Per-observation proof](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean)

```lean
example {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (B Q₁ Q₀ P₁ P₀ : Act → FinDist Obs)
    (h₁ : ∀ a, Mixed w (B a) (Q₁ a) (P₁ a))
    (h₀ : ∀ a, Mixed w (B a) (Q₀ a) (P₀ a))
    (hQ : ActionAbsCont Q₁ Q₀)
    (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hD : 0 < maxActionKl Q₁ Q₀) :
    binaryKl (1 - βBar) αBar / (w * maxActionKl Q₁ Q₀)
      ≤ expectedStop P₁ test [] T :=
  mixedWald hw hw1 B Q₁ Q₀ P₁ P₀ h₁ h₀ hQ test T hα hβ hsum hD
```

This discharges both hypotheses of the library’s Wald theorem that concern the **observed** channels. Absolute continuity passes to the mixtures. Positive maximum pure-signal KL implies positive maximum mixed KL: if all the mixtures agreed, cancellation of their common background and positive `w` would give equality of all the pure-signal laws. The per-action bound then bounds their maximum. The stopping time remains the library’s **horizon-truncated** expectation under `P₁`. [Checked Wald corollary](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean) · [Library theorem](../../../../formal/Dao/Analysis/Decision/SequentialDetection.lean)

**The single theorem I would put in `Mechanistic`** is stronger than substituting the old \(O(1/N)\) weight bound. For these scores the reciprocal weight is exactly \(1+N\exp(s_B-s_H)\). This gives one statement for crowding and the reserved single-slot case:

```lean
example (N : ℕ) (sH sB : ℝ)
    {Act Obs : Type} [Fintype Act] [Nonempty Act] [Fintype Obs]
    (B Q₁ Q₀ P₁ P₀ : Act → FinDist Obs)
    (h₁ : ∀ a, Mixed (softmaxWeight (attentionCommonsScores N sH sB) 0)
      (B a) (Q₁ a) (P₁ a))
    (h₀ : ∀ a, Mixed (softmaxWeight (attentionCommonsScores N sH sB) 0)
      (B a) (Q₀ a) (P₀ a))
    (hQ : ActionAbsCont Q₁ Q₀)
    (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hD : 0 < maxActionKl Q₁ Q₀) :
    (1 + (N : ℝ) * Real.exp (sB - sH)) *
        (binaryKl (1 - βBar) αBar / maxActionKl Q₁ Q₀)
      ≤ expectedStop P₁ test [] T :=
  attentionMixtureWald N sH sB B Q₁ Q₀ P₁ P₀ h₁ h₀ hQ test T hα hβ hsum hD
```

`N = 0` gives weight one and the undiluted Wald bound. For fixed scores, signal laws and informative error targets, the lower bound grows linearly with the distractor count. The substantive modeling premise is `Mixed`: the slot weight must actually govern the observation law presented to the detector. A deterministic attention-weighted vector alone does not establish that premise. The theorem gives a lower bound for tests achieving the targets. It supplies no upper bound on reserved-channel latency and no claim that either test exists at a given horizon. The graph air-gap theorem and Ville’s inequality can stand on their own. [Exact weight identity and replacement](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean) · [Current conjunction](../../../../formal/Dao/Alignment/Bridges/Mechanistic.lean#L400)

## 3. Is the centre new?

**My judgment is no for the four mathematical principles, and yes for their role in repairing this library.** I am confident about the following correspondences. I have not established priority for the exact constructive Lean formulations.

| Dao statement | Closest established result | What Dao contributes |
|---|---|---|
| **One operator at two relations** | In relational dynamic logic, safety under zero or more `R` steps is `[R*]G`, equivalently the greatest solution of `X = G ∧ [R]X`. On an indistinguishability equivalence, this reduces to the usual knowledge box. In rough-set terminology it is Pawlak’s lower approximation. For a group of agents, common knowledge uses reachability under the union of their epistemic relations. `JointKernel` has that same closure construction with a **directed temporal relation** as one of its inputs. [Dynamic logic semantics](https://plato.stanford.edu/entries/logic-dynamic/) · [Halpern and Moses on common knowledge](https://www.cs.cornell.edu/home/halpern/papers/common_knowledge.pdf) · [Pawlak on lower approximation](https://bcpw.bg.pw.edu.pl/Content/1724/Pawlak_IJMMS_1984.pdf) | A precise choice between an observable one-time safety judgment and an observable inductive certificate, using existing Dao objects. Interpreted systems can use an agent’s local history as its state of information. A memoryless `q` models that only when the chosen carrier contains the relevant history. |
| **`ReachLift`** | Treat \(R^*\) as the transition relation. Stability of a partition means related states can match a transition into each reachable block. Classically this is closure of the partition-definable predicates under `EF`, equivalently its dual `AG`. Ranzato and Tapparo explicitly study strong preservation for the language generated by propositional operations and **reachability `EF`**, including the coarsest preserving refinement. This is the closest prior result I found. [Ranzato and Tapparo, §5.3](https://www.math.unipd.it/~ranzato/papers/tacas05.pdf) · [Strong preservation and completeness](https://arxiv.org/abs/cs/0401016) | An economical constructive converse on arbitrary carriers. The positive witness guard is the observed reachable image of one state. It avoids taking complements or enumerating blocks. The live-kernel version in §1 distinguishes which fibres actually require comparison. |
| **M4** | Form the reachability preorders of source and target. Closed-under-step predicates are upper sets. Inverse image preserves every upper set iff the map is monotone, equivalently continuous for the Alexandrov upper-set topologies. Requiring monotonicity on generating source edges suffices. The separating upper set is the principal future of the source image. [Alexandrov continuity and monotonicity](https://www.uni-muenster.de/FB10/mjm/vol_2/mjm_vol_2_10.pdf#page=13) | The exact correction to the project’s single-step iff, with a two-line proof against its predicate encoding of `relClosure` and a constructive identification with `Reach`. |
| **M5** | The local hypothesis is the labelled forth-and-back condition for a functional bisimulation, also called a bounded morphism of modal frames. Such a map preserves modal truth for pulled-back valuations. Finite-trace lifting gives this particular safety result. Surjectivity onto unused coarse states is unnecessary for truth at `q s`. [Bounded-morphism invariance, Proposition 2.7](https://gki.informatik.uni-freiburg.de/teaching/ss15/ml/script.pdf) | A short transport theorem for the repository’s precise `Process`, `Trace` and `ViabilityKernel`, and a test that exposed the missing enabledness premise in the macro-unit construction. |

Three adjacent theories help locate the boundary more precisely.

- **Strong lumpability** is the stochastic analogue at one step. Kemeny–Snell requires the **total transition probability** into each block to agree for every source in a block. M5 compares sets of possible labelled successors. Two rows assigning probabilities \(1/4,3/4\) and \(3/4,1/4\) to the same two blocks can pass the relational test and fail lumpability. `ReachLift` forgets even the single-step timing. [Kemeny and Snell, Theorem 6.3.2](https://math.pku.edu.cn/teachers/yaoy/Fall2011/Kemeny-Snell_Chapter6.3-4.pdf#page=2)
- **Observational determinism and opacity** have different quantifiers. Observational determinism constrains low-observation traces across executions. Current-state opacity asks whether every secret-reaching execution has an observationally indistinguishable nonsecret alternative. On an admitted observation-history fibre, the latter resembles the absence of positive knowledge of the secret. A single split is only one ambiguous observation, and equality of reachable endpoint sets does not establish either trace property. [Zdancewic and Myers](https://www.cis.upenn.edu/~stevez/papers/ZM03.pdf) · [Current-state opacity, Definition 1](https://link.springer.com/article/10.1007/s10626-026-00444-x)
- **Supervisory control under partial observation** gives a close structural comparison for `JointKernel`. For a prefix-closed plant language, normality saturates a sublanguage under observation inside the plant. Controllability adds closure under uncontrollable extensions. There are supremal normal and controllable sublanguages. Ordinary supervisory observability instead concerns consistent enable/disable decisions and need not be preserved under union. Dao’s joint invariant uses state fibres and treats every given step universally. I would claim an analogy to supremal normal/controllable behavior. An identification would require a history carrier, controllable-event semantics, and the appropriate marked-language or nonblocking conditions. [Cai, Zhang and Wonham](https://www.caikai.org/publication/CaiZhangWonham_15TAC.pdf)

## 4. The path and the decisions

**Start phase 0 and replace the bulk additive phase 1 with changes that each retire an old proof or correct an existing claim.** There is no reason for M13, integer rigidity, the observation kernel and the atlas work to wait for one package of new names.

1. **The smallest first landing is a net subtraction today.** Keep the exact name, statement and attributes of `Composition.concurrentDrainBreachesFloor`. Replace the hand proof of its breach clause with the already imported `Arithmetic.positiveFloor`. I checked the entire replacement with zero axioms. It removes the subtraction case split, cancellation and reassociation, introduces no declaration, and preserves the port target. The new proof body is:
   
   ```lean
   ⟨ReservePool.singleStepPreservesFloor hSingle₁,
    ReservePool.singleStepPreservesFloor hSingle₂,
    Nat.lt_of_not_ge (fun safe =>
      (Nat.not_le_of_lt hConcExceeds) ((positiveFloor hFloorPos).mp safe))⟩
   ```
   
   This is also the right answer to the older suggestion that a breach should follow by contraposing a lower retention law. The existing exact Nat floor equivalence supplies the argument directly. [Current proof](../../../../formal/Dao/Core/Structure/OrderAndCycles.lean) · [Existing equivalence](../../../../formal/Dao/Core/Kernel/Arithmetic.lean#L127) · [Checked replacement](../../../../history/design-archive/formal-spine-review/round2/lean/codex-M13.lean)

2. **Land the centre with a reader and a counterexample.** Put the relation-kernel facts beside `BestSound` and `kernelIffGfp`. Land joint maximality and `ReachLift` with the four-state counterexample separating pointwise knowledge from invariant certification. Put the live-kernel iff next to them. Reprove an existing consumer in the same change before adding another synonym. For M3, distinguish positive fibre agreement from mere negation of an exhibited split, and a `Prop` decoder from a computable Boolean monitor. The current `noSplitGivesExactPrefixCert` assumes the former and returns the former kind of decoder. [Actual prefix converse](../../../../history/design-archive/formal-spine-review/round1/lean/arch-MotherA.lean)

3. **Separate the mechanism demonstration from file reorganization.** Land pooled safety, enabled-action descent, and one positive composition example before elevating the macro claim. M13 can proceed independently: put `mixedKl` and `mixedWald` in Analysis and the softmax application in Alignment. Give the existing conjunction its compatibility role. The proposed count of seventeen Core modules can wait until the call sites show which boundaries earn their keep.

4. **Use the first Wen correspondence to test the architecture proposal.** §8.9’s stable-target list is valuable. Its proposed relationship between its first two targets needs a correction: `agreeRefutesClosedCert` accepts an arbitrary relation `Agree`. `readsOffIffFibers` concerns equality fibres of a function. The fibre-specialized obstruction connects them. The general directed-relation theorem is wider. Record the specializer explicitly. Likewise, a proof-term check that finds a mother application is evidence of use. It cannot certify mathematical specialization or premise minimality: an identity lemma can disguise a passed-through premise, and dependent premises cannot always be deleted from a telescope independently. Keep those checks advisory. [General relation theorem](../../../../formal/Dao/Core/Kernel/Observation.lean#L258) · [Fibre theorem](../../../../formal/Dao/Core/Kernel/Observation.lean#L331) · [New §8.9](../SPINE-REVIEW.zh.md)

**The message to the port session is still right in direction.** I would shorten the queue and add the correspondence correction. The active registry still records the integer third clause as missing and separately records all seven codebook clauses. This is the message I would send:

> 保留已有证明和分句入口。整数残差分支解除对旧下界的等待，等 Lean 的“严格预算下整叠为平移，逐层零锚则为恒等”；两条 Nat 分支照用。稳定母律的对应桥现在可做。第一条对 `agreeRefutesClosedCert`，接 `readsOffIffFibers` 时显式给出 `Agree = ker q` 的特化。M3、M4、M5 按各自落库进度取，不等搬文件。双钟保留同一对象的对照。新增联合核、两点转移实例和 M13 暂不扩成移植清单。

**On Ren’s four decisions:** I would publish the conditional atlas and call the relational invariant its best-established centre. I would keep universal safety, nonblocking continuation and strategy-dependent recovery as separately named notions, with the public choice of “存续” made explicit. I would leave salience with the audience and purpose recorded in the situation of use. For the fourth decision, I recommend authorizing phase 0 and the first subtractive landing now, then taking the later changes independently. The evidence supports that sequence without committing Ren to a new four-part ontology or a directory count.

