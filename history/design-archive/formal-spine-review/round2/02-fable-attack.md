# Round 2, adversary: section 8 held to the review's own sieve

2026-12-11. Read-only on the repository. Nothing in `theories` was edited, no build or test was run.

**Read.** The dossier whole, including §8.9 (added in `a17a6cf2a2` after §8.1–8.8 were archived); the three
round-one memos whole; all eight files in `round1/lean/`; `Core/Persistence.lean` §1, `Core/Observation.lean`
§1–§3, `Core/Unfolding.lean` (projection, `Reach`), the atlas and holonomy block of `Core/ScaleUnit.lean`,
the diagonal block of `Core/Openness.lean`, `LipBound`/`residualStackUniformFloor` in `Core/Arithmetic.lean`;
`ONE-WEN.zh.md` (v2) whole; `AGENTS.md`; the anchor registry (`wen/spec/lean_anchor_registry.json`) by script.

**Status words.** *checked* = compiled in a scratch file of mine against the built `Dao.Core` (three files,
listed in §9, each green; axioms reported there). *argued* = reasoned here. *counted* = by `grep` or a script
over the tree as it stands. Literature is cited **from memory**; nothing was looked up in this session, so
every attribution in §2.4 should be confirmed before a document repeats it.

Sieve letters, as the brief set them: **(a)** an existing lemma under a new name or instantiated with nothing
discharged; **(b)** a definitional unfolding; **(c)** conclusion in the premises; **(d)** a real theorem.
I add **(d−)**: real, but a few lines and standard.

---

## 0. Verdict in brief

1. **Of the statements §8.2 leads with, one is a theorem about how the two relations interact, and it is a
   textbook one.** `reachLiftIffReadableKernelsClosed` (U2) is (d−). The other headline statements are (a),
   (b) or (c). Beside them stand some small true lemmas, also (d−): `kernelIffReach`, `closureStepIffReach`,
   the `FiberLift` lemmas, `exactObservedIff`, `webBasinDescends`; one (d) that the dossier mentions only in
   passing, `noUnfoldsOnListedCarrier`; and the witnesses, which are the best of the round. `Kernel`
   is `BestSound` by `rfl` (checked). `m4` is a permutation of binders (checked: each side unfolds by `rfl` to
   the same formula up to binder order). `exactReadableCertIff` holds with any predicate in place of the
   kernel (checked). `gapUnsaidViaHolonomy` is a pun: the holonomy theorem applied to the one-patch atlas is
   the identity function on `Moves Eq f` (checked). `globalSectionIffFlatStaticXiang` is the library's
   `globalIffPairwiseAgree` after a re-encoding that is itself an iff (checked). The first conclusion of
   `persistencePipeline` is its own two premises repackaged: they are *equivalent* to a `ViabilityCert` for it
   (checked).
2. **"One operator, two relations" is the library's existing design, not a finding.** `Persistence.lean`
   lines 127–185 already define `BestSound` and prove `kernelIffGfp` through the same `guardBoxOp`. What the
   unity statement lacks is the thing that has content: the two boxes can be combined in two ways, the union
   kernel `[(step ∪ ker q)*]G` and the composite `K □* G`, they differ, and the two commutation conditions
   between the relations say exactly when they agree. Round one found one of the two conditions (U2) and
   took the union kernel for "the best certificate through a window". **It is not**: in a four-state model
   the reader knows from the present reading that the guard holds for ever, and the joint kernel rejects the
   state (checked). The mirror theorem is checked here (§2.3).
3. **The classification is `Iff.rfl`** in its positive form (checked), and **its stated `iff` is not a
   zero-axiom theorem**: "no certificate ⇒ a path to a breach", asked of every triple, implies double-negation
   elimination (checked). "Three pillars, four causes; P4 is not among them" describes which relations were
   put into the union and which guard was chosen.
4. **Both proposed checks fail in both directions** (checked, with round one's own meta code). Staples and
   renames pass; round one's showcase instance is reported as an alias; a legitimate "is a certificate and is
   the largest" conjunction is reported as a staple; `persistencePipeline` passes the conjunction criterion.
5. **The path adds about fifty declarations and a dozen parallel primitives before it removes one**, and
   Phase 2 subtracts no declaration, no statement and no name. It contradicts principle 4 in five places.
   Ninety per cent of the theorems are not anchored (168 of 1,769, counted); the additive-first protocol is
   needed only for those 168.
6. **The two drafts agree that 境 is not reified, and disagree on who owns the unit.** §8.4 and §8.9 build
   the instruments of 懂 on the Lean side; ONE-WEN v2 makes the Wen library the single source and Lean a
   third party. §8.9 also contains one false sentence about the first two bridge targets.
7. **Section 8 silently drops most of §3.** Rank 1–3 names wider than statements, the staples other than
   `ziComposeEmergesMacroZi`, seven of thirteen rows of parallel primitives, and the Lean-side docstrings of
   §3.1 have no phase. The papers directory, which carries the necessity claim in a title, is outside the
   review altogether.

What is solid is listed in §8. It is a good deal, and it is mostly corrections, counterexamples and one
tool, not mother laws.

---

## 1. Every round-one statement through the sieve

"Existing" means a declaration in `formal/Dao` today. Line numbers are in `Core/Persistence.lean` unless said.

### 1.1 K0, the faces of `Kernel`

| statement | class | why |
|---|---|---|
| `def Kernel R G := Gfp (guardBoxOp R G)` | (a) | It is `BestSound R G` (line 150), for an arbitrary relation already. `Kernel R G = BestSound R G := rfl`, **checked** (`kernelIsBestSound`). |
| `kernelIffCert` | (b) | `Gfp` unfolds to `∃ K, PostFixed … K ∧ K s`; the rest is existing `postFixedGuardBoxOpIff` (line 135). Existing `gfpStepViabilityIffCert` (185) is this at `stepRel P`; existing `soundForIffPostFixed` (144) is this at an arbitrary relation, under the name `SoundFor`. |
| `kernelIffReach` | (d−) | Generalises existing `gfpStepViability` (174) from `stepRel P` to any `R`. The forward half is the definition of `relClosure` (216: "in every closed predicate that holds `x`"); the backward half uses `relClosureRefl/Step/Trans`. |
| `kernelKerIffFibre` | (d−) | The case "`R` is an equivalence" of "for a preorder the kernel is one `Box`". Proved twice in round one (`interiorIffBestSound` in `pillars-Joint.lean`). |
| `kernelUnionIffCert` | (b) | `kernelIffCert` plus "closed under `R₁ ∨ R₂` iff closed under each". This is the statement offered as "two relations at once". It is a statement about one relation, the union. |
| `kernelExactIffReadsOff` | (a) | existing `readsOffIffFibers` and the previous line. |
| `viabilityKernelIsKernel` | (a) | `kernelIffGfp`; its docstring says so. |
| `reachIffRelClosure` = `closureStepIffReach` | (d−) | Real: the impredicative closure of the step relation is finite reachability. Proved twice in round one. Its content is the induction already inside `postFixedTracePreserved` (165). |

So K0 adds: one generalisation (`kernelIffReach`), one bridge between two of the library's five
reachabilities, and a sixth name for `Gfp (guardBoxOp · ·)` beside `ViabilityKernel`, `BestSound`,
`Zi.ViableBasin`, `SoundFor` and the raw form (used in 13 other modules, 48 lines, counted). `BestSound` and
`SoundFor` are used by no other Lean file (counted).

### 1.2 U1, the joint kernel

| statement | class | why |
|---|---|---|
| `JointKernel P q G := ViabilityKernel (withJumps P q) G` | definition | The union kernel again, with the union encoded as an alphabet `Option A`. Same object as `Kernel (R₁ ∨ R₂)`; round one has it twice. |
| `jointKernelCert`, `jointKernelLargest` | (a) | `kernelCert` and `ViabilityCert.kernel` at `withJumps`, one application each and a case split on `Option`. The pillars memo says so ("everything is `kernelCert` and `ViabilityCert.kernel` applied to `withJumps`"); the dossier does not. |
| `jointKernelSubKernel`, `jointKernelExactIff`, `splitLeavesLiveStateUncertified` | (d−) | Order facts about a greatest fixed point of a conjunction of two operators. |
| `exactReadableCertIff` | (a) | **Checked** (`readableIffClosed`, `exactReadableCertIff'`): `(∃ c, ∀ s, c (q s) ↔ T s) ↔ Closed (ker q) T` for every `T`, by `readsOffIffFibers`; the kernel enters only as the value of `T`. It is M1 at a constant, and nothing about `ViabilityKernel` is used. |

What the joint kernel buys, beyond its definition:

- **It is the invariance kernel of one relation on the quotient.** **Checked** (`jointKernelIffAbstract`,
  no axioms):
  ```lean
  JointKernel P q G s ↔
    ViabilityKernel (absProcess P q) (fun k => ∀ u, q u = k → G u) (q s)
  -- absProcess P q : Process Q A,  step k a k' := ∃ s t, q s = k ∧ P.step s a t ∧ q t = k'
  ```
  `absProcess` is Codex's `observedProcess`, and both are the labelled form of the library's
  `Observation.quotRel` (line 373 there). So U1 is "check the invariant on the observed system, with the
  guard read as 'every state of this reading satisfies `G`'". That is the standard sound abstraction of a
  transition system (§2.4), and it shows the joint kernel does not need two relations to be stated.
- **It is not the library's best sound certificate of persistence.** See §2.2.

### 1.3 U2

`reachLiftIffReadableKernelsClosed` is **(d−)**: a true iff between a first-order condition on the two
relations and a statement quantified over all readable guards. Its proof is the representability step
"`(∀ g, A ⊆ g → B ⊆ g) ↔ B ⊆ A`" with `g :=` "is the reading of something reachable from `s`". The same step
proves `kernelPullbackIff`, `kernelPushforwardIff`, `pathSimIffClosedTransfer`, and my `knowsAlwaysIsJointIff`.

Two limits on how the dossier tells it:

- "这是'有损观察何时真的致盲'的精确答案" is wider than the statement. The condition is exact for the
  sentence "*no* readable guard has a split kernel". For one guard it is sufficient only (`G := fun _ => True`
  has a readable kernel under every process and window). For one guard the exact condition is
  `Closed (ker q) (ViabilityKernel P G)`, which is the definition of "not blind" and not a trigger.
- It is one of two commutation conditions, and the dossier presents it as the one. §2.3.

`kernelClosedOfFiberLift`, `reachLiftOfFiberLift`, `fiberLiftTrace`, `liveKernelLongTraces` are (d−): small
inductions, true, standard. `liveClosedOfFiberLift`, `fiberLiftOfExact`, `blockedInGuardIsViable`,
`kernelAntitoneStep` are immediate.

### 1.4 K2: M4, M5 and the two kernel-transfer iffs

| statement | class | why |
|---|---|---|
| `m4` = `lawTransferIffPathSim` | (b) | **Checked** (`m4LhsUnfold`, `m4RhsUnfold`): the left side is `∀ p, Closed R p → ∀ x, p (q x) → ∀ y, T x y → p (q y)` by `rfl`; the right side is `∀ x y, T x y → ∀ p, Closed R p → p (q x) → p (q y)` by `rfl`. The proof terms are the two permutations. §8.1 item 2 records as a convergence that two thinkers each proved it. |
| `kernelPullbackIff`, `kernelPushforwardIff`, `kernelTransferIffPathSim`, `pathSimIffClosedTransfer` | (b) with one representability step | Both sides are stated at the level of `Reach`, and `ViabilityKernel` is *defined* by `Reach`. The content of "preserve gives one half, lift gives the other" is the passage from one-step conditions to `Reach`, and that is existing `Reach.map` and `Reach.lift` (`Unfolding.lean` 392, 397). |
| `m5` = `kernelDescends` = `kernelOfExactProjection` | (a) | Existing `localExactIffTraceExact` and the definition of `ViabilityKernel`. It joins the existing family `enabledProjectionIff`, `feasibleProjectionIff`, `traceFaithfulIff` (same premises, `Unfolding.lean` 278–313). Proved three times in round one. |
| `exactObservedIff` | (d−) | "The quotient by `ker q` is exact iff `ker q` is a bisimulation." Textbook. |
| `webBasinDescends` | (d−) | A sub-law in the review's own sense: it *constructs* `m5`'s premise from `hNext` and `hAllow`. |
| `readoutIsolatedTransfers` | (a) | Its value is as a finding: `writeIsolatedShuTransfersLaw` carries `emb` and a retraction it does not need. |

Where the content of M4 is: in `closureStepIffReach`, and only when both relations are step relations of
processes. For a general relation `Core` has no positive path notion to compare `relClosure` with
(`WriteReach` and `EdgeReach` are positive-length and separate), so "the exact word is *reachable*" is a
statement about processes.

### 1.5 M3

`m3Split` is existing `soundPrefixMonitorPassesBad` with `TailProp := D ∧ Safe` and `¬ Safe b` carried to the
conclusion. `m3` is `m3Split` at the explicit pair `(const a, late a b T)`; the admitted class enters as the
premise `extend : ∀ T, D (late a b T)`, which is the conclusion's `D x` conjunct. That is honest, and it is
the point: the memo's own heading is "M3 is K1 plus one instance — and the instance is the content". Class:
(a) plus a witness. `noSplitGivesExactPrefixCert` is `readsOffOnIffFibers.mpr`.

One overstatement in the dossier: "它恰好在'被容许的轨迹类对每个 T 都有前缀分裂'之处成立". The two halves
are about different objects. With a split, every sound **`Bool`** monitor passes a violator. Without one, an
exact **`Prop`**-valued classifier exists (`fiberDecode`, an `∃`). An exact `Prop` classifier is not a monitor
one can run. The boundary is exact for `Prop`-valued certificates; for `Bool` monitors the converse needs the
tail property to be decidable from the prefix (argued).

### 1.6 The rest of §8.2

| statement | class | why |
|---|---|---|
| `readsOffOnIffFibers` | (a)/(d−) | The two halves exist with a domain `D`: `judgeAlikeOn` and `realizedJudgeExact` (`Observation.lean` 219, 235). New is the plain `Prop`-valued iff. Useful: it is the form the fishery needs. |
| `factorsThroughSectionIff` | (d−) | The indexed form of existing `realizedQuotientExistsIff`; same five-line proof. |
| `comparison`, `comparisonAbsorbing` | (d−) | Induction on `n`. `compose` is one more iteration operator beside `iterMap` and the two `iterStep`s. No hand proof was re-derived from it, so "it closes the five hand proofs" is argued. |
| `floorInvariantByDual` | (a) | Its docstring: "Nothing new is proved." Correct. One caution: the closure is for the step relation of a *second* `DiscreteDissipative` record, over `dualScale M`, whose `hRet` is the lower retention inequality. No existing system has that field; `Zi` supplies it as the hypothesis `ZiRetentive`. "Only a definition away" is true of the proof, not of the data. |
| `openUnfoldingNoBoundedRank` | (c)-leaning | The premise `hDetect` ("a rank plateau means the next stage says nothing new") is the only link between rank and unfolding, and with it the proof is a three-step syllogism. The real statement in that file is `noUnfoldsOnListedCarrier` (stage `n` needs `n` distinct members; pigeonhole), which is (d). It uses `omega` today. |
| `globalSectionIffFlatStaticXiang` | (a) | **Checked** (`flatClosedIffPairwise`): `StaticXiang (patchForgetHorizon A) (FlatSectionPred σ) ↔ PairwiseOverlapAgree A σ`. So the theorem is existing `HorizonAtlas.globalIffPairwiseAgree` with one side rewritten. Its ⇐ half has the same proof body as existing `twistedAtlasRefutesFlatStaticXiang` (`ScaleUnit.lean` 889). No P1 theorem is applied; "closed on the fibres of the window that forgets the patch" is the definition of "agree on overlaps". |
| `gapUnsaidViaHolonomy` | pun | **Checked**: `GlobalSection (diagAtlas f) ↔ ∃ b, b = f b` by unfolding (`diagGlobalIffFixed`), and `twistHolonomyRefutesGlobalSection (diagTwist f moves)` has type `Moves Eq f` (`holonomyOnDiagIsIdentity`): on this atlas the holonomy theorem returns its own hypothesis. Lawvere's content is the diagonal that produces the fixed point `ψ a a`; holonomy's content is composing transports round a loop. Neither is used for the other. The existing proof of `gapUnsaid` is one line, `fun ⟨a, h⟩ => moves (ψ a a) (h a)`; the new one routes that line through an atlas. The pillars memo says "I do not want to oversell"; §8.3 lists it among five "true theorems with premises". |
| `gluedLiveIff`, `gluedLiveKernelIff` | (b) | `gluedProcess` *defines* a step as a global section of the atlas at the state, so "can step ⇔ a global section exists" holds by unfolding. The memo objects that `toMacroZi` writes `GlobalSection` into the guard; here it is written into the step and read back. That is a better modelling choice and not a theorem. |
| `mobiusWebSafeDeadlock` | witness | The atlas is constant (`fun _ => mobiusAtlas`), so the step relation does not depend on the state. It is the static Möbius obstruction read as a process that never moves. |
| `brokenPillarTwoSafeDeadlock`, `gatedSeparate`, `gatedStillComposes` | witnesses | Real, and among the most useful things in the round. |
| `persistencePipeline` | (c) then (a) | §1.7. |

### 1.7 `persistencePipeline`

**Checked** (`pipelinePremisesAreTheCert`):

```lean
((∀ s a t, P.step s a t → floor (q s) → floor (q t)) ∧ (∀ s, floor (q s) → ∃ a t, P.step s a t)) ↔
  ViabilityCert P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) (fun x => floor (q x))
```

So `hInv ∧ hLive` *is* a viability certificate for the first conclusion, with `K := floor ∘ q`, and the first
conjunct is `ViabilityCert.kernel` applied to it. The second conjunct is `liveKernelDescends` applied to the
first. Nothing in the types mentions a budget or a gluing; "P2" and "P3" are labels in comments, the same
defect §3.2 records for `threeRazorDissipativeSeparation`. The "countermodel for P1" in the pillars memo is
not a countermodel: with `hExact` dropped `Qp` is unconstrained, so the second conjunct fails for the trivial
reason that it speaks of an arbitrary process.

§8.5 item 1 has the right instinct and the right repair. I would add one condition to it: after `hInv` is
derived from pooling and `hLive` from gluing, the result is a chain of three sufficient conditions. By the
dossier's own conjunction rule it earns the word "synthesis" only if one *atomic* conclusion has a
countermodel for each of the three (§4.3).

### 1.8 The "six joints"

§8.3 says five of six pairwise joints are true theorems with premises. Read through the table above:

- P1×P2: U1 is definitions and (a); U2 is (d−); K2 is (a) and (b).
- P1×P3: an existing theorem and a re-encoding.
- P3×P4: a pun, and a counting fact (Lawvere plus pigeonhole) that is filed under P3 because
  `BoundedRankChain` lives in `Composition.lean`.
- P1×P4: existing `minimalCausalQuotientUniversal`, argued to be the limit of "split, refine"; the memo's own
  §11 item 6 says this was not checked for a general `Process`.
- P2×P3: existing pooling, and a deadlock that holds by the definition of `gluedProcess`.

Honest count: one small new interaction theorem (U2), one textbook transfer corollary (M5), and four
re-labellings of what the library has.

---

## 2. "One operator, two relations"

### 2.1 What the unity is

Both safety notions are `νX. G ∧ □_R X` for a normal box. That is the observation, and the library made it
before round one: `BestSound` is defined as `Gfp (guardBoxOp Agree T)` and `kernelIffGfp` puts
`ViabilityKernel` in the same form, forty lines apart, and the docstring of `closedIffProcessInvariant` says
"stepwise process invariance is exact modal closure under `stepRel P`". The architecture memo says it
plainly ("the library proves this and never uses it"). The dossier's §8.5 calls it the most important result
of the round. It is a correct reading of sixty lines of `Persistence.lean`.

A unity has content when a theorem needs both relations and says something neither says alone. Such
theorems are about how the two boxes **interact**. There are two ways to combine them, and round one took
one without noticing the other.

### 2.2 Three kernels, and which is "the best certificate through a window"

Write `□*` for the box of `Reach P` and `K` for the box of `ker q`.

- `□* G` = `ViabilityKernel P G`: the state persists.
- `K □* G` = `BestSound (ker q) (ViabilityKernel P G)`: every state with this reading persists. (The
  identification of "every fibre-mate satisfies `T`" with `BestSound (ker q) T` is round one's
  `interiorIffBestSound`, checked there.) By the library's own definition (`SoundFor`, `bestSoundFor`,
  `SoundFor.withinBest`) this is **the best sound certificate, readable through `q`, for the property
  "persists"**. I call it `KnowsAlways`.
- `[(step ∪ ker q)*] G` = `JointKernel P q G`: the largest subset of `G` closed under steps and under fibres.

`JointKernel ⊆ KnowsAlways ⊆ ViabilityKernel` always (**checked**: `jointSubKnowsAlways`,
`knowsAlwaysSoundReadable`). The second inclusion is an equality iff the kernel is closed on fibres (the
definition). The first is strict in general. **Checked** (`unionKernelIsNotBestCertificate`, no axioms):

> States `x, m1, m2, bad`; readings `0, 1, 1, 2`; steps `x → m1`, `m1 → m1`, `m2 → bad`; guard "not `bad`".
> `KnowsAlways` holds at `x` (it is alone in its fibre and it persists). `JointKernel` fails at `x`
> (step to `m1`, jump to `m2`, step to `bad`).

So at `x` a reader of `q` can issue a sound certificate of persistence, `fun o => o = 0`, and the joint
kernel rejects `x`. The dossier's gloss of U1, "透过一扇窗能签发的最好的存续证书", is false of the union
kernel in the library's own sense of "best sound". So is the architecture memo's sentence "a system is blind
to its own danger at `s` exactly when `s` is in `Kernel step G` and not in `Kernel (step ∨ ker q) G`": at `x`
no state the reader confuses with `x` is in danger.

What the joint kernel is the best of: certificates that are themselves **inductive** and readable, that is,
that can be re-issued at every later moment from the reading of that moment alone. The reader at `x` knows
it is safe; one step later, at `m1`, a reader **with no memory** no longer does. The gap
`KnowsAlways \ JointKernel` is a loss of memory, and the gap `ViabilityKernel \ KnowsAlways` is the blindness
the documents mean ("只看 `store` 分不出死活"). Round one's U1 runs the two together.

The pillars memo has the remedy in one sentence the dossier dropped: "a window with memory is the same
theorem on the unfolded process". On histories with perfect recall the two kernels coincide (next section),
and the object is the one every text on knowledge and time uses: *the observer knows that `G` will always
hold*.

### 2.3 The two commutation conditions

```lean
def ReachLift  (P) (q) : Prop :=   -- round one: ker q ; Reach ⊆ Reach ; ker q
  ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'
def RecallLift (P) (q) : Prop :=   -- its mirror: Reach ; ker q ⊆ ker q ; Reach
  ∀ s s' t', Reach P s s' → q s' = q t' → ∃ t, q s = q t ∧ Reach P t t'

-- round one (checked there):
theorem reachLiftIffReadableKernelsClosed :
  ReachLift P q ↔ ∀ g : Q → Prop, Closed (Ker q) (ViabilityKernel P (fun s => g (q s)))

-- this round, checked in scratch, term mode, no axioms:
theorem knowsAlwaysIsJointIff (P : Process S A) (q : S → Q) :
  RecallLift P q ↔ ∀ (G : S → Prop) (s : S), KnowsAlways P q G s → JointKernel P q G s
```

Together they give the picture that "one operator, two relations" should be:

| | says | exactly when |
|---|---|---|
| `□*G = K□*G` for every readable `G` | what persists is readable | `ReachLift` (merged states have the same observable futures) |
| `K□*G = [(step ∪ ker q)*]G` for every `G` | what is known to persist stays known | `RecallLift` (what is confused later was already confused earlier) |

Under `ReachLift` alone, for readable `G` all three coincide (argued from round one's `jointKernelExactIff`
and U2). Neither condition implies the other (argued, two three-state models worked by hand).
`ReachLift` without `RecallLift`: states `a, b, c`, readings `0, 1, 1`, one step `a → b`; `b` and `c` reach
only themselves, so merged states have the same observable futures, while `a` reaches `b`, `b` is confused
with `c`, and nothing confused with `a` reaches `c`. `RecallLift` without `ReachLift`: states `b, c, d`,
readings `1, 1, 2`, one step `c → d`; `c` reaches reading `2` and `b` does not, while every "step then jump"
can be replaced by "jump then step". The four-state model of §2.2 fails both.

This is a theorem pair that needs both relations and cannot be stated with either. It is also, word for
word, standard (§2.4).

### 2.4 Where this sits in what is known

From memory, to be confirmed before any document cites it.

| round one | nearest known statement | what the match is |
|---|---|---|
| **`Kernel`, K0** | The safety fragment of the modal μ-calculus and of PDL: `νX. G ∧ [R]X = [R*]G`; Knaster–Tarski and Park's coinduction rule. For `R` an equivalence, the lower approximation of rough sets and the S5 knowledge operator. | identity |
| **U1** (`JointKernel`, cert and largest) | (i) **Common knowledge as a greatest fixed point**, `Cφ = νX. φ ∧ EX`, with its reachability characterisation and its induction rule (Halpern–Moses; Fagin–Halpern–Moses–Vardi, *Reasoning About Knowledge*, ch. 2–3); here the two "agents" are time and the observer. (ii) **Existential abstraction**: model-check `AG` on the quotient and pull back (Clarke–Grumberg–Long 1994; Loiseaux et al. 1995); `jointKernelIffAbstract` (checked) is that statement, and "exact iff the kernel is closed on fibres" is "no spurious counterexample". (iii) In supervisory control, the supremal **normal** invariant subpredicate (Lin–Wonham; state-based forms by Li–Wonham and by Kumar–Garg–Marcus). | identity, in three vocabularies |
| **U2** (`ReachLift` iff) | The **Sahlqvist correspondent of the commutation axiom** `□K p → K□ p`, i.e. the frame condition `∼ ; R ⊆ R ; ∼` (products of modal logics: Gabbay–Kurucz–Wolter–Zakharyaschev). In interpreted systems this is **no learning** (Halpern–Vardi 1989). In abstract interpretation it is **forward completeness of the partition for `AG`**, equivalently strong preservation of `{AG p}` (Ranzato–Tapparo 2004, 2007; the adjoint duality from Giacobazzi–Ranzato–Scozzari 2000). As a condition on the partition it is Paige–Tarjan **stability** with respect to the relation `Reach`. | identity: readable `φ` are exactly the `Kψ`, and "every readable `φ` has `□*φ` readable" is the schema `□*Kψ → K□*ψ` (argued, using T and 4 for `K`) |
| my mirror (`RecallLift` iff) | The correspondent of `K□ p → □K p`: **perfect recall** (same sources). | identity |
| **M4** | **A map between Alexandrov spaces is continuous iff it is monotone for the specialisation preorders.** `R`-closed predicates are the open sets, `relClosure R` is by definition the specialisation preorder, and pulling opens back to opens is continuity. In verification: invariants pull back along `q` iff `q` is a simulation into the reflexive–transitive closure. | identity; and it explains why the Lean proof is two permutations |
| **M5** | **Truth is invariant under bounded morphisms** (p-morphisms; Segerberg; Blackburn–de Rijke–Venema, the bounded-morphism lemma), here for the PDL formula `[(∪ₐ a)*]G`. `m5`'s premise is exactly "`q` is a bounded morphism onto its image", also called a functional bisimulation or a homomorphism of coalgebras. With `Q := observedProcess P q` the premise says `ker q` is a strong bisimulation; that is the non-probabilistic form of **strong lumpability** (Kemeny–Snell) and the object of partition refinement (Kanellakis–Smolka; Paige–Tarjan). | identity |
| `FiberLift`, and the right side of `realizedQuotientExistsIff` | Bisimulation equivalence; for a deterministic `next` it is the **step-consistency** unwinding condition of noninterference (Goguen–Meseguer; Rushby). | identity |
| `FiberSplit`, `BestSound (ker q) φ` | `BestSound (ker q) φ` is the set of states at which the reader is sure of `φ`. **Opacity** of `φ` (Bryans–Koutny–Mazaré–Ryan) is "that set is empty". A fibre split is the weaker "some reading does not decide `φ`". | the same operator, a different quantifier |

To the brief's direct questions:

- *Is `ReachLift` a bisimulation or lumpability under another name?* It is "`ker q` is a bisimulation for
  the single unlabelled relation `Reach`", which is weaker than strong bisimulation (`FiberLift`) because it
  forgets timing and labels; the pillars memo's hand example separates the two. It is not weak bisimulation.
  Its two standard names are stability of the partition under `Reach`, and no learning.
- *Is the M5 premise one of these?* Yes: functional bisimulation, equivalently a bounded morphism.
- *Is the unity a unity with content?* The observation "two boxes, one fixed point" has none beyond the
  definition. The pair of commutation theorems has content, and it is the standard theory of knowledge and
  time over a transition system.
- *What is new here beyond a zero-axiom formalisation?* On the mathematics, nothing I can find. What is the
  project's own is the reading (the observer is the system itself, the guard is its own persistence) and the
  place this theory takes in the spine. That is worth knowing, and it changes how the documents should speak:
  §8.8 item 1 proposes "一个算子、两种关系、两种操作" as the new central statement. A central statement that
  is the first chapter of a standard text should be introduced as that, with the citation, and the project's
  claim should be placed where its own content is (§7.4).

One consequence for the open item in §8.3 ("can U1, U2 be lifted to units that choose"). This is known
ground, and the known answer is a warning: under control *and* partial observation the achievable behaviours
(observable sublanguages) are not closed under union, so there is in general no largest one; a largest one
exists under the stronger condition of normality, or after passing to beliefs (the subset construction),
which is what the library's `winningBeliefIffSafePolicy` does. So K0 does not lift as it stands; the mother
for a unit that chooses is the belief operator, and K0 is its corner with nothing to choose and nothing
remembered (argued, from memory of that literature).

---

## 3. The classification of §8.3

### 3.1 The exact statement

> For `P : Process S A`, `q : S → Q`, `G : S → Prop`, `s : S`:
> `JointKernel P q G s ↔ ∀ t, Reach (withJumps P q) s t → G t`.

**Checked**: the proof is `Iff.rfl` (`classificationPositive`). `JointKernel` is `ViabilityKernel` of
`withJumps`, and `ViabilityKernel` is *defined* as "every reachable state satisfies the guard". So the
classification is the definition of the joint kernel, as the pillars memo says ("the classification is the
definition of the joint kernel read as a path condition") and as §8.3 does not.

### 3.2 The stated `iff` is not a zero-axiom theorem

§8.3: "一个状态得不到证书，当且仅当一条由'步'和'纤维内的跳'组成的路径到达破线或卡死的状态。"

- ⇐ is **checked** (`classificationRefutes`): a path to a breach refutes the certificate.
- ⇒, asked of every triple, **implies double-negation elimination**. **Checked**
  (`classificationConverseIsClassical`, no axioms):
  ```lean
  theorem classificationConverseIsClassical
      (H : ∀ (S : Type) (P : Process S Unit) (q : S → Unit) (G : S → Prop) (s : S),
          ¬ JointKernel P q G s → ∃ t, Reach (withJumps P q) s t ∧ ¬ G t) :
      ∀ p : Prop, ¬¬ p → p
  ```
  (The model: states `Option (PLift p)`, every step allowed, guard "is `none`".) So the sentence of §8.3
  cannot be landed in `Core` as an `iff` between "no certificate" and "a path exists". The pillars memo
  marks this direction classical; the dossier dropped the mark. The same holds for splitting "breach or
  blocked" out of `¬ (G ∧ Live)` and for splitting "no global section" into "starved or clash".

The form that can be landed is the positive one, and it is `rfl`.

### 3.3 "Three pillars, four causes; P4 is not among them"

The list comes from three choices, none of them a theorem: the two relations put into the union give the
letters "step" and "jump"; the guard `G ∧ Live` gives the terminals "breach" and "blocked"; the model
`gluedProcess` gives the split of "blocked" into "starved" and "clash". Any `νX. G ∧ □X` has a
"classification" of this shape. P4 is absent because no relation standing for it was put in. With a third
relation (say, "refine the window") there would be a third letter. The reason the memo gives for P4's
absence, that its obstruction quantifies over targets for a fixed self-indexed family, is a fair remark about
logical type; it is not what the classification shows.

One correction to the reading "a failure is real if a jump-free word exists, and is blindness otherwise":
by §2.2 a word with jumps can also witness loss of memory with no blindness (the four-state model).

---

## 4. The proposed checks

Both were run. The meta code is round one's `arch-MetaB.lean`, lines 14–144, unchanged; the cases are mine.
**Checked** (`Attack2.lean`; output in `Attack2.log`).

### 4.1 `@[instance_of M]`: "M is applied and not every premise is passed through unchanged"

Passes, and should not:

| case | tool output | what it is |
|---|---|---|
| `renameThroughIff`: `agreeRefutesClosedCert` with `hClosed` restated as `∀ x y, Agree x y → cert x → cert y` and converted by `closedIffRespects.mpr` | applied at the head; passed 3, **constructed 1** | a rename. The library is full of this move (`StaticXiang`, `YunSplitAt`, `Invariant` against `Closed`). |
| `renameThroughEta`: the same with `fun x hx y hxy => hClosed x hx y hxy` | passed 3, **constructed 1** | a rename |
| `copyA`, `copyB`: two theorems that each build the pair `(const true, fun t => t ≤ T)` on `Nat → Bool` and apply `soundPrefixMonitorPassesBad` | each: passed 1, **constructed 2** | the per-module boundary copies of §3.4, after a Phase 2 re-proof. Each constructs its premises, so each is certified an instance, and the check cannot see that the two are one theorem. |

Fails, and should not:

| case | tool output | what it is |
|---|---|---|
| `realizedQuotientExistsIff_asInstance := factorsThroughSectionIff q sec hBack (fun s a => q (next s a))` | applied at the head; **passed 1, constructed 0** | round one's own showcase of "an instance is an application" (M2 from K1). By the stated rule: "this is an alias". It supplies data, not a proof, and an instance at data is exactly what a mother with few propositional premises has. |
| `kernelIffGfp` against `gfpStepViability`; `persistencePipeline` against `localExactIffTraceExact` | **passed 0, constructed 0** | A law whose type is an `iff` with no propositional binder has no premises for the rule to count. Most of the proposed mothers have that shape (`readsOffIffFibers`, `m4`, `kernelIffReach`, U2). The premise of an `iff`-law is the argument of `.mp`, which the rule does not see. |

Caught correctly: `finiteAdaptiveHistoryNeverCertifies` (head, 3 passed, 0 constructed) and
`chaoticFiberSplitRefutesCert` (not at the head, 4 passed, 0 constructed).

The fault is in what is measured. "Constructed" is a property of a proof term; "has content" is a property
of a statement relative to another statement.

### 4.2 The conjunction criterion: shared carrier, one premise-connected group, a countermodel per key premise

Passes, and should not:

| case | tool output |
|---|---|
| `stapleByMixin (h : ViabilityCert P G K) : (∀ s, K s → G s) ∧ Invariant P K := ⟨h.within, h.closed⟩` | conjuncts 2, **groups 1** |
| `stapleByBundle (h : a ∧ b) : a ∧ b := ⟨h.1, h.2⟩` | conjuncts 2, **groups 1** |
| `stapleAsStructure (ha : a) (hb : b) : Both a b` | **conjuncts 1** |
| round one's `persistencePipeline` | conjuncts 2, **groups 1** |

The first is produced by §8.4's own advice (Prop-valued mixins): a bundled hypothesis connects everything
that projects from it. The third is produced by the architecture memo's exception E2 ("state it as the
definition applied"): name the staple and it is one leaf. The control `stapleAnd (ha : a) (hb : b) : a ∧ b`
is reported as two groups.

Fails, and should not: `Persistence.kernelLargest` ("is a certificate, and is the largest"): premises 0,
conjuncts 2, **groups 2**. A universal property with no hypotheses is two conjuncts that share nothing.

The third condition does not repair this. "A countermodel in which mechanism A's key premise is dropped and
the conclusion fails" is met by **every** staple: drop a premise of one conjunct, that conjunct fails, and
the conjunction with it. And a premise that only introduces an object (as `hExact` introduces `Qp`) always
has a trivial countermodel.

### 4.3 What survives

1. **Compare statements, not proofs.** For a declared link `d ⟶ M`: instantiate `M`'s binders with
   metavariables and unify `M`'s type with `d`'s type (after introducing `d`'s binders, up to reducible
   unfolding). If it unifies and every metavariable is assigned a distinct variable of `d`, then `d` is a
   **rename**, whatever its proof. If it unifies with a non-variable assignment and every premise of `M`
   under that assignment is, up to unfolding, a hypothesis of `d`, then `d` is a **specialisation at data**:
   a label, not an error, and not counted as a new law. If some premise of `M` is not among `d`'s hypotheses,
   `d` **discharges** it; that is a sub-law. This is proof-independent, catches the eta and iff wrappers,
   classifies the showcase instance correctly, and works for `iff`-laws. It does not catch a restatement that
   is logically but not definitionally the same; there the bridging iff is the content and should exist as a
   lemma. (Argued; not prototyped.)
2. **Duplicates are a property of the graph.** Two specialisations of `M` at assignments that are equal up
   to unfolding are one theorem. This is what removes the boundary copies; no per-declaration rule can.
3. **Conjunctions: report, do not decide, and at field granularity.** The incidence of conjuncts against
   *fields* of bundled hypotheses, with each multi-conjunct theorem carrying a declared kind (two directions
   of one characterisation; a universal property; a contrast with the varied component named). Round one
   already says the gate should flag and not reject.
4. **A synthesis has one atomic conclusion and a countermodel against that atom for each mechanism.** Not a
   conjunction, and not a structure whose fields have disjoint supports. Sharpness of a premise means it
   cannot be *weakened to the next named condition*, not merely that it cannot be dropped: `m5`'s exactness
   cannot be dropped and is not sharp (`kernelPullbackIff` and `kernelPushforwardIff` give the weaker exact
   conditions). For a characterisation the converse is the sharpness.
5. **What no check decides:** whether the general statement has content at its own level. `respectingReadsAlike`
   is the library's warning; `m4` and `kernelUnionIffCert` are round one's.

Under ONE-WEN's identity by content hash of the face (its §4.1), item 1's first case needs no tool at all on
the Wen side: a rename has the same face.

---

## 5. The path

### 5.1 What Phase 1 adds

From the list in §8.7, against the scratch files: about 35–40 theorems and about 12 definitions (counted
from the files, before removing round one's internal duplicates: `m4`/`lawTransferIffPathSim`,
`m5`/`kernelDescends`/`kernelOfExactProjection`, `closureStepIffReach`/`reachIffRelClosure`,
`kernelKerIffFibre`/`interiorIffBestSound`, `m3`/`finiteLogNeverCertifies`,
`kernelUnionIffCert`/`jointKernelCert`+`jointKernelLargest`).

§3.5 counts parallel primitives as a defect. The scratch files add these beside existing ones:

| new | beside existing |
|---|---|
| `Kernel` | `BestSound` (equal by `rfl`), `ViabilityKernel`, `Zi.ViableBasin`, raw `Gfp (guardBoxOp · ·)` |
| `Ker q` | the inline `fun a b => q a = q b`; `StaticXiang`; `ContextEq` |
| `Interior`, `Saturation` | `BestSound (ker q)`; `fiberDecode q T (q s)` |
| `Live P s` | `∃ a, Enabled P s a` |
| `observedProcess` | `Observation.quotRel` |
| `FiberLift` | the right sides of `exactObservedIff`, `realizedQuotientExistsIff`, `quotRelFunctionalIff` |
| `PathSim` | `VSimulation` |
| `SplitIn` | `FiberSplit`, `YunSplitAt` |
| `compose` | `iterMap`, two `iterStep`s, and eight more in Learning |
| `withJumps`, `gluedProcess`, `diagAtlas`, `late` | — |

"整数刚性" is on the Phase 1 list and has no draft in `round1/lean/`; §8.9 says the Phase 1 drafts "already
exist". The mathematics is right: with `m < k` a `LipBound k m` function is constant on neighbours
(**checked**, `lipRigid`, with `omega`).

### 5.2 Is "re-prove in place, name and statement unchanged" realistic, and what does it subtract

Realistic where the old statement is definitionally the mother's at a term. Round one shows one case
(`realizedQuotientExistsIff` from `factorsThroughSectionIff`): a five-line proof becomes one line, and the
mother costs the five lines. Net zero.

Under the zero-axiom rule it is costly wherever the instance and the mother differ by a rearrangement that
is not definitional (`Invariant` against `Closed (stepRel ·)`, trace-reachability against `relClosure`, a
`Gfp` against a quantified statement). `rw` with an `iff` uses `propext`, so every such step is explicit
`Iff` plumbing in term mode. Example, argued by line count: `gfpStepViability` from `kernelIffReach` and
`reachIffRelClosure` is three lines in place of six, and the two mothers are thirteen. The library already
holds the failure mode: `Closed.notEntails` is a one-line fact routed through `respectingReadsAlike` with a
`Bool.casesOn` encoding (`Observation.lean` 81–93). Phase 2 as a programme ("the bulk of the gain") invites
that on a large scale.

What Phase 2 subtracts: no declaration, no statement, no name, no tag. It shortens some proofs, lengthens
others, and adds a checked edge. After Phases 1 and 2 a reader meets every theorem that is there today and
about fifty more.

Three practical points §8.7 does not mention:

- **Root edits rebuild the tree.** For an existing instance in `Persistence` or `Observation` to be proved
  from a mother, the mother must sit at or below it in the import order. Upper ranks import `Persistence` 14
  times, `Observation` 14, `Boundaries` 13, `Unfolding` 10 (counted). Lake recompiles every dependent when
  an imported module's output changes. So "`lake build Dao.Core.<module>` per landing" is the cheap check of
  a landing whose real cost is paid by the next build of anything downstream, Mathlib-backed modules
  included. New mothers in new leaf modules cost nothing downstream and cannot be used by the instances
  Phase 2 wants to re-prove. The plan needs: order by import depth, and batch all edits to each root module
  into one landing at a phase boundary.
- **`Dao/Core.lean` holds a `#guard_msgs` snapshot of every pillar tag and every `refines` link** (one
  string, line 38). Each tag added, removed or changed from `@[refines]` to `@[instance_of]` edits that
  file, which is a serial hotspot, as is `Test/Axioms.lean` (1,647 lines of per-declaration checks).
- **Names are consumed outside the registry.** `chaoticFiberSplitRefutesCert` is not in the anchor registry
  and is cited by short name in a paper's `citations.json`; `finiteGrokkingPrefixNeverCertifies` likewise,
  and in `formal/README.md`; `epsQuotientNeverCertifiesEternal` in `ONTOLOGY-100.zh.md` (counted). "No
  anchor can break" covers the 253 registry names, not these.

### 5.3 Where §8.7 contradicts principle 4

Principle 4: "优先用更深的母定理把旧结果收为特例（向下概括，不在旁边并列），用链接代替重复；敢于让过时
脚手架退场，同时保留历史。"

1. **Phase 1 is "在旁边并列" by construction**: "新母律以新名字加入，不动任何现有陈述". `Kernel` beside
   `BestSound`; `readsOffOnIffFibers` beside `readsOffIffFibers`, which is its case `D := fun _ => True`;
   `observedProcess` beside `quotRel`.
2. **§8.5 item 2 is the principle with its order reversed**: "删并从缓，加法在先".
3. **Aliases are kept on purpose** (Phase 3: "旧名留作别名"), while §3.4 lists tagged aliases as a defect.
   "保留历史" is what git and `archive/v1-final` are for.
4. **§5 M3 said "删掉各模块的副本"; §8.7 never does.** Phase 2 would re-prove the twenty copies in place,
   and by §4.1 the new check would then certify them.
5. **"不成批摘标签"** leaves the 27-of-70 tags that §3.4 found empty in place through every phase, and
   removal is tied to "after the port has drained", which has no date.

The reason given for additive-first is real: nothing checks a Wen statement against its Lean anchor, so an
anchored statement must not change under its name. But the registry holds 253 names, of which 168 are
theorems, out of 1,769 theorems and 3,726 declarations (counted). **The constraint binds one theorem in
ten.** For the other nine, deletion and restatement are limited only by Lean-internal use and by the
documents.

### 5.4 The smallest first landing that is a net subtraction

Three candidates, each verified as far as stated.

- **Smallest, leaf-side.** `ImpermanentBecoming.chaoticFiberSplitRefutesCert` and
  `IntersubjectiveField.emergentNodeSplitRefutesClosedCert` are one statement with one proof (read: the two
  bodies are the same term). The second is anchored; the first is not (counted). `ImpermanentBecoming`
  imports `IntersubjectiveField`, and no upper rank imports either. Delete the first or reduce it to a
  one-line reference to the second without a tag: one proof and one pillar tag fewer; edits `Core.lean`'s
  snapshot, one block of `Test/Axioms.lean`, one paper's citation. No root module is touched.
- **K0 as a replacement, not an addition.** The block `SoundFor`, `soundForIffPostFixed`, `BestSound`,
  `SoundFor.withinBest`, `bestSoundFor`, `SoundFor.refusesBlurred` (six declarations) has no Lean consumer
  and no registry anchor (counted; a Wen test corpus, `wen/tests/test_wen6_w2_compress.mjs`, carries a law
  over `SoundFor`/`BestSound` in an older naming, with no machine link to Lean). `BestSound` already is the
  kernel for an arbitrary relation. Land K0 by renaming that block and adding the general reach face, with
  `gfpStepViability` and `gfpStepViabilityIffCert` re-proved from it: six declarations out, about four in.
  It edits a root module, so it belongs in the one batched `Persistence` landing.
- **M3 once.** `m3Split` and the stream pair into `Boundaries` (two declarations), and in the same phase
  delete the copies that are neither anchored nor used: of the 20 listed by `grep`, the 16 in Learning,
  Alignment and `QuantitativeLift` are not in the registry (counted); three of the four in late Core modules
  are. `Mechanistic.mechanisticPrefixNeverCertifies` is the general one and should move down, not vanish.
  Plus two to minus sixteen, with README rows and one paper citation to follow.

None of the three needs a new name to live beside an old one.

### 5.5 What is risky in §8.6

1. **The message names anchors that do not exist.** "下一批共同锚点用带容许轨迹类的 M3、闭律迁移 M4、
   精确投影下的存续核 M5" refers to statements that are in scratch files only. The registry gate resolves
   names against the source. The message is drafted to go out in Phase 0, while whether Phase 1 starts is
   §8.8 item 4, a decision reserved for Ren. Sending it commits that decision.
2. **M4 should not be a shared anchor at all.** In Lean it is two permutations because `relClosure` is
   defined by quantifying over all closed predicates. A port keeps that only if the Wen kernel can state the
   same impredicative definition; if Wen defines closure by paths, its M4 is a different theorem (an
   induction), and the two sides will pass their own checkers while meaning different things. This is the
   hazard §8.6 itself names. The statement with content to share is `closureStepIffReach`.
3. **M5 has a better-known and sharper neighbour already in the library**: `localExactIffTraceExact`, which
   §8.6 lists under "keep or port now". M5 is a corollary; porting both is porting one thing twice.
4. **"解除对旧 `residualStackUniformFloor` 的等待"** is right in direction. Under a strict total budget the
   present statement is true and weaker than the truth (every layer is a translation, so distances are
   preserved exactly), and at equality its bound is zero. The risk is that the replacement the message
   promises is not drafted.
5. **"已有的七个分句与兼容入口保留"** for `noUltimateStaticCodebook`: seven clauses of a theorem §3.3 calls
   a staple with no hypotheses stay in Wen indefinitely. Under ONE-WEN's step 3 ("把 294 条定理各自放到它
   最小的境上") each of the seven becomes its own law with its own face. That is the split the review asks
   for, done on the Wen side first; the Lean side should follow it, not keep the conjunction as the anchor.

---

## 6. Consistency with ONE-WEN v2

### 6.1 Where the two agree

- **境 is not reified.** §8.4: not a first-class object in Lean. ONE-WEN §4.4–4.5: the kernel knows no 境
  object; no separate tree; the 境 at each step is derived from checked terms. Same decision, for the same
  reason (a second representation drifts).
- **Statement = required 境 ⊢ conclusion**, as a telescope of typed items (ONE-WEN §4.2; §8.4 "境是一串载体
  与前提"). **Recognition = application**, and what is missing is what `apply` leaves (ONE-WEN §4.6: a
  checked weaker law "with holes"; in Lean that is the partial application).
- **Used is not needed** (ONE-WEN §5, first boundary line; §8.4).
- **"Best" is not a kernel notion** (ONE-WEN §6; §8.4, §8.8 item 3).
- **`器守不竭`.** ONE-WEN §5 argues it is "保底在步进关系下封闭" plus "封闭的谓词沿轨保持", "观盲那一柱里
  已有母律的一个实例〔论证，未检查〕". That is K0 at the step relation: ONE-WEN already reads a persistence
  law as an instance of the closure law that lives in `Observation.lean`. Its §11 lists the Dao counterpart
  as unread, in `Persistence.lean`. It is not there: the floor side is
  `ScaleUnit.ziRetentiveReplenishPreservesFloor` (line 220), over an arbitrary `OrderedScale` with
  `RightCancellative`, so ONE-WEN's "真正所需的境是任何'量'，不必是自然数" already holds in Lean; and it
  takes a twelve-field `Zi` of which it uses the ledger. The clean anchor for `器守不竭` is M6 stated over
  the small 境 (`floorInvariantByDual`, or better a two-sided ledger). That is a natural joint first step for
  the two lines, and neither draft names it.

### 6.2 Where they contradict

1. **Who owns the unit.** §8.4 puts the instruments of 懂 in Lean meta code (six extractions from the
   compiled environment, `necessity%`, shape keys) and §8.9 concludes "母律先在 Lean 做 … 《文》这边今天没有
   等价的抽取". ONE-WEN makes the Wen library "唯一真源" (§7.2), admission "原生单元 … Lean 是第三方"
   (§7.3), and has 懂 read used-premises off the Wen kernel's own checked terms (§5). 懂 has to work for laws
   that exist only in Wen, so the extraction must exist on the Wen side whatever Lean does. Then the Lean
   tooling is an **audit instrument for the spine**, not the substrate of 懂, and §8.4 should say so. As
   written, two teams build the same instrument twice.
2. **Identity.** ONE-WEN §4.1: identity is the content hash of the face; names are outside it. §8.5–8.9:
   identity is the name ("原名原陈述", aliases, "登记表里的名字在整条路径上都保持可解析"). Under hash
   identity a re-proof leaves the face alone, a restatement is a new face automatically, and an alias is an
   entry in an untrusted table. The whole alias protocol of Phases 3–5 exists because the bridge does not.
   §8.9 sees this ("桥应当早做") and then leaves the bridge out of §8.7. It should be a step of the Lean
   path, before Phase 3.
3. **Verdict vocabulary.** ONE-WEN §4.7 fixes four values (`定/缺/悖/未`) and §5 gives each premise two
   outcomes: a registered countermodel, or `未`. §8.4 has four premise statuses: sharp with countermodel,
   *constructive-only*, convenience, open. A premise that is needed for the axiom-free proof and classically
   droppable (decidable equality in `completeIffAlike`, the section in `realizedQuotientExistsIff`) can never
   get a countermodel in zero-axiom Lean, so under ONE-WEN it is `未` for ever. ONE-WEN's step 1 freezes the
   verdict type before faces are generated; "constructive-only" needs a place before then.
4. **The word 境.** ONE-WEN §2 separates three things and asks that they stay three data structures: the
   context of premises, the world state, and the observation window, "`境` 这个字在本体稿里的本义是它".
   §8.4 uses 境 for the first only (a telescope); §8.3 says "`境` 同时承载 P1 与 P3", which is the third.
   The dossier uses one word in two senses inside one section. And "one operator, two relations" is a
   statement about ONE-WEN's second and third kinds (step, window), which partly answers the question
   ONE-WEN leaves open ("能否在更深处收成一种"): at the level of predicates the two are boxes of one
   calculus, and §2.3 above says how they fail to commute. Neither draft makes the link.
5. **The first bridge target.** ONE-WEN: the first `↔` is `闭蕴破证`. §8.9 endorses `agreeRefutesClosedCert`
   as stable and widely used. Round one's own analysis says it is not a mother, that its third conjunct
   follows from the first two, and that the bus it sits on has no domain parameter, which is the fishery's
   flaw. The first bridge fixes the pattern and, under hash identity, a face. If the relative form
   (`readsOffOnIffFibers`) is the root, bridge that, and let `闭蕴破证` be an instance on both sides.
6. **A false sentence in §8.9.** "建议第二条对 `readsOffIffFibers`，因为前者是后者的实例，桥两端于是能表达
   '实例即应用'." `agreeRefutesClosedCert` is stated for an arbitrary relation `Agree`, directed or not;
   `readsOffIffFibers` is about the kernel of a function, which is an equivalence. The first is not an
   instance of the second, and in the library the dependence runs the other way
   (`fiberSplitRefutesClosedCert` applies `agreeRefutesClosedCert` at `ker proj`). Codex's own round-one note
   says "retain `Closed` for arbitrary directed relations … certificate transfer can use a directed edge
   that no equality kernel represents". A bridge built to show "instance is application" on this pair would
   fail at the first step. (Argued from the two signatures.)

---

## 7. What round one missed

### 7.1 Findings of §3 with no disposition in §8

| §3 finding | in §8 |
|---|---|
| §3.1, the Lean-side items: `klDiv` (`log 0 = 0`), `ambBind` ("monadic bind"), the name `ucThreshold…` (UC), the docstring "exact threshold" of `wellMixedCostlyPunisherCollapse`, "exact drop `1 − c²`" at `Mechanistic.lean:65`, the name `driftExceedsSignalErasesDetectionPower`, "必须" for uniform draw | Phase 0 fixes documents and is defined as "不动 Lean". No later phase names any of these. §8.6 mentions KL and η only as "restate before porting". |
| §3.2, Rank 1–3 names wider than statements: `conditionalSpacetimeWindow3Plus1`, `broadcastRedundancyCoherenceDecay`, `turPositiveEntropyRateFloor`, `threeRazorDissipativeSeparation`, the grokking bridge, `runtimePassRefinesKernelViability`, the three `CoGovernance` and five `ReflectiveAgency` theorems, `MultiEigenvalueEoS` ("solves all four", the dead hypothesis), `softmaxDobrushinRankCollapse`, `singleLayerBigramWall` | nothing |
| §3.2, Core: `macroZiBoundedRehearsalSection` (the only P4 theorem about the macro unit), `equivHomFactorizesGuiQiShu`, the unused premise of `openLocusNotSilentUpgrade` | nothing (Codex's memo qualifies the second; the dossier did not carry it) |
| §3.3 staples other than `ziComposeEmergesMacroZi`: the six "Vs" theorems of `Mechanistic`, `relationalGenesisMasterTheorem` on the Lean side, `epsQuotientVilleReserveBridge`, `concreteEtaStarPhaseWitness`, `threePhaseQuotientReorganization`, the tautology in `openMirrorNonSovereignty` | Phase 3 splits one theorem. The architecture memo's §7.2 had the six; §8.7 lost them. |
| §3.4: the boundary copies; the 27 empty tags; the tagged aliases `adamwSphericalEquilibrium` and `twoTimescaleRetentionTube` (neither anchored, counted) | not ported; not deleted; "不成批摘标签" |
| §3.5: thirteen rows | Addressed in some phase: reachability (one bridge of five), quotient dynamics, the ledger, distance worlds, contraction radius. Not addressed: iteration operators, the three write-isolations (in the target shape only), three section–retraction structures, three prefix monitors, three verdict types, two algebras and four sums, three Markov representations, three tree expectations. |
| §3.6 islands (`DifferentialRing`, `QuantumExactSlice`) | nothing |
| §2 and §1 item 2, the star: Rank 1 uses Core in 3 of 70, 1 of 144, 3 of 39 proofs | Four seams in Phase 4. No statement of whether Ranks 1–3 are part of the spine or a second library that owes it only zero-error recoveries. The architecture memo answers (the second); the dossier does not adopt or reject it. |

### 7.2 The papers

`docs/papers/` holds twelve papers; neither the dossier nor report 08 mentions the directory (counted: no
occurrence of "papers" in either). One is titled 《从无前提的变化与结构出发：四根不可约支柱如何涌现、为何
必然…》. Its abstract asserts "四根彼此独立、缺一不可的数学支柱", "四个正交切面", and "逆向证出必然性",
resting on theorems `C27`–`C31` in the *archive* (`UnificationFrontiers/RelationalNecessity.lean`), each of
the form "whenever the phenomenon appears, its formal structure is induced", for example "观测相同但存亡
相反 ⇒ `FiberSplit`". By the review's sieve these are (b), judged from the paper's own description of them:
the phenomenon is the definition. The paper cites them at archive paths; I read the paper's first 120 lines
and did not open the archived Lean or look for counterparts in `main`. So the claim §3.1 and §8.3 find false
("必然涌现四柱", "四条正交母柱") has its fullest statement in a place Phase 0 does not list.

The same shape recurs in §8.3's own replacement: "每柱的阻障各有自己的触发条件：P1 目标性质在某条纤维上
分裂". That is the definition of the P1 obstruction, not a trigger for it. Of the four listed triggers, P2's
and P3's are sufficient conditions with content, P4's is the set-up of the diagonal, and P1's is a
restatement.

### 7.3 Round one's additions were not put through §3.5

§5.1 above. A section that finds five reachabilities and proposes two more encodings of the union relation
has not applied its own finding.

### 7.4 A direction better than the one chosen

Three points, the first about order and the other two about where the project's own content is.

1. **Let anchor status decide what moves, not the phase number.** Partition the declarations into anchored
   (228 non-module names) and free (the rest). On the free side do the subtractions now, in import-depth
   order, batched per root module: exact duplicates, unanchored boundary copies, tagged aliases, the
   `BestSound` block replaced by K0. On the anchored side freeze names, and make the first joint work item
   with the Wen line a single machine-checked `↔` (for the root of K1, and for M6 as the anchor of
   `器守不竭`). After that bridge exists the alias protocol is unnecessary. This keeps every safety
   argument of §8.5 and reverses its order for nine tenths of the library.

2. **State the P1×P2 unity as the pair of commutation theorems, cite it as standard, and put the weight on
   the histories form.** The honest central statement is: three kernels `[(step ∪ ker q)*]G ⊆ K□*G ⊆ □*G`;
   the second gap is blindness and closes for all readable guards iff no learning (`ReachLift`); the first
   gap is forgetting and closes for all guards iff perfect recall (`RecallLift`). On the unfolding by
   observation histories perfect recall holds by construction, so there the joint kernel *is* "the observer
   knows it will persist", and that object is the uncontrolled corner of the belief kernel the library
   already has at Rank 1 (`winningBeliefIffSafePolicy`, `winningBeliefClosedLoopKernel`). The theorem worth
   landing is that identification, which would connect Rank 0 to Rank 1 where today 1 proof in 144 does.
   (Argued; the comparison is not written. The architecture memo lists it as open.)

3. **The project's own claim is dynamical, and the spine has it filed under "standalone".** The opening of
   `AGENTS.md` asks where a system goes blind to its own crisis and how a summary that closes on itself
   hollows out its base. The standard theory above says when a window *can* be blind. It does not say that a
   system *drives itself* into the blind region. The library's results about that are `leastOfRoom`,
   `optimaLackIffBounded`, the closed-capture lock (`Observation` §4–5), and the two-clock monitor contrast.
   The architecture memo sets them aside ("the dynamics *behind* a P1 split, not an instance of K1"). A
   theorem of the form "optimising a family that reads only `q`, with room left in what `q` does not read,
   moves the state out of `□*G` while every reading stays inside the saturation of the kernel" would be a
   trigger that is not a definition, would need both relations and the ledger in one atomic conclusion, and
   is not in the textbooks named in §2.4 as far as I recall. It is the seam I would look for before building
   modules named `Kernel` and `Transfer`. (Argued; no statement written. The fishery was meant to be its
   witness and is currently broken on its feasible set, which is one more reason to repair it on the
   subtype first.)

---

## 8. What is solid in section 8

- **The corrections of the telling**: `ONTOLOGY-100:81` should say reachable; the three "缺一必败" claims;
  `ViabilityKernel` is the invariance kernel and holds at a deadlock inside the guard
  (`blockedInGuardIsViable`, `brokenPillarTwoSafeDeadlock`).
- **`gatedWeb`**: `ziComposeEmergesMacroZi` holds for a web in which enabledness does not descend, so no
  macro process satisfies exactness. A real counterexample to what the theorem is told as, and
  `webBasinDescends` is a real repair that constructs a premise.
- **The admitted class in M3** as an explicit premise, with `m3Split` as the form applications must meet,
  and the observation that every per-module copy fails to supply its own two trajectories.
- **The relative form of K1** and the fishery checks (no split on the feasible set; the decoder there).
- **The meta prototype as a reporting tool.** Unused premises, conjunct–premise incidence, fields touched,
  and application shape are worth having as reports. §4 concerns only their use as acceptance criteria.
- **`necessity%`**: generating the "premise *i* cannot be dropped" statement from the law's type, so a
  countermodel cannot omit another premise.
- **§8.5 item 4**: the three reader repairs that are wrong (I re-derived the arithmetic of the Wald and LoRA
  counterexamples by hand; both stand).
- **§8.5 item 3**: identify `eucDot` and `FinDist` with the Mathlib objects before migrating, because the
  function-space norm on `Fin d → ℝ` is the sup norm.
- **§8.4's list of what not to do**, and the decision not to reify 境.
- **The pillars memo's separation of verdicts from runnable macro processes** (`ReachLift` against
  `FiberLift`), which the documents' 闭蕴成象 runs together.
- **§8.5 item 1.** The coordinator's suspicion is correct, and it extends from `persistencePipeline` to most
  of §8.2.

---

## 9. Scratch files and what each establishes

All under `lean/attack-`. Run as
`cd formal && lake +leanprover/lean4:v4.30.0-rc2 env lean <file>`, four runs in all (the third file once
with an error in `lipRigid`, corrected and re-run), each under ten seconds.

**`Attack1.lean`** (imports `Dao.Core.ScaleUnit`, `Dao.Core.Boundaries`). Every declaration: no axioms.
Sections A, B, D, E, F are term mode in Core style; C uses `cases`; G uses `cases`, `rcases`, `subst`,
`decide`.

| name | establishes |
|---|---|
| `kernelIsBestSound` | `Kernel R G = BestSound R G := rfl` |
| `m4LhsUnfold`, `m4RhsUnfold` | both sides of `m4` unfold by `rfl` to formulas that differ in binder order only |
| `readableIffClosed`, `exactReadableCertIff'` | `exactReadableCertIff` is `readsOffIffFibers` at an arbitrary predicate |
| `diagGlobalIffFixed`, `holonomyOnDiagIsIdentity` | the one-patch atlas says "fixed point of `f`"; holonomy on it returns `Moves Eq f` |
| `flatClosedIffPairwise` | flat-and-closed is pairwise agreement |
| `pipelinePremisesAreTheCert` | `hInv ∧ hLive` iff a `ViabilityCert` for the pipeline's first conclusion |
| `classificationPositive` | the classification is `Iff.rfl` |
| `classificationRefutes` | a path to a breach refutes the certificate |
| `classificationConverseIsClassical` | the converse for all triples implies `∀ p, ¬¬p → p` |
| `jointSubKnowsAlways`, `knowsAlwaysSoundReadable` | `JointKernel ⊆ KnowsAlways ⊆ ViabilityKernel`; `KnowsAlways` is readable |
| `knowsAlwaysIsJointIff` | `RecallLift P q ↔ ∀ G s, KnowsAlways P q G s → JointKernel P q G s` |
| `unionKernelIsNotBestCertificate` | the four-state model: `KnowsAlways` at `x`, not `JointKernel` at `x` |

**`Attack2.lean`** (imports `Lean`, four Core modules). Round one's `#jing` and `#applies` on constructed
cases; the outputs quoted in §4 are in `Attack2.log`.

**`Attack3.lean`** (imports `Dao.Core.Persistence`).

| name | establishes | axioms |
|---|---|---|
| `jointKernelIffAbstract` | the joint kernel is the invariance kernel of the observed process with the fibrewise guard (tactics: `induction`, `obtain`, `refine`, `▸`) | none |
| `lipRigid` | `m < k → LipBound k m f → f (x + 1) = f x` (tactics: `omega`, `rw`, `rcases`) | `propext`, `Quot.sound` |

**Refuted, with the counterexample.**

1. "U1 is the best persistence certificate through a window" and "blind exactly when in the step kernel and
   not in the union kernel": the four-state model (`unionKernelIsNotBestCertificate`).
2. The `iff` of §8.3 as a zero-axiom statement: `Option (PLift p)`, all steps allowed, guard "is `none`"
   (`classificationConverseIsClassical`). Classically the `iff` is true.
3. `@[instance_of]` as stated: `renameThroughIff`, `renameThroughEta`, `copyA`/`copyB` pass;
   `realizedQuotientExistsIff_asInstance` fails.
4. The conjunction criterion as stated: `stapleByMixin`, `stapleByBundle`, `stapleAsStructure`,
   `persistencePipeline` pass; `kernelLargest` fails.
5. §8.9, "`agreeRefutesClosedCert` is an instance of `readsOffIffFibers`": argued from the signatures
   (arbitrary relation against a function kernel); not compiled.

**Argued only**, and marked so above: the equivalence of U2 with the commutation schema; independence of the
two lift conditions; the Bool-against-Prop gap in M3's "exactly"; the statement-level check of §4.3; every
attribution in §2.4; the directions of §7.4.

---

## 10. Wording I would change in section 8 before anything is built on it

- §8.1 item 1 and §8.5 item 1: "the library already defines both through `guardBoxOp`; round one names it.
  The content is in how the two boxes fail to commute", with the two conditions and their standard names.
- §8.1 item 2: not a convergence of two proofs; `m4` is the definition of `relClosure` read both ways. Keep
  the correction to `ONTOLOGY-100:81`, attribute it to `closureStepIffReach`.
- §8.2, U1: "the largest readable *inductive* certificate", "equal to model-checking the observed process";
  and beside it `K□*G` as the best sound readable certificate, with the four-state model.
- §8.2, U2: "for the whole class of readable guards", and "standard: no learning; forward completeness".
- §8.2, 其余: mark `globalSectionIffFlatStaticXiang` as existing-plus-re-encoding, `gapUnsaidViaHolonomy` as
  a remark and not a seam, `gluedLiveKernelIff` as holding by the definition of `gluedProcess`.
- §8.3: the classification is the definition; its negative form is classical; "five true joints" becomes
  one new small theorem, one corollary, four re-labellings.
- §8.4: the two checks as reports; the criterion of §4.3; the Lean extraction scoped as audit tooling.
- §8.5 item 2 and §8.7: partition by anchor status; batch root edits; the bridge as a step; M3's deletion
  restored; a disposition, even "leave as is", for each row of §7.1.
- §8.6: drop M4 from the shared anchors; do not name M3–M5 to the port before they exist.
- §8.9: remove "前者是后者的实例".
