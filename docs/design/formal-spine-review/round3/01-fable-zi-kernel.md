# What is the relation between a 子 and the kernel?

Round 3, one question. Scratch Lean: `lean/zi-Zi.lean`
(log beside it, `Zi.log`). One file, imports `Dao.Core.ScaleUnit` only, checked with the pinned
toolchain: three runs of the file and one eight-line probe (deleted). **59 declarations printed, every one "does not depend on any axioms"**;
no `simp`, `omega`, `decide`, `funext`, `propext`. Nothing in `theories` was touched.

Status words: **checked** = in `Zi.lean`, zero axioms. **checked elsewhere** = in a round-one or
round-two scratch file, named. **read** = read in the source, not machine-checked by me. **argued** =
by hand.

Notation: for `Z : Zi State Outer Act Chan ChanVal V` write `P := Z.toProcess`, `q := Z.horizon`,
`G := Z.guard`. Definitions used throughout (all in `Zi.lean`, same as rounds one and two):

```lean
def withJumps (P : Process S A) (q : S → O) : Process S (Option A)      -- some a: a step; none: q s = q t
def JointKernel (P) (q) (G) : S → Prop := ViabilityKernel (withJumps P q) G
def KnowsAlways (P) (q) (G) (s) : Prop := ∀ t, q s = q t → ViabilityKernel P G t   -- the adversary's name
def CanStep (P) (s) : Prop := ∃ a t, P.step s a t
def observedProcess (P) (q) : Process O A        -- step z a z' := ∃ s t, q s = z ∧ P.step s a t ∧ q t = z'
def FiberLift (P) (q) : Prop := ∀ s t, q s = q t → ∀ a t', P.step t a t' → ∃ s', P.step s a s' ∧ q s' = q t'
def ReachLift (P) (q) : Prop := ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'
```

---

## 0. The answer in brief

**The reading "a 子 is exactly the largest part inside the guard closed under both the window and the
step" is wrong as an identity and right as the description of one part of a 子.** Three corrections.

1. **Type.** A 子 is a unit (a process with a window and a guard); the joint kernel is a set of its
   states. The joint kernel is where the unit *is* a 子. I call it the unit's **body**.
2. **Which kernel.** In the Lean file the basin `Z.ViableBasin` is the step kernel alone. The horizon
   does not occur in it. There are four nested sets, all different on one six-state unit (§2), and the
   file's own notions sit at three different levels of them. "持久不裂" read locally, for a reader
   without memory, is the innermost one, the joint invariant; and it has to be taken with the guard
   "`G` and can step".
3. **Coverage.** The joint kernel covers "persists without splitting" and nothing else of the sentence.
   `成象` (the step descends to the window) is invisible to it: the library's own "P1 split defeats the
   macro 子" web has the **whole carrier** as its body (§4, E5). "Couples with the outside as a whole"
   is invisible to it too.

What the question does have is a clean theorem, with no hypothesis, that says what the joint kernel is
in the ontology's own terms (§2, `jointKernelIffObservedKernel`):

> **the joint kernel is the pull-back, through the window, of the basin of the same unit as the outside
> sees it.**

That is `子 ↔ 蕴` as a statement: from outside, a basin of readings; from inside, the union of the 蕴
over those readings. The unit is coherent exactly when its own basin is that set.

**Corrected sentence.** *A 子 is a unit (process, window, guard) taken at a state of its body; the body
is the largest set of states inside "guard and can still step" that is closed under the unit's steps and
under its window, which is the same as the pull-back through the window of the live basin of the unit as
seen from outside when enabledness is read through the window. This is "持久不裂" and only that: "成象"
(an exact macro process exists, `FiberLift`) and "作为整体耦合外界" are two further conditions the kernel
does not see.*

中文：**子不是核。子是取在其「体」上的一个单元（过程、窗、守卫）；体是「守卫且还能走」之内、对步与对窗都闭的
最大部分，也就是外面所见的同一单元的存续盆沿窗拉回的原像。核只说到「持久不裂」；「成象」与「整体耦合外界」是核
看不见的另外两个条件。**

---

## 1. What the file states about `Zi` (read)

`structure Zi` (`ScaleUnit.lean:160`) has twelve fields: `stratum`, `step`, `channels`, `horizon`,
`scale`, `storage`, `supply`, `draw`, `floor`, `guard`, and two laws, `guardFloor : guard s → floor ≤
storage s` and `dissipativeUpper : step s a s' → storage s' + draw s a ≤ storage s + supply s a`.

- `Zi.ViableBasin Z s := Gfp (guardBoxOp Z.stepRel Z.guard) s`. Fields used: `step`, `guard`. Not
  `horizon`, not the ledger, not `channels`, not `stratum`.
- `StaticXiang proj P := Closed (fun x y => proj x = proj y) P`. A predicate on a window and a set.
- `YunSplitAt proj P b`: the fibre over `b` holds a `P` state and a `¬P` state. `staticXiangIffNoYunSplit`
  needs `[∀ s, Decidable (P s)]` for "no split ⇒ `StaticXiang`".
- `DynamicXiang S Q Act`: `proj`, a total function `microNext`, `reduced`, and `proj (microNext s a) =
  reduced (proj s) a`.
- `ZiMacroCoherent Z microNext Fate := StaticXiang Z.horizon Fate ∧ ∃ dx, dx.proj = Z.horizon ∧
  dx.microNext = microNext`. **Of `Z` it uses only `Z.horizon`.** `microNext` and `Fate` are free
  parameters; no clause ties `microNext` to `Z.step` or `Fate` to `Z.guard` or `Z.ViableBasin`.
  The file instantiates `Fate` two ways: `Z.ViableBasin` in `yunSplitBreaksMacroZi`, and
  `W.toMacroZi.guard` in `ziComposeEmergesMacroZi`.
- `ziCoherenceIffYunNoSplit`: with decidable `Fate` and a section of the horizon, `ZiMacroCoherent ↔
  YunTearFree` (no fate split at any reading, and `microNext` keeps fibres together).
- `ziViableBasinKeepsFloor`: basin ⇒ `floor ≤ storage` at every reachable state. It is
  `ViabilityKernel.mono Z.guardFloor` in other words.
- `ZiModularChannels` / `ZiWriteIsolated`: a predicate on `channels` alone. Not a field of `Zi`.
  No field and no theorem relates `channels` to `step`, `horizon`, `guard` or the ledger.
- `CoupledZiWeb.toMacroZi`: step `allowed s a ∧ GlobalSection atlas ∧ s' = jointNext s a`; guard
  `pooledFloor ≤ pooledStorage s ∧ GlobalSection atlas`; horizon `macroHorizon` (a free field);
  channels `macroChannels` (a free field; `liftSiteChannels` is not used by it).
- `Zi` is used in `ScaleUnit.lean` and nowhere else in `formal/Dao`.

Kernel side (`Persistence.lean`): `BestSound Agree T := Gfp (guardBoxOp Agree T)`, `ViabilityKernel P G s
:= ∀ t, Reach P s t → G t`, `kernelIffGfp`, `kernelIffCert`, `kernelLargest`.

---

## 2. Question 2

### 2(i) What `Z.ViableBasin` is

```lean
theorem ziBasinIffKernel (Z) (s) : Z.ViableBasin s ↔ ViabilityKernel Z.toProcess Z.guard s   -- checked
theorem ziBasinIsBestSound (Z) (s) : Z.ViableBasin s = BestSound Z.stepRel Z.guard s := rfl    -- checked
```

The basin is the operator at the step relation, by `rfl` against the library's own `BestSound`. The
adversary's point (1) holds: "one operator at two relations" is the design of `Persistence.lean:127–185`.
The horizon plays no part in the basin.

### 2(ii) Basin and joint kernel

**Four nested sets, not two.** The adversary gave three; there is one more between two of them.

```lean
theorem fourLevels (P) (q) (G) (s) :                                             -- checked
    (JointKernel P q G s → ViabilityKernel P (KnowsAlways P q G) s) ∧
    (ViabilityKernel P (KnowsAlways P q G) s → KnowsAlways P q G s) ∧
    (KnowsAlways P q G s → ViabilityKernel P G s)
theorem knowsAlwaysIffBestSound (P) (q) (G) (s) :                                -- checked
    KnowsAlways P q G s ↔ BestSound (fun a b => q a = q b) (ViabilityKernel P G) s
theorem jointIffKnowsAlwaysAlong (P) (q) (G) (s) :                               -- checked
    JointKernel P q G s ↔ ∀ t, Reach (withJumps P q) s t → KnowsAlways P q G t
```

| set | says | modal form |
|---|---|---|
| `ViabilityKernel P G` = `Z.ViableBasin` | it persists | `□G` |
| `KnowsAlways` = `ziKnows Z` | the reader of the window knows, now, that it persists | `K□G` |
| `ViabilityKernel P (KnowsAlways …)` | at every moment of its real future the reader knows it persists | `□K□G` |
| `JointKernel` | the same, along every path of steps and in-fibre jumps: a readable set kept by the steps | `νX. G ∧ □X ∧ KX` |

**All four differ on one unit** (`sixSeparates`, checked). States `s, s', u, u', v, bad`; readings
`0, 1, 1, 2, 2, 3`; steps `s → s' ⟲`, `u → u' ⟲`, `v → bad`; guard "not `bad`"; made a `Zi` by
`ofTriple` (below).

```lean
theorem sixSeparates :                                                           -- checked
    (sixZi.ViableBasin Six.u' ∧ ¬ ziKnows sixZi Six.u') ∧
    (ziKnows sixZi Six.u ∧ ¬ ViabilityKernel sixZi.toProcess (ziKnows sixZi) Six.u) ∧
    (ViabilityKernel sixZi.toProcess (ziKnows sixZi) Six.s ∧
      ¬ YunSplitAt sixZi.horizon sixZi.ViableBasin (sixZi.horizon Six.s) ∧
      ¬ JointKernel sixZi.toProcess sixZi.horizon sixZi.guard Six.s)
```

- `u'` persists and the reader at `u'` cannot know it (`v` reads the same): blindness.
- At `u` the reader knows it persists; one step later, at `u'`, a reader without memory no longer does.
- At `s` the reader knows it persists at **every** moment of the real future (`s`, then `s'` for ever),
  there is no `裂蕴` at its reading, and still the joint kernel rejects it: `s → s' ~ u → u' ~ v → bad`.
  No readable set containing `s` is kept by the steps. This is stronger than the adversary's four-state
  model, where knowledge is lost after one step.

**Inclusion and equality for a `Zi`.**

```lean
theorem ziJointSubBasin (Z) (s) :                                                -- checked
    JointKernel Z.toProcess Z.horizon Z.guard s → Z.ViableBasin s
theorem ziBasinIsJointIff (Z) :                                                  -- checked
    (∀ s, Z.ViableBasin s ↔ JointKernel Z.toProcess Z.horizon Z.guard s) ↔
      StaticXiang Z.horizon Z.ViableBasin
theorem ziStaticXiangAllEqual (Z) (hCl : StaticXiang Z.horizon Z.ViableBasin) (s) :   -- checked
    (Z.ViableBasin s ↔ ziKnows Z s) ∧
    (ziKnows Z s ↔ JointKernel Z.toProcess Z.horizon Z.guard s)
theorem ziJointLargest (Z) {K} (hIn : ∀ s, K s → Z.guard s)                      -- checked
    (hStep : ∀ s a t, Z.step s a t → K s → K t) (hWin : StaticXiang Z.horizon K) :
    ∀ s, K s → JointKernel Z.toProcess Z.horizon Z.guard s
```

So: **yes, the exact condition for "basin = joint kernel" is the file's own `StaticXiang`, with the fate
taken to be the basin** — the global one, over every reading. Under it all four sets are one. Two
qualifications.

- *"No 蕴 split" is the same condition only with decidability.* `StaticXiang ⇒ no split at any reading`
  needs nothing (`staticXiangNoSplit`, checked). Without `Decidable (Z.ViableBasin s)`, which a basin
  does not have in general, "no split" is the doubly negated closure:

  ```lean
  theorem noSplitIffStable (qq) (F) :                                            -- checked
      (∀ b, ¬ YunSplitAt qq F b) ↔ ∀ s t, qq s = qq t → F s → ¬ ¬ F t
  ```

- *"In general the joint kernel is the largest sub-basin readable through the horizon" is false.* The
  largest readable sub-basin is `ziKnows`:

  ```lean
  theorem ziSoundCertSubKnows (Z) (cert : Outer → Prop)                          -- checked
      (hSound : ∀ a, cert (Z.horizon a) → Z.ViableBasin a) (s) (h : cert (Z.horizon s)) : ziKnows Z s
  theorem ziKnowsIsCert (Z) : ∃ cert : Outer → Prop,                             -- checked
      (∀ a, cert (Z.horizon a) → Z.ViableBasin a) ∧ ∀ s, cert (Z.horizon s) ↔ ziKnows Z s
  ```

  The joint kernel is the largest sub-basin that is readable **and kept by the steps**
  (`ziJointLargest`). The word "invariant" cannot be dropped (Codex §1(a), the adversary's point (3),
  `sixSeparates`).

**Where each of the file's notions sits** (the coordinator's follow-up question).

| notion in `ScaleUnit.lean` | level |
|---|---|
| `Z.ViableBasin` | the outermost: `□G`. No window. |
| a `YunSplitAt Z.horizon Z.ViableBasin b`, and clause 4 of `yunSplitBreaksMacroZi` ("every sound macro certificate rejects `b`") | `KnowsAlways`, the one-time level. `ziNoSplitAtIff` (checked): for a basin state `s`, no split at its reading ↔ every fibre-mate is `¬¬` in the basin. Clause 4 is the contrapositive of `ziSoundCertSubKnows` at one reading. |
| `StaticXiang Z.horizon Z.ViableBasin` (all readings); the static half of `ZiMacroCoherent Z _ Z.ViableBasin` | all four equal |
| the static half of `ZiMacroCoherent Z _ Z.guard` (the form in `ziComposeEmergesMacroZi`) | none by itself: a readable guard does not make the basin readable |
| the joint invariant itself | **not in the file.** It is the basin of the observed unit pulled back (next theorem); the file defines neither. |

**Which one is "持久不裂"?** The ontology's own statement of it (`ONTOLOGY-100.zh.md:116`) is global:
"向下**每一团**原像蕴既不分裂生死命运也不被单步撕裂". Under the global condition the question does not
arise, because all four sets coincide. It arises only when the notion is localised to "this unit, at
this state". Then I argue for the joint invariant and against `KnowsAlways`, on three grounds.

1. "在动力展开中**持久**不裂" qualifies the not-splitting by the unfolding. At `u` in the six-state
   unit the fate is readable now and splits after one step.
2. Even "readable at every later moment" (`□K□G`, the state `s`) is not enough for a *unit*: that set is
   not a set of readings (`s'` is in it, `u` reads the same and is not), so the outside cannot hold it.
3. The joint kernel is the only one of the four that is itself the basin of a unit one scale up
   (theorem below). The ontology asks that the macro 子 be of the same type as its parts.

A reader with memory closes the gap between `KnowsAlways` and the joint kernel (the adversary's
`knowsAlwaysIsJointIff`: equal for every guard iff `RecallLift`; **checked elsewhere**,
`round2/attack/Attack1.lean`). That is a different unit: its window is the history. The file's `horizon :
State → Outer` is a function of the present state, so for the file's 子 the memoryless reading is the
right one. (argued)

**Inside = outside.**

```lean
theorem jointKernelIffObservedKernel (P) (q) (g : O → Prop) (s) :                -- checked
    JointKernel P q (fun a => g (q a)) s ↔ ViabilityKernel (observedProcess P q) g (q s)
theorem jointKernelIffObservedKernelGen (P) (q) (G) (s) :                        -- checked
    JointKernel P q G s ↔
      ViabilityKernel (observedProcess P q) (fun z => ∀ t, q t = z → G t) (q s)
theorem ziBasinDescendsIff (Z) (g : Outer → Prop) (hG : ∀ a, Z.guard a ↔ g (Z.horizon a)) :   -- checked
    (∀ s, Z.ViableBasin s ↔
      ViabilityKernel (observedProcess Z.toProcess Z.horizon) g (Z.horizon s)) ↔
      StaticXiang Z.horizon Z.ViableBasin
```

No hypothesis on `P` or `q` in the first two. (The adversary's `jointKernelIffAbstract`,
`round2/attack/Attack3.lean`, is the second; I proved it independently by a different route, through
`Reach (observedProcess P q) (q s) z ↔ ∃ t, Reach (withJumps P q) s t ∧ q t = z`. It is existential
abstraction: check `AG` on the quotient and pull back.) The third says: **the micro basin is what the
macro unit computes iff there is no 蕴 split of the basin.** Codex's `webBasinDescends` is the "if"
direction under two sufficient premises.

Two more facts about the window argument (checked): a finer window has a larger joint kernel
(`jointKernelFinerWindow`), and at the identity window the joint kernel is the basin
(`jointKernelIdWindow`).

### 2(iii) What `ZiMacroCoherent` adds

Its static half is 2(ii). Its dynamic half says that a function `microNext` commutes with the horizon.
As defined it says nothing about `Z.step`. Two ties are missing from the definition:

```lean
def StepFollows (Z) (next) : Prop := ∀ s a s', Z.step s a s' → s' = next s a
def EnabledReadable (P) (qq) : Prop := ∀ s t, qq s = qq t → ∀ a, (∃ t', P.step t a t') → ∃ s', P.step s a s'

theorem fiberLiftOfDynamicXiang (Z) (next)                                       -- checked
    (hDyn : ∃ dx : DynamicXiang State Outer Act, dx.proj = Z.horizon ∧ dx.microNext = next)
    (hF : StepFollows Z next) (hE : EnabledReadable Z.toProcess Z.horizon) :
    FiberLift Z.toProcess Z.horizon
theorem gatedCoherentNoLift :                                                    -- checked
    ZiMacroCoherent gatedWeb.toMacroZi gatedWeb.jointNext gatedWeb.toMacroZi.guard ∧
    StepFollows gatedWeb.toMacroZi gatedWeb.jointNext ∧
    ¬ EnabledReadable gatedWeb.toMacroZi.toProcess gatedWeb.toMacroZi.horizon ∧
    ¬ FiberLift gatedWeb.toMacroZi.toProcess gatedWeb.toMacroZi.horizon
```

`gatedWeb` is Codex's web (`stageOneWeb` with `allowed := fun s _ => s.2 = true`). `StepFollows` holds
for every `toMacroZi` by construction; `EnabledReadable` is the tie that can fail.

With the ties, the chain is:

```lean
theorem fiberLiftIffObservedExact (P) (q) : FiberLift P q ↔                      -- checked
    ∀ s a z, (observedProcess P q).step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z
theorem fiberLiftIffSomeExact (P) (q) : FiberLift P q ↔                          -- checked
    ∃ Qp : Process O A, ∀ s a z, Qp.step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z
theorem fiberLiftDetIff (next) (q) :                                             -- checked
    FiberLift (⟨fun s a t => t = next s a⟩ : Process S A) q ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a)
theorem reachLiftOfFiberLift : FiberLift P q → ReachLift P q                     -- checked
theorem reachLiftIffReadableKernelsClosed (P) (q) : ReachLift P q ↔              -- checked (round one's U2)
    ∀ g : O → Prop, StaticXiang q (ViabilityKernel P (fun s => g (q s)))
theorem kernelClosedOfReachLift (hL : ReachLift P q) (hG : StaticXiang q G) :    -- checked
    StaticXiang q (ViabilityKernel P G)
theorem ziCoherentBasinIsJoint (Z) (next) (hCoh : ZiMacroCoherent Z next Z.guard)   -- checked
    (hF : StepFollows Z next) (hE : EnabledReadable Z.toProcess Z.horizon) :
    StaticXiang Z.horizon Z.ViableBasin
```

In words, which implies which:

```
ZiMacroCoherent Z next Z.guard  +  StepFollows  +  EnabledReadable
        ⇓                                             (⇑ fails: gatedWeb has the left side without the ties)
FiberLift P q   ⇔   M5's labelled exactness holds for observedProcess P q   ⇔   some exact macro process exists
        ⇓                                             (⇑ fails: reachLiftNotFiberLift, checked)
ReachLift P q   ⇔   every guard read through q has a basin read through q
        ⇓  (with the guard read through q)            (⇑ fails: guard True, any dynamics)
StaticXiang q Basin   ⇔   Basin = ziKnows = JointKernel   ⇔   Basin is what the observed unit computes
```

So **`ZiMacroCoherent` adds `成象`: that the unit's process, and not only its fate, is a function of the
reading.** `FiberLift` is exactly "an exact macro process exists" (the premise of `m5`). It is sufficient
and not necessary for the basin to be the joint kernel; `ReachLift` is the exact condition for all
readable guards at once; `StaticXiang` of the basin is the exact condition for the one guard. In the
other direction nothing holds: the body can be the whole carrier while `ReachLift` fails (E5 below).

Under the premises of `ziComposeEmergesMacroZi` the basin is the joint kernel for a plainer reason:
`hP2Net` makes the guard itself invariant and `hP1Guard` makes it readable, so basin = guard = joint
kernel, with or without `hP1Dyn`. (argued from the proof at `ScaleUnit.lean:1198–1202`)

### 2(iv) Continued operation

```lean
def ziLiveGuard (Z) (a) : Prop := Z.guard a ∧ CanStep Z.toProcess a
def ziLiveBasin (Z) : State → Prop := ViabilityKernel Z.toProcess (ziLiveGuard Z)
def ziBody (Z) : State → Prop := JointKernel Z.toProcess Z.horizon (ziLiveGuard Z)
```

`CanStep` is in the unit's own process. In `withJumps` every state can jump to itself, so `CanStep` there
is always true (argued; Codex's requirement).

```lean
theorem ziLiveBasinIff (Z) (s) : ziLiveBasin Z s ↔                               -- checked  (i′)
    Z.ViableBasin s ∧ ViabilityKernel Z.toProcess (CanStep Z.toProcess) s
theorem ziBodySubLive (Z) (s) : ziBody Z s → ziLiveBasin Z s                     -- checked  (ii′)
theorem ziBodySubJoint (Z) (s) : ziBody Z s → JointKernel Z.toProcess Z.horizon Z.guard s   -- checked
theorem ziBodyIsLiveIff (Z) :                                                    -- checked  (ii′)
    (∀ s, ziLiveBasin Z s → ziBody Z s) ↔ StaticXiang Z.horizon (ziLiveBasin Z)
theorem ziBodyFibreCanStep (Z) (s) (h : ziBody Z s) :                            -- checked
    ∀ t, Z.horizon s = Z.horizon t → CanStep Z.toProcess t
theorem ziLiveCoherent (Z) (hL : FiberLift Z.toProcess Z.horizon)                -- checked  (iii′)
    (hG : StaticXiang Z.horizon Z.guard) : StaticXiang Z.horizon (ziLiveBasin Z)
theorem ziLiveBasinDescends (Z) (g) (hG : ∀ a, Z.guard a ↔ g (Z.horizon a))      -- checked  (iii′)
    (hL : FiberLift Z.toProcess Z.horizon) (s) :
    (ziLiveBasin Z s ↔ ziBody Z s) ∧
    (ziBody Z s ↔ ViabilityKernel (observedProcess Z.toProcess Z.horizon)
        (fun z => g z ∧ CanStep (observedProcess Z.toProcess Z.horizon) z) (Z.horizon s))
```

(i′)–(ii′) are (i)–(ii) at the guard `G ∧ CanStep`; nothing new is needed. What changes is (iii′), in
two ways.

- **Inside = outside is no longer free.** The macro unit can step when *some* state under the reading
  can; the body needs *every* one to.

  ```lean
  theorem jointLiveToObservedLive (P) (q) (g) (s) :                              -- checked
      JointKernel P q (fun a => g (q a) ∧ CanStep P a) s →
        ViabilityKernel (observedProcess P q) (fun z => g z ∧ CanStep (observedProcess P q) z) (q s)
  theorem jointLiveIffObservedLive (P) (q) (g) (hC : StaticXiang q (CanStep P)) (s) :   -- checked
      (the same with ↔)
  theorem observedLiveNotJointLive :                                             -- checked
      ViabilityKernel (observedProcess loopOrDead (fun _ => ()))
        (fun z => True ∧ CanStep (observedProcess loopOrDead (fun _ => ())) z) () ∧
      ∀ s, ¬ JointKernel loopOrDead (fun _ => ()) (fun a => True ∧ CanStep loopOrDead a) s
  ```

  A self-loop and a dead state under one reading: the outside sees a unit that runs for ever, and no
  inner state has a live certificate. Readable enabledness (`StaticXiang q (CanStep P)`, weaker than
  `FiberLift`) restores the equivalence. It is sufficient and not necessary (argued: states `x, t, d`,
  readings `0, 0, 1`, one step `x → d`; both sides fail everywhere).

- **`ReachLift` is no longer the criterion.** `loopOrDead` satisfies `ReachLift` and its live basin
  splits (`reachLiftNotFiberLift`, checked). The exact criterion for every readable guard is Codex's
  `readableLiveKernelsIff` (**checked elsewhere**, `round2/codex/M13.lean:203`). `FiberLift` suffices.

And the ledger starts to matter (see 3):

```lean
theorem unfedLiveBasinEmpty (Z : Zi State Outer Act Chan ChanVal Nat)            -- checked
    (hScale : Z.scale = natOrderedScale) (hZeroSup : ∀ s a, Z.supply s a = 0)
    (hUnitDraw : ∀ s a, 1 ≤ Z.draw s a) (s) : ¬ ziLiveBasin Z s
```

This is `ziDiscreteUnfedExhausts` in kernel form. It needs no run `Nat → State`, so no choice.

---

## 3. Question 3: the fields that play no part

First a fact that settles how much the extra fields constrain:

```lean
def ofTriple (P : Process S A) (qq : S → O) (G : S → Prop) : Zi S O A Unit Unit Nat   -- checked
theorem ofTripleFaithful (P) (qq) (G) :                                          -- checked
    (ofTriple P qq G).toProcess = P ∧ (ofTriple P qq G).horizon = qq ∧
    (ofTriple P qq G).guard = G ∧ ZiRetentive (ofTriple P qq G) ∧
    ZiWriteIsolated (ofTriple P qq G).channels
```

**Every triple (process, window, guard) is the triple of a `Zi` that is retentive and write-isolated**,
with zero storage, supply, draw and floor and one-point channels. As constraints on the triple the other
nine fields are empty.

| field | verdict | exactly |
|---|---|---|
| `stratum` | **(c) inert** | Occurs in no law of `Zi`. In the web: `stratumSync`, and `microStratum < macroStratum`, which `ziComposeEmergesMacroZi` returns as it received. It is the seat reserved for P4, held by a bare `Nat`. |
| `scale`, `storage`, `floor`, `guardFloor` | **(a) presentation of the guard, from one side** | `guardFloor` says guard ⊆ floor sublevel. Consequence: `ziViableBasinKeepsFloor` (existing), a necessary condition on the basin. |
| `supply`, `draw`, and the lower law `ZiRetentive` (**not a field**) | **(a) the certificate** | `ziRetentiveReplenishPreservesFloor` (existing) is the invariance half. Packaged (checked): `ziLedgerCert` — with `RightCancellative`, `ZiRetentive` and draw ≤ supply on every step, the floor sublevel is a `ViabilityCert`; `ziLedgerBasin` — if also floor sublevel ⊆ guard, the basin **is** the floor sublevel; `ziLedgerJoint` — if also the floor sublevel is read through the horizon, the joint kernel is the floor sublevel. This is the route `ziComposeEmergesMacroZi` takes (`gfpStepViabilityIffCert` with `K := guard`). |
| `dissipativeUpper` (the one ledger law that **is** a field) | **(a′) a certificate of emptiness, for the live basin only** | It is used by no basin certificate. It is used by `ziDiscreteUnfedExhausts` and `ziArchimedeanUniformStepExhausts`, and in kernel form by `unfedLiveBasinEmpty`. To `Z.ViableBasin` it is invisible: `brokenPillarTwoWeb` has a state in its basin and an empty live basin (E3). |
| `channels` | **meant as (b), formally (c)** | No law ties `intervene` or `readChan` to `step`, `horizon` or `guard`. `ZiWriteIsolated` is about `channels` alone. `toMacroZi` takes `macroChannels` as given. In `CoupledZiWeb` the coupling between units does not go through `channels` at all: it goes through the action alphabet (`localAct i s a`). |

The ledger tells the window nothing by itself: `hiddenDrainDemoZi` and `inhabitedHostMacroZi` have a
neutral ledger and an empty joint kernel, because `storage` is not read through `horizon` (E2, E2′).

**So the reading is right only for the "persists without splitting" half, after the three corrections
of §0.** Of the ontology's sentence and its five criteria (`ONTOLOGY-100.zh.md:17`, `:88–97`):

| part of the sentence | formal object | seen by the joint kernel? |
|---|---|---|
| 持久 (persists) | `ViabilityKernel`; with `CanStep`, the live basin | yes |
| 不裂 (the fate does not split) | `StaticXiang horizon Basin` ⇔ basin = joint kernel | yes — this is what the joint kernel measures |
| 成象 (the step descends) | `FiberLift` ⇔ an exact macro process exists | **no** (E5) |
| 作为整体耦合外界 | not formalised as a law of `Zi`. The nearest statable law is `FiberLift` again (each outside action meets the unit as a function of its reading); write isolation is a separate frame law on `channels` | **no** |
| non-degenerate; positive margin; leverage; moulting (criteria 1, 3, 4–5) | none in `Zi` | **no**: a constant window, or a state with a self-loop and guard `True`, has a full body |

---

## 4. Question 4: starting from one 子

**The smallest honest object is the triple with a point in its joint *live* kernel.** Without `CanStep`
it does not deserve the name: `brokenPillarTwoWeb.toMacroZi` has an inhabited basin equal to its joint
kernel, and every run of it halts (E3).

It is the smallest thing that answers "持久不裂". It is necessary for the ontology's 子 and not
sufficient (table above). The existing `Zi` has **both more and fewer** than this needs:

- more: `stratum` (a label), `channels` (tied to nothing), the ledger (one presentation of one kind of
  guard, with the upper law as a field and the lower law, which the certificate uses, outside);
- fewer: nothing says the basin is inhabited (`brokenPillarThreeWeb.toMacroZi` is a `Zi` with an empty
  basin, by the library's own theorem), nothing ties `horizon` to `step` or `guard`, nothing ties
  `channels` to `step`, and there is no liveness.

A `Zi` is a *candidate*. Being a 子 is a property of a candidate at a state.

A definition of that shape (checked; names are placeholders):

```lean
structure Triple (S : Type u) (A : Type v) (O : Type w) where
  proc : Process S A
  window : S → O
  guard : S → Prop

def Triple.liveGuard (T) (a) : Prop := T.guard a ∧ CanStep T.proc a
def Triple.body (T) : S → Prop := JointKernel T.proc T.window T.liveGuard     -- where it is a 子
def Triple.outer (T) : Process O A := observedProcess T.proc T.window         -- the same unit from outside

structure ZiCore (S A O) extends Triple S A O where                            -- "持久不裂", inhabited
  seed : S
  alive : toTriple.body seed

def Triple.AsWhole (T) : Prop := FiberLift T.proc T.window                    -- the interface: 成象

theorem Triple.bodyIffOuter (T) (g : O → Prop) (hG : ∀ a, T.guard a ↔ g (T.window a))   -- checked
    (hI : T.AsWhole) (s) :
    T.body s ↔ ViabilityKernel T.outer (fun z => g z ∧ CanStep T.outer z) (T.window s)

def Zi.toTriple (Z) : Triple State Act Outer := ⟨Z.toProcess, Z.horizon, Z.guard⟩
def stageOneCore : ZiCore (Bool × Bool) Bool Bool        -- stageOneWeb.toMacroZi, seed (true, false)
theorem stageOneAsWhole : stageOneCore.toTriple.AsWhole
```

"Plus an interface": the one interface law I can state against today's library and that does work is
`AsWhole`. With it, the body is what the outer unit computes (`bodyIffOuter`), which is the condition for
handing the outer unit to the next scale. The ledger and write isolation would be further, optional
structures on a `Triple` (a certificate for the guard; a frame law), each with its own theorem, instead
of fields every unit must fill. What law should tie `channels` to the window is open; I found none in
the library and do not propose one.

**Examples, each with its kernels computed.**

| | unit | window | basin | joint kernel | body (live) | status |
|---|---|---|---|---|---|---|
| E1 | `stageOneWeb.toMacroZi` | `Prod.fst`, lossy | all | all | **all four states**; `FiberLift` holds | `stageOneBodyAll`, checked |
| E2 | `hiddenDrainDemoZi` | `Prod.fst` | ∋ `(true, 2)` | **empty** | empty | `hiddenDrainJointEmpty`, checked |
| E2′ | `inhabitedHostMacroZi` (the host of `临`) | `Prod.fst` | ∋ `(true, 5)` | **empty** | empty | `inhabitedHostJointEmpty`, checked |
| E3 | `brokenPillarTwoWeb.toMacroZi` | `id` | ∋ `(1, 3)` | = basin | **empty** | `brokenTwoBasinNotLive`, checked |
| E5 | `brokenPillarOneWeb.toMacroZi` | `Prod.fst` | all | all | **all**, and `¬ ReachLift`, `¬ FiberLift` | `brokenOneBodyAllNoLift`, checked |
| E6 | `legibleHost` := E2′ with `horizon := fun s => (s.1, Nat.ble 2 s.2)` | lossy | `2 ≤ s.2` | `2 ≤ s.2` | **`2 ≤ s.2`** | `legibleHostBody`, checked |
| — | the six-state unit of §2 | lossy | `{s, s', u, u'}` | excludes `s` | — | `sixSeparates`, checked |

- **The inhabited example asked for is E1.** It is honest and thin: its guard is constantly true
  (pooled floor 2, pooled storage 2 at every state), so nothing is being guarded.
- **The strict example asked for is E2** (the library's own `hiddenDrainSplitsYunWitness`): `(true, 2)`
  is in the basin, `(true, 0)` reads the same and is not, and the joint kernel is empty.
- **E2′ is a finding.** The unit the library uses as the inhabited macro 子 for M1–M5 has, through its own
  horizon, an empty joint kernel: its horizon hides the reserve its guard is about. By the library's own
  `yunSplitBreaksMacroZi`, clause 4, no sound certificate through that horizon accepts any reading. E6
  shows the repair is one field.
- **No `Zi` in the library has a lossy window, a guard that is not constant, and a non-empty joint
  kernel.** (read for `baseMicroZi`, `stageTwoWeb.toMacroZi`, `brokenPillarThreeWeb.toMacroZi` and the
  two private micro units; checked for the rest.) E6 is the smallest one I could make from library
  material. `sixUnitSeamLoopPlant` is a `MonitorControlledPlant`, not a `Zi`; I did not compute it.
- **E5 is the counterexample to "子 = joint kernel".** The library's witness that a P1 split defeats the
  macro 子 has the whole carrier as its body.
- E3's basin is `{(a, b) | 2 ≤ |a − b|}` (argued by hand; `(1, 3)` in and the emptiness of the live basin
  are checked).

---

## 5. Question 5: composition

Four statements; none says "the macro kernel is the image of the micro joint kernels", and the last
explains why none can.

1. **Own window, exact.** For `M := W.toMacroZi` and a guard read through `macroHorizon`:
   `M.ViableBasin s ↔ ViabilityKernel (observedProcess M.toProcess W.macroHorizon) g (W.macroHorizon s)`
   for all `s` **iff** `StaticXiang W.macroHorizon M.ViableBasin`. This is `ziBasinDescendsIff` at
   `Z := M` (**checked**, general). Codex's `webBasinDescends` (**checked elsewhere**,
   `round1/codex/Spine.lean`) is the "if" direction under `hNext` and `hAllow`, which together give
   `FiberLift` for `M` (the `move` step of Codex's proof; `StepFollows` is automatic for `toMacroZi`).
   `FiberLift` is sufficient, not necessary.

2. **Sites, one inclusion.**

   ```lean
   theorem microBasinsPullBack (W) (hGlue : GlobalSection W.atlas) (s : JointS)   -- checked
       (h : ∀ i, i ∈ W.sites → (W.microUnits i).ViableBasin (W.projSite i s)) :
       W.toMacroZi.ViableBasin s
   theorem brokenTwoStrict :                                                      -- checked
       brokenPillarTwoWeb.toMacroZi.ViableBasin (1, 3) ∧
       ¬ (brokenPillarTwoWeb.microUnits false).ViableBasin (brokenPillarTwoWeb.projSite false (1, 3))
   ```

   If the atlas glues, the pull-back of the product of the micro basins lies in the macro basin. It is
   the `kernelPullbackIff` direction: `siteStepConsistent` makes each `projSite i` carry macro reach to
   micro reach. The inclusion is strict by design: the macro guard is the *pooled* floor, not the
   conjunction of the micro guards. There is no push-forward in general (`kernelPushforwardIff` would
   need every micro path to lift, and a micro unit can have steps the web never uses; argued).

3. **Stacked windows, exact and free.**

   ```lean
   theorem jointKernelVertical (P) (q : S → O) (q₂ : O → O₂) (h : O₂ → Prop) (s) :   -- checked
       JointKernel P (fun a => q₂ (q a)) (fun a => h (q₂ (q a))) s ↔
         JointKernel (observedProcess P q) q₂ (fun z => h (q₂ z)) (q s)
   ```

   The joint kernel through a composite window is the pull-back of the joint kernel of the observed unit
   through the upper window. This is the operator's own `上下` self-similarity; it uses `observedTwice`
   (observing the observed process is observing through the composite).

4. **Micro windows play no part in `CoupledZiWeb`.** `(microUnits i).horizon` occurs in no field and no
   law of the web; `macroHorizon` is free. So nothing relates the micro *joint* kernels to the macro
   one. A statement would need a new premise, that `macroHorizon` factors through the family of micro
   horizons. (read; the consequence is argued)

---

## 6. Question 6: what of P3 and P4 is not the operator

**P3 (composition).** The operator takes one process, one window and one guard on one carrier and
returns a set. P3 is about what comes before that: whether a family of units yields a joint unit at all,
and with which guard. Three of its results are not instances and should not be claimed as such.
(a) *Whether a compatible joint move exists*: `HorizonAtlas`, `GlobalSection`,
`HorizonAtlas.globalIffPairwiseAgree`, `twistHolonomyRefutesGlobalSection` and the Möbius atlas are
existence statements over families of local sections; none mentions a process, a `Gfp`, or closure under
a step. Round one's `globalSectionIffFlatStaticXiang` writes gluing with `Closed`, that is, with the
closure *test* under an existential over families, and not with the fixed point. (b) *How guards pool*:
`OrderedScale.sum`, `sumPairedLe`, pooled floor against the conjunction of floors
(`concurrentDrainBreachesFloor`, `totalSafeIffNested`); this is arithmetic that builds the composite's
guard, and `brokenTwoStrict` shows the choice matters. (c) In `toMacroZi`, `GlobalSection W.atlas` is a
single proposition conjoined to the step and to the guard: to the operator it is a switch, and "the basin
is empty when the atlas does not glue" is true because it was written into the guard (Codex's remark).
What *is* the operator in composition is functoriality: kernels pull back along reach-preserving maps
(`kernelPullbackIff`, `microBasinsPullBack`), descend along exact ones (`m5`), and nest
(`jointKernelVertical`).

**P4 (unfolding).** The operator is a closure operation on a fixed triple: applying it again returns the
same set, and it never leaves the carrier. P4 is about leaving it. `gapUnsaid` and `fixedOfComplete` are
about a family of readings `ψ : A → A → B` indexed by the carrier it reads; `Unfolds.neverReturns` says a
sequence of such families that keeps its past never comes back; `OpenDimExtension` and
`endogenousSigmaGenesis` build a larger stage in which a split is separated. None of these has a
relation, a guard or a fixed point in its statement. The one honest link is in the *window argument*:
a finer window gives a larger joint kernel and the identity window gives the basin
(`jointKernelFinerWindow`, `jointKernelIdWindow`, checked), so "opening a dimension heals a split" is a
move along that argument. That a healing refinement exists inside the system's own means, and that no
stage is the last, is P4's content and does not follow from the fixed point. In `Zi`, P4 is present only
as `stratum : Nat`, which no law reads. A central statement built on the operator can say "P1 and P2 are
the operator at two relations; composition and unfolding are the two ways of changing the triple it is
applied to". It cannot say that the four pillars are four faces of it.

---

## 7. What I would change in the wording of the centre

1. Do not write "子 = joint kernel". Write: the joint live kernel is the **body** of a 子, and state
   `jointKernelIffObservedKernel` beside it, because that theorem is what makes "从一个子开始" mean
   something: one application of the operator gives the unit's body *and* identifies it with the basin of
   the unit one scale up.
2. Do not write "the best certificate readable through the window" for the joint kernel. That is
   `KnowsAlways` (= `BestSound` at the fibre relation applied to the basin). The joint kernel is the
   greatest readable **invariant**. There are two more levels than the dossier's §8.2 has.
3. Say that the file's `ZiMacroCoherent` does not mention the unit's step, and that `ViableBasin` does
   not mention its horizon. The two halves of "闭蕴成象" are today two predicates that share only
   `Z.horizon`.
4. The dossier's §8.3 sentence "the joint kernel fails exactly through a jump, a breach or a block"
   stays as Codex corrected it; nothing here changes it.

## 8. Limits of this memo

- All checks are single-file scratch against the built `Dao.Core`. Nothing here is in the library, has
  passed the architecture gate, or is in `Test/Axioms.lean`.
- "Persistence" here is safety, and continued operation with `CanStep`. Recovery under a chosen strategy
  (the third notion of §8.8.2) is not treated; by the adversary's note the operator does not lift to
  units that choose without passing to beliefs.
- The reading of "持久不裂" as the joint invariant for a memoryless reader is my argument (§2(ii)); the
  text itself only states the global condition, under which the choice does not arise.
- The literature placements are Codex's and the adversary's; I did not re-check them.
