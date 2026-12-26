# What is the true theorem behind the four pillars?

Round 1 memo, thinker "pillars", 2026-12-11. Read against `main` as it stands in `theories`
(nothing in that checkout was edited). Sources read in full: the dossier `SPINE-REVIEW.zh.md`;
`Core/Unfolding.lean`, `Core/Boundaries.lean`; the parts of `Core/Observation.lean` (§1–§3),
`Core/Persistence.lean` (§1, §2, `OpenFuture`), `Core/Composition.lean` (§2, §3, §4 pigeonhole),
`Core/Openness.lean` (§1, §2, §3–§6), `Core/ScaleUnit.lean` (§1–§4) that the argument uses;
`Analysis/Synthesis.lean` 1905–2250; `docs/BREAKTHROUGH.zh.md`, `docs/KERNEL.zh.md`,
`docs/ONTOLOGY-100.zh.md` §1–§3; reports 08 and 09 where they bear on this.

Status words. **checked in scratch** = a Lean file under this directory compiled against the built oleans
(four files, one run each, all green; listed in §12). **argued** = reasoned here, not compiled.
**by hand** = a finite example worked on paper. **existing** = already a theorem in `formal/Dao`.

---

## 0. The answer in brief

1. **There is one mother object, and it is already in the Lean under two names.**
   `Gfp (guardBoxOp R T)` is "the largest part of `T` closed under the relation `R`".
   With `R` = one step of the process it is `ViabilityKernel` (`kernelIffGfp`).
   With `R` = "same fibre of the window" it is `BestSound`, the best sound certificate readable through
   the window (`bestSoundFor`, `SoundFor.withinBest`).
   P1 and P2 are this one operator at two relations. Taking both relations at once gives the object the
   documents talk about and the Lean never names: the best sound certificate **of persistence** readable
   **through a window**. Its theory is short and exact (§2, checked).

2. **The four pillars are not four components of one structure.** What the mathematics supports is:
   two relations on one carrier (the window's fibres: P1; the step: P2) and two operations on such a
   triple (compose several into one: P3; extend the window or the carrier: P4). The theorems are about how
   the one operator behaves under each relation and each operation. Five of the six pairwise joints are
   real theorems with interacting premises (§3). A single sufficiency theorem exists, but it is a pipeline
   of three premises, each used once, and P4 is not among them (§5).

3. **A classification theorem exists, and its list is not four.** For a process, a window and a guard,
   a state fails to be certified exactly when a path made of steps and fibre-jumps reaches a state that
   breaches the guard or cannot step. Jump = P1. Breach, or a unit that cannot step for want of reserve
   = P2. No joint step because the units' local steps do not glue = P3. P4 is not a letter of that
   alphabet: it is a statement about the family of all such triples (no window indexed by its own
   carrier says everything about itself), a different logical type (§6).

4. **No necessity statement of the documents' form is true**, but each pillar's obstruction has an exact
   trigger, and one of the four triggers is an if-and-only-if that I checked: a window is blind for some
   persistence question about its own readings **iff** two states it merges have different observable
   futures (§7). Lossiness alone is not the trigger; this is why Codex's counterexample works.

5. **`ViabilityKernel` is the invariance kernel, and that is the wrong P2 notion for a unity theorem.**
   Under invariance, removing steps can only enlarge the kernel (checked), so a composition premise can
   never be essential except by being written into the guard, which is what `toMacroZi` does. With
   "guard and can step" as the guard, the same operator gives continued operation, the gluing condition
   enters the guard **by a theorem**, and the three countermodels each defeat the conclusion (§4, checked).

6. **The four counts are two different kinds of thing.** 14 atoms, 4 laws and 3 genera are one list of
   generators of a language at three groupings (the 3 genera are the 4 laws with 迭 split in two and
   handed to 境 and 衡). The 4 pillars classify theorems, not generators. No bijection between laws and
   pillars exists; the nearest map is in §8.

---

## 1. Notation

A **triple** is `(P, q, G)`: a process `P : Process S A`, a window `q : S → Q`, a guard `G : S → Prop`.
`Ker q s t := q s = q t`. `K := ViabilityKernel P G` ("every reachable state satisfies `G`").
`Live P s := ∃ a t, P.step s a t`.

`𝒦(R, T) := Gfp (guardBoxOp R T)`. Existing facts about it, all in `Persistence.lean`:
`postFixedGuardBoxOpIff` (a post-fixed point is a subset of `T` closed under `R`), `gfpGreatest`,
`gfpPostfixed`, `gfpStepViability` (for `R = stepRel P`, membership is "every reachable state is in `T`").
It is monotone in `T` and antitone in `R`.

---

## 2. The mother object: one operator, two relations (P1 × P2)

### 2.1 What is already there

| name in Lean | is `𝒦(R, T)` at | file |
|---|---|---|
| `ViabilityKernel P G` | `R = stepRel P`, `T = G` | `kernelIffGfp`, Persistence:279 |
| `BestSound Agree T` | `R = Agree`, `T` | Persistence:150, by definition |
| `Zi.ViableBasin` | `R = Z.stepRel`, `T = Z.guard` | ScaleUnit:190, by definition |
| `SoundFor Agree S T` | "`S` is a post-fixed point of `guardBoxOp Agree T`" | `soundForIffPostFixed` |

So the statement "a certificate that only reads the window" and the statement "a set the dynamics cannot
leave" are the same statement about two relations. The dossier's M1 says the two boundaries are `Closed`
instances; this goes one step further: **P2's central object is a `Closed` instance too**, by
`postFixedGuardBoxOpIff`. Nothing in the documents says this, and no theorem uses both relations at once.

For `R = Ker q` the operator is the interior of `T` in the partition of `q`:

```lean
def Interior (q : S → Q) (T : S → Prop) (s : S) : Prop := ∀ t, q s = q t → T t
theorem interiorIffBestSound (q : S → Q) (T : S → Prop) (s : S) :
    Interior q T s ↔ BestSound (Ker q) T s                                   -- checked
theorem soundCertWithinInterior   -- every sound closed certificate lies in the interior   -- checked
theorem completeCertContainsSaturation -- every complete closed one contains ∃_q-saturation -- checked
theorem boundaryOfFiberSplit : FiberSplit q T → ∃ s, Saturation q T s ∧ ¬ Interior q T s  -- checked
```

This is the part of the "categorical skeleton" (`ONTOLOGY-100.zh.md:30`) that is true in Lean today: along
any window, `fiberDecode` is `∃_q`, precomposition is `q*`, `BestSound (Ker q)` is `q*∀_q`; a predicate is
readable iff it equals its interior iff it equals its saturation; a fibre split is a point of the
boundary. The three verdicts of `TriVerdict` are interior, boundary, exterior, and
`openLocusNotSilentUpgrade` (tagged as Openness) is the statement that a boundary point cannot be moved
into the interior without refining the partition. It is P1.

### 2.2 The joint kernel (checked in scratch, zero axioms, term mode)

Add one letter to the process: a jump inside a fibre.

```lean
def withJumps (P : Process S A) (q : S → Q) : Process S (Option A) where
  step s o t := match o with
    | some a => P.step s a t
    | none   => q s = q t

def JointKernel (P : Process S A) (q : S → Q) (G : S → Prop) : S → Prop :=
  ViabilityKernel (withJumps P q) G

theorem jointKernelCert (P) (q) (G) :
    ViabilityCert P G (JointKernel P q G) ∧ Closed (Ker q) (JointKernel P q G)

theorem jointKernelLargest {K : S → Prop}
    (cert : ViabilityCert P G K) (hCl : Closed (Ker q) K) : ∀ s, K s → JointKernel P q G s

theorem jointKernelSubKernel (P) (q) (G) : ∀ s, JointKernel P q G s → ViabilityKernel P G s

theorem jointKernelExactIff (P) (q) (G) :
    (∀ s, ViabilityKernel P G s → JointKernel P q G s) ↔ Closed (Ker q) (ViabilityKernel P G)

theorem exactReadableCertIff (P) (q) (G) :
    (∃ c : Q → Prop, ∀ s, c (q s) ↔ ViabilityKernel P G s) ↔ Closed (Ker q) (ViabilityKernel P G)

theorem splitLeavesLiveStateUncertified
    (hEq : q s = q t) (hNo : ¬ ViabilityKernel P G t) : ¬ JointKernel P q G s
```

Reading. `JointKernel` is the largest set that is inside the guard, cannot be left by a step, and is a
union of fibres: the best persistence certificate a window-reader can hold and check. It equals the
kernel exactly when the kernel has no fibre split, and that is exactly when an exact certificate through
the window exists. When there is a split, the states of the kernel that share a fibre with a dead state
are alive and uncertifiable; that set, `K` minus `JointKernel`, is the precise content of 观盲 for
persistence. Proof idea: everything is `kernelCert` and `ViabilityCert.kernel` applied to `withJumps`.

A window with memory is the same theorem on the unfolded process (`closedLoopProcess` in
`Synthesis.lean:2174` already builds `List Obs × X`); nothing new is needed.

### 2.3 When is the kernel closed on fibres (checked)

```lean
def FiberLift (P : Process S A) (q : S → Q) : Prop :=
  ∀ s t, q s = q t → ∀ a t', P.step t a t' → ∃ s', P.step s a s' ∧ q s' = q t'

theorem kernelClosedOfFiberLift (hL : FiberLift P q) (hG : Closed (Ker q) G) :
    Closed (Ker q) (ViabilityKernel P G)
theorem liveClosedOfFiberLift (hL : FiberLift P q) : Closed (Ker q) (Live P)

def ReachLift (P : Process S A) (q : S → Q) : Prop :=
  ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'

theorem reachLiftIffReadableKernelsClosed (P) (q) :
    ReachLift P q ↔ ∀ g : Q → Prop, Closed (Ker q) (ViabilityKernel P (fun s => g (q s)))

theorem reachLiftOfFiberLift (hL : FiberLift P q) : ReachLift P q
```

The first says: a split of the kernel has only two possible causes, a split of the guard itself or a step
that tears a fibre. (Constructive form; the "localise the split" form is its classical contrapositive.)
The iff is the exact statement: **every question "does `g` hold of all my future readings" has an answer
readable from the present reading, if and only if merged states have the same observable futures.** Proof
of ⇐ of the iff direction "closed for all `g` ⇒ `ReachLift`": take `g` := "is the reading of some state
reachable from `s`"; it holds along everything reachable from `s`, so by closure along everything
reachable from `t`.

The dossier's M5 (Codex) follows, with enabledness, and is checked:

```lean
theorem kernelDescends {Qp : Process Q A}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r) (g : Q → Prop) (s : S) :
    ViabilityKernel P (fun x => g (q x)) s ↔ ViabilityKernel Qp g (q s)
theorem liveDescends (hExact) (s) : Live P s ↔ Live Qp (q s)
theorem liveKernelDescends (hExact) (g) (s) :
    ViabilityKernel P (fun x => g (q x) ∧ Live P x) s ↔
      ViabilityKernel Qp (fun z => g z ∧ Live Qp z) (q s)
theorem fiberLiftOfExact (hExact) : FiberLift P q
```

Where I differ from the dossier. M5 is sufficient, not exact. An exact projection gives `FiberLift`;
`FiberLift` gives `ReachLift`; only `ReachLift` is equivalent to "no readable guard has a split kernel".
By hand: states `s, m, t` read `0`, states `t', t₁` read `1`, steps `t → t'`, `s → m`, `m → t₁`. Merged
states have the same observable futures (`ReachLift` holds, so no readable guard is split), yet `t` steps
out of fibre `0` in one step and `s` does not (`FiberLift` fails, no exact quotient process exists). The
difference is timing. So there are two distinct theorems and the documents' 闭蕴成象 runs them together:
readable **verdicts** need `ReachLift`; a **runnable macro process** needs `FiberLift` (this second one
is what `realizedQuotientExistsIff` characterises for a total deterministic `next`).

For the kernel of continued operation (guard `g ∘ q ∧ Live`), `FiberLift` is sufficient (checked, by the
two lemmas above). The exact condition is, I believe, "`∀ s t, q s = q t →` (all states reachable from `s`
can step) `→` (all states reachable from `t` can step) `∧` every reading reachable from `t` is reachable
from `s`", by the same proof; argued, not compiled.

---

## 3. The six joints

| joint | strongest true statement | status | what the Lean has today |
|---|---|---|---|
| **P1 × P2** | §2.2 (joint kernel, exactness iff) and §2.3 (`ReachLift` iff; `FiberLift` ⇒; descent with enabledness) | checked | the two halves under two names; `yunSplitBreaksMacroZi` is `agreeRefutesClosedCert` applied to `ViableBasin`; no theorem with both relations |
| **P2 × P3** | (i) The dissipation inequality adds over units (`Network.pooledLe`) and internal links cancel (`Network.neutralOfLinks`). (ii) Certificates of the parts and of the whole are not comparable: the pooled sublevel is invariant under the joint inequality alone (`cyclicPairDissipativeInvariant` assumes `in₁ + in₂ ≤ out₁ + out₂`, not each separately), so a pair can be certified where neither unit can be alone; and draws that are each within headroom breach the floor together (`concurrentDrainBreachesFloor`). What composes is the inequality, not the kernel. (iii) Under continued operation, the composite of glued local steps can step iff the local steps have a global section; so gluing is a persistence premise by a theorem (§4). | (i), (ii) existing; (iii) checked | (i) and (ii) sit in two modules with no statement relating them; (iii) is replaced by a constant `GlobalSection` conjunct |
| **P1 × P3** | A global section exists iff some family of local sections is closed on the fibres of the window that forgets the patch. Gluing failure **is** a fibre split of the context-forgetting window. | checked | one direction (`twistedAtlasRefutesFlatStaticXiang`); the iff is three lines more |
| | M11, the converse of holonomy, for atlases generated by bijective transports on a connected overlap graph: a global section exists iff some value at the base is fixed by every loop's holonomy | argued (standard: sections of a local system are the fixed points of monodromy) | the ⇒ half |
| | Anti-ranking: `totalRefutesCrossedRelations` is `Closed` applied twice plus totality (`SafeOrder live le` is `∀ ctx, Closed le (live ctx)`), i.e. P1 for windows into a total order with upward-closed certificates | read from the proof | tagged P3 obstruction |
| **P1 × P4** | (i) Healing a split requires a strict refinement that separates the pair (`wideningRefinesSeparates`). (ii) The coarsest refinement that reads the verdict is "`q` and the verdict": one bit on split fibres. This is why the genesis family is near-tautological: it adjoins the answer. (iii) The non-trivial statement is about a refinement that can **run** at the macro level, i.e. satisfies `FiberLift` with the guard readable: the coarsest one is the minimal causal quotient, whose universal property and cardinality minimality are `minimalCausalQuotientUniversal`. So the honest price of healing blindness is the number of bisimulation classes, not one bit. (iv) On a listed carrier the loop "find a split, refine" stops within `|S|` rounds (`BoundedRankChain.stabilizes` is the termination lemma). | (i) existing; (ii) argued, immediate; (iii) argued from an existing theorem; (iv) argued | the start (`agreeRefutesClosedCert`), the step (genesis), the limit (`minimalCausalQuotientUniversal`) and the termination lemma are four theorems in four modules under three pillar tags, never connected. They are the four parts of partition refinement. |
| **P2 × P4** | (i) A unit that takes infinitely many steps each drawing at least one unit must receive unbounded cumulative supply: no closed dissipative unit persists. (ii) Openness has a price in members (next row); if each member costs reserve, a bounded reserve bounds the number of stages. | (i) existing in substance (`natUnfedTraceBound`, `DiscreteDissipative.tracePairedLe`, `ziDiscreteUnfedExhausts`); (ii) argued, the cost model is a hypothesis nothing in Core supplies | `macroZiBoundedRehearsalSection` asserts a version of (ii) on one hand-built host with the capacity bound as a hypothesis |
| **P3 × P4** | An open unfolding cannot live on a listed carrier: stage `n` needs `n` members that are pairwise different, because one member cannot say two stages' gaps. | checked (tactics: `omega`, `rcases`; pigeonhole is the existing `lengthLeOfMatched`) | `Unfolds.neverReturns` and the pigeonhole lemmas, unconnected |
| | With `same := Eq`, `gapUnsaid` is the one-patch, one-claim instance of `twistHolonomyRefutesGlobalSection`: both end in "a fixed point of a map that `Moves`". | checked | both use `Moves`; no statement relates them |

Signatures of the two P4 rows:

```lean
theorem unfoldsStageNeedsMembers (U : Unfolds same f φ) (moves : Moves same f)
    (symm : ∀ b b', same b b' → same b' b)
    (trans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (n : Nat) (all : List A) (hAll : ∀ a, a ∈ all) : n ≤ all.length
theorem noUnfoldsOnListedCarrier (U : Unfolds same f φ) (moves : Moves same f) (symm) (trans)
    (all : List A) (hAll : ∀ a, a ∈ all) : False

theorem globalSectionIffFlatStaticXiang {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c) :
    GlobalSection A ↔
      ∃ σ : (k : Patch) → LocalSection A k, StaticXiang (patchForgetHorizon A) (FlatSectionPred σ)

def diagAtlas (f : B → B) : HorizonAtlas Unit Unit B where
  covers _ _ := True
  admissible _ g := g () = f (g ())
theorem gapUnsaidViaHolonomy {f : B → B} (moves : Moves Eq f) (ψ : A → A → B) :
    ¬ Says Eq ψ (gap f ψ)
```

On the last one I do not want to oversell. The shared content is one line. What differs is how the
fixed-point-free map is produced: by a diagonal (P4) or by composing transports round a loop (P3). It is
still worth one sentence in the telling, because it says the two "no totality" obstructions of Core are
the same last step, and it removes one more thing that looked like a separate principle.

**What the joints add up to.** The proofs of Core rest on a small set of lemma schemas, not on four
co-equal principles:

- closure (`Closed`, `respectingReadsAlike`) and its greatest fixed point: all of P1, both boundaries,
  P2's kernel and certificates, P3's anti-ranking, P3's gluing (through the iff above), P4's open locus
  and genesis;
- a fixed-point-free map has no fixed point (`Moves`): P4's diagonal, the last line of P3's holonomy;
- additive bookkeeping on an ordered scale: P2 dissipation, P2 × P3 pooling;
- counting: bounded rank, pigeonhole, and through them P3 × P4.

The dependency count in the dossier §2 (P1 carries 89 of 208 tags; `Closed` is used by 27 modules) is
what this predicts.

---

## 4. Persistence versus invariance

`ViabilityKernel` is "every reachable state satisfies the guard". In Aubin's vocabulary that is the
invariance kernel (the docstring at Persistence:268 says so; the name does not). Three checked facts:

```lean
theorem blockedInGuardIsViable (hG : G s) (hBlocked : ¬ Live P s) : ViabilityKernel P G s
theorem kernelAntitoneStep {P P' : Process S A}
    (hSub : ∀ s a t, P'.step s a t → P.step s a t) (h : ViabilityKernel P G s) : ViabilityKernel P' G s
theorem brokenPillarTwoSafeDeadlock :
    brokenPillarTwoWeb.toMacroZi.ViableBasin (1, 3) ∧
    ¬ (brokenPillarTwoWeb.pooledDraw (1, 3) () ≤ brokenPillarTwoWeb.pooledSupply (1, 3) ()) ∧
    brokenPillarTwoWeb.toMacroZi.step (1, 3) () (0, 2) ∧
    (∀ a t, ¬ brokenPillarTwoWeb.toMacroZi.step (0, 2) a t)
```

The third is the dossier's hand computation (§3.2), now machine-checked: in the file's own P2 countermodel
a state lies in `ViableBasin`, violates the P2 premise, and stops after one step.

Consequences.

1. **P2's construction theorem and P2's obstruction theorem are about different notions and do not
   contradict each other.** `neutralPairGfpViability` and `ziComposeEmergesMacroZi` conclude invariance.
   `ziDiscreteUnfedExhausts` and `pillarTwoDrainDefeatsMacroZi` conclude "no infinite run". A stopped
   system inside its floor satisfies both. So "缺 P2，大子必败" is not what
   `pillarTwoDrainDefeatsMacroZi` shows against the conclusion of `ziComposeEmergesMacroZi`.

2. **Under invariance a composition premise cannot be essential except by gating.** Coupling units
   removes joint steps; by `kernelAntitoneStep` that can only enlarge the kernel. So the only way a
   gluing hypothesis can appear in a theorem whose conclusion is `ViableBasin` is to be written into the
   guard or the step. That is exactly what `toMacroZi` does (ScaleUnit:1125, :1133), and it is why the P3
   countermodel's basin is empty by definition. This is a theorem about the present design, not a slip
   in one proof.

3. **The theorem `ziComposeEmergesMacroZi` is satisfied by a web that never moves.** Take `allowed`
   constantly false: `hP2Net` and `siteStepConsistent` hold vacuously and the conclusion holds. (Argued,
   by inspection of the hypotheses at ScaleUnit:1058 and :1184.)

The repair costs nothing in machinery: **continued operation is the invariance kernel of the guard
"`G` and can step"**. No new operator, no axiom.

```lean
theorem liveKernelLongTraces :
    ∀ (n : Nat) {s : S}, ViabilityKernel P (fun x => G x ∧ Live P x) s →
      ∃ w t, w.length = n ∧ Trace P s w t ∧ ViabilityKernel P (fun x => G x ∧ Live P x) t   -- checked
```

A `Run` needs either a selector `S → A × S` or choice (`existsRunOfNonblockingInvariant` in
`Synthesis.lean:2179` uses `Classical.choose`); in Core, "guarded traces of every length from every
reachable state" is the axiom-free form.

One more caution about what "P2" names. Core keeps two opposite invariants under the one word 存续:
`neutralPairGfpViability`, the tagged P2 construction, keeps `storage ≤ R` (a Willems sublevel, under
inflow ≤ outflow), while `Zi` keeps `floor ≤ storage` (a reserve, under draw ≤ supply and the retention
law). The dossier's M6 asks for the two-sided form; for the unity theorem the reserve side is the one
that matters, because it is the one a step can be refused for.

With that guard, gluing enters by a theorem. Let the joint step be a global section of the atlas of local
constraints at the current state:

```lean
def gluedProcess (At : (Claim → Val) → HorizonAtlas Patch Claim Val) : Process (Claim → Val) Unit where
  step g _ g' := ∀ k, (At g).admissible k g'

theorem gluedLiveIff (At) (g) : (∃ a t, (gluedProcess At).step g a t) ↔ GlobalSection (At g)

theorem gluedLiveKernelIff (At) (G) (g) :
    ViabilityKernel (gluedProcess At) (fun x => G x ∧ ∃ a t, (gluedProcess At).step x a t) g ↔
      ViabilityKernel (gluedProcess At) (fun x => G x ∧ GlobalSection (At x)) g

theorem mobiusWebSafeDeadlock (g : TriClaim → Bool) :
    (∀ k : TriPatch, ∃ g', mobiusAtlas.admissible k g') ∧
    PairwiseOverlapConsistent mobiusAtlas ∧
    ViabilityKernel (gluedProcess (fun _ => mobiusAtlas)) (fun _ => True) g ∧
    ¬ ViabilityKernel (gluedProcess (fun _ => mobiusAtlas))
        (fun x => True ∧ ∃ a t, (gluedProcess (fun _ => mobiusAtlas)).step x a t) g
```

All four checked, zero axioms. `gluedLiveKernelIff` says the shape of `toMacroZi`'s guard
(`floor ∧ GlobalSection`) is **right**, and is derivable once the atlas is allowed to depend on the state
and persistence means operation. The present code has the right formula for the wrong reason. The Möbius
web is the clean P3 countermodel: each unit alone can step, each pair can, the three cannot; it is in the
invariance kernel and outside the kernel of operation.

For a unit that chooses its actions the right operator alternates (`∃` an action, `∀` its outcomes):
`guardOp` and `WinningBelief` in `Synthesis.lean`. `𝒦(R, T)` is the case with nothing to choose. I did
not check that §2 lifts to the alternating operator; see §11.

---

## 5. A sufficiency theorem in which every premise does work

Checked skeleton (zero axioms):

```lean
theorem persistencePipeline {P : Process S A} {Qp : Process Q A} {q : S → Q}
    (hExact : ∀ s a r, Qp.step (q s) a r ↔ ∃ t, P.step s a t ∧ q t = r)   -- P1: the window is exact
    (floor : Q → Prop)
    (hInv : ∀ s a t, P.step s a t → floor (q s) → floor (q t))             -- P2: the floor is kept
    (hLive : ∀ s, floor (q s) → ∃ a t, P.step s a t)                       -- P3: a joint step exists
    (s : S) (h0 : floor (q s)) :
    ViabilityKernel P (fun x => floor (q x) ∧ ∃ a t, P.step x a t) s ∧
    ViabilityKernel Qp (fun z => floor z ∧ ∃ a r, Qp.step z a r) (q s)
```

How the three premises are discharged for a web of units (argued; each is an existing lemma in different
packaging):

- `hInv` from the pooled budget: `sumPairedLe` over the sites gives the pooled upper and lower
  inequalities (this is the part of `ziComposeEmergesMacroZi` that does real work, and is
  `Network.pooledLe`); with pooled draw ≤ pooled supply and right cancellation the pooled floor is kept
  (`ziRetentiveReplenishPreservesFloor`). The premise is on the **pool**: units in individual deficit are
  allowed. This is the one place where P2 and P3 genuinely interact.
- `hLive` from gluing: define the joint step as the global sections of the local steps
  (`∀ i ∈ sites, (unit i).step (proj i s) (act i s a) (proj i s')`, as an iff, not the one-way
  `siteStepConsistent`), and `hLive` is "at every floor state the local steps glue"
  (`gluedLiveIff`).
- `hExact` is `localExactIffTraceExact`'s hypothesis. It includes that enabled actions descend, which
  the present `hP1Dyn` (congruence of the total `jointNext`) does not: `allowed` may vary inside a
  fibre today.

Independence, one countermodel per premise, each defeating the conclusion and satisfying the other two:

| dropped | countermodel | what fails | status |
|---|---|---|---|
| P1 | `brokenPillarOneWeb` (`tornPairNext` swaps the seen and the hidden bit) | micro level persists; no exact macro process exists, so the second conjunct has no `Qp` | existing (`pillarOneSplitDefeatsMacroZi`) |
| P2 | `brokenPillarTwoWeb` | from `(1,3)` the web reaches `(0,2)` and cannot step: outside the kernel of operation, inside `ViableBasin` | checked (`brokenPillarTwoSafeDeadlock`) |
| P3 | Möbius glued web | no joint step from any state | checked (`mobiusWebSafeDeadlock`) |

Three remarks on what this theorem is and is not.

- **It is a pipeline.** P2 and P3 give continued operation below the window; P1 carries it above the
  window. The premises chain; they are not four symmetric components of one object.
- **P4 is not a premise.** `microStratum < macroStratum` is a comparison of two free `Nat` fields with no
  law tying them to anything; it can be deleted from the statement with no loss. The honest content of
  "提格" in this theorem is its type: it takes units and returns a unit of the same kind, so it can be
  applied again. Whether it can be applied again is a question about re-establishing the three premises
  one level up, which the two-stage Boolean example does once by hand.
- **Channels are dead weight.** No conclusion of `ziComposeEmergesMacroZi` mentions `channels`, and
  `macroChannels` is a free field. `coupledZiWriteIsolatedLift` already proves that lifted site channels
  are write-isolated; using `liftSiteChannels` in `toMacroZi` and adding the lifted isolation to the
  conclusion would make the field earn its place. As things stand, intervention (施) does not interact
  with persistence anywhere in Core.

**Where P4 can truthfully enter: as a conclusion about the tower.** A unit that persists while drawing a
positive amount each step is supplied from outside its own state (P2 × P4 (i)). If supply is conserved,
i.e. what one unit receives another gives up, then a closed finite web with a positive net draw per step
cannot run forever (argued: `Network.pooled` + `neutralOfLinks` + `ziDiscreteUnfedExhausts` on the pool).
So under strict dissipation and conservation, no level of the tower is the last: every persisting web has
an outside. That is an "open, never capped" statement that follows from P2, with P1–P3 as the premises of
each level step. It needs a conservation law that `Zi` does not have (`supply` is a free function), so it
is not a theorem of the present Lean.

---

## 6. Is there a classification, and is the list four?

There is a true theorem of the requested form. It is immediate once the object of §2.2 is named, which is
the point: the classification is the definition of the joint kernel read as a path condition.

For a triple with guard `G ∧ Live` on a glued process:

> `s` is certified by the best window-readable certificate of continued operation
> **iff** no word over the alphabet {step, jump} leads from `s` to a state that breaches `G` or cannot step.
> A state that cannot step is one where the atlas of local steps has no global section.

(`JointKernel` unfolds to this by `gfpStepViability`; the terminal clause is `gluedLiveIff`. The direction
"not certified ⇒ such a word exists" is classical; the other direction and all of §2.2 are constructive.)

So the ways certification fails are:

| letter or terminal | what it is | pillar |
|---|---|---|
| **jump** | the path uses a fibre of the window: the failure is one of knowledge, the state itself may be alive | P1 |
| **breach** | a reachable state is below the floor | P2 |
| **starved** | some unit has no local step (its own reserve forbids it; e.g. `1 ≤ n` in `unfedNatMicroZi`) | P2 |
| **clash** | every unit has a local step, the local steps do not glue | P3 |

("starved or clash" as a split of "no global section" is classical, by hand.)
A failure is real if a jump-free word exists, and is blindness otherwise. When windows are composed
vertically a jump of the composite is a jump of the lower window or a lifted jump of the upper one
(`nestedPreimageFactorization`, and `compositeSplitLocalizes` in `GroupFactorization.lean:419`).

The list has three pillars and four causes, and **P4 is not in it**. The reason is a difference of
logical type. P1–P3 obstructions are about one triple: this window, this target. P4's obstruction
(`gapUnsaid`, `claimsIncomplete`) quantifies the other way: for this family of readings indexed by its
own carrier, there is some target it does not say. It is a theorem about the set of all triples one can
form from inside, and what it tells the classification is that the letter "jump" cannot be removed for
all targets at once by any window that is part of what it looks at.

The two boundaries are jumps in larger carriers: a jump across runs with the same prefix
(`prefixFactoredClosed`), a jump across evaluative parameters with the same dynamics
(`paramIndepIffClosed`). They add no letter.

One could group the four causes as a two-by-two table (two ways the relation grows, two ways the target
shrinks) and call that "the four". I looked at this and do not recommend it: the Lean's P4 does not fit
either cell, and the count would again be asserted by the telling and not by a statement.

---

## 7. Necessity

**What is false.** "Change, evolution in time and a finite lossy window necessarily produce the four"
(`BREAKTHROUGH.zh.md:35`). Codex's model (two bits, toggle the first, observe the first) refutes it, and
§2.3 says exactly why for P1: its merged states have the same observable futures, so by
`reachLiftIffReadableKernelsClosed` no readable guard has a split kernel.

**What is true: each obstruction has an exact trigger.**

| pillar | trigger | form | status |
|---|---|---|---|
| P1 | two merged states with different observable futures (`¬ ReachLift`) | iff, over all readable guards | checked |
| P1, one target | a fibre split of that target's kernel | iff with "no exact readable certificate" | checked (`exactReadableCertIff`) |
| P2 | per-step draw bounded below, supply zero (or cumulative supply bounded) | ⇒ every run ends | existing (`ziDiscreteUnfedExhausts`, `ziArchimedeanUniformStepExhausts`); uniform draw is sufficient, the criterion is cumulative draw (dossier §3.1, Zeno row) |
| P3 | a loop of transports whose composite `Moves` | ⇒ no global section; iff for transport-generated atlases (M11) | existing ⇒; converse argued |
| P4 | a family of yes/no readings indexed by the carrier it reads | ⇒ its diagonal is unsaid; **no further hypothesis** (`claimsIncomplete`, `movesNot`) | existing |

Two things follow. First, the trivial reading of the documents' claim is true and empty: a window that is
not injective fails to read **some** predicate (take "is this very state"). The meaningful claim concerns
the system's own persistence questions, and there the trigger is `ReachLift`, not lossiness. Second, of
the four obstructions only P4's is unconditional, and it is the one whose relevance to persistence is not
automatic: the unsaid diagonal matters to a unit only if its fate depends on it.

**Independence.** The triggers of P1, P2, P3 are independent: there are models with exactly one
(`brokenPillarOneWeb`; a fully observed counter with no supply; the Möbius web) and a model with none
(Codex's). Argued from the countermodels of §5. P4's trigger is a choice of naming map and is always
available, so it is neither implied by nor excludes the others.

**The strongest chain I can defend, link by link (argued).**

1. persists and strictly dissipates ⇒ is supplied from outside its own state [existing];
2. is a part of a larger web ⇒ its own state is a window on the joint state; that window splits its fate
   **iff** two joint states with the same unit state differ in whether supply continues [§2.2];
3. its fate is split ⇒ exact certification requires a strict refinement of the window
   [`wideningRefinesSeparates`];
4. refinement stage `n` needs `n` distinguishable members [`unfoldsStageNeedsMembers`, for the diagonal
   kind of refinement]; if members cost reserve, back to 1.

Link 2 is the one that is not forced: the outside may be an inexhaustible reservoir with no state, and
then nothing is hidden. Every statement of "necessarily all four" has to pass through a hypothesis of that
kind ("the supplier is itself a finite dissipative unit whose reserve the unit does not read"), and the
documents do not state one.

---

## 8. The counts

| count | what is being counted | kind | Lean object |
|---|---|---|---|
| 14 atoms (+2 wings) | generators of the language: sorts and operations needed to **state** things | signature | none; four non-definability witnesses (`GroupFactorization.lean:709–761`) |
| 4 laws 境·衡·迭·格 | the 14 grouped by sort: 4 + 4 + 4 + 2 | partition of the signature | field comments in `structure Zi` |
| 3 genera (`BREAKTHROUGH.zh.md:53`) | the same 14 (+2) grouped differently: I = 境's four + 动·施; II = 衡's four + 迭·量; III = 格's two + the wings | another partition of the signature | none |
| 4 pillars P1–P4 | families of **theorems**, by the question asked | classification of statements | the `@[pillar]` attribute |

So 14, 4 laws and 3 genera are one decomposition at three groupings. "3" and "4 laws" do not contradict
each other and neither refines the other: the genera cut 迭 in half and give the step to the carriers and
the fixed point and scale to the logic. There is formal support for that cut: in Core a step relation and
a window's fibre relation are both just relations on a carrier and share one modality and one fixed point
(§2.1). The Lean does not distinguish 迭's `□` from 境's.

The four pillars are a different kind of thing, and the prose runs the two together whenever it lists
"四律" and "四柱" in one breath (the `Zi` docstring labels fields by law while `ziComposeEmergesMacroZi`
labels premises by pillar; `ONTOLOGY-100.zh.md:103` writes "`P4` 提格"). The nearest map is a relation,
not a bijection:

| law | atoms | where its atoms are used |
|---|---|---|
| 境 | 域 · 化 · 境 · 合 | 境 (window) is P1's relation; 合 (product, cover) is P3's operation |
| 衡 | 同 · 非 · 凡 · 有 | no pillar: it is the language all pillar statements are written in. `Closed` is 凡 along a relation, `FiberSplit` is 有; this is why "P1" carries 89 of 208 tags |
| 迭 | 动 · 施 · 迭 · 量 | 动 is P2's relation and the base of `Unfolding`; 迭 (ν, μ) and 量 are P2; 施 is filed under P1 in the atlas |
| 格 | 称 · 愿 | 称 is P4's diagonal; 愿 is the `独 ⊭` boundary, a P1 special case |
| wings | 验 · 闻 | 验 is the `验 ⊭` boundary, a P1 special case; 闻 has no pillar |

My reading of the fourness, offered as a reading: **two relations and two operations.** A triple has a
window relation (P1) and a step relation (P2). Triples are built from other triples side by side (P3:
glue the steps, pool the reserve, take a family of windows) and one above another (P4: refine the window,
extend the carrier, add a level). Each pillar's "construction / obstruction" pair says when the one
operator survives that relation or that operation. This fits what is proved and predicts where the
joints are (§3: relation × relation, relation × operation, operation × operation).

---

## 9. The two boundaries, and whether the mother is one closure statement

Largely yes, and more than the question supposes.

- Both boundaries are `Closed` on a fibre (`prefixFactoredClosed`, `paramIndepIffClosed`): existing.
- P2's kernel is a `Closed` object and is the same operator as P1's best certificate (§2.1): existing,
  unremarked.
- P3's anti-ranking is `Closed` twice plus totality; P3's gluing is equivalent to a `Closed` statement
  (§3, checked).
- P4's open locus and the genesis family are `Closed.notEntails` plus a refinement.

What is **not** a closure statement: the diagonal (and the last line of holonomy), which is the `Moves`
lemma; the additive arithmetic of reserves; counting. So the accurate picture is one closure operator
with its greatest fixed point, applied in many places, plus three auxiliary lemma schemas. "Four
co-equal, orthogonal pillars" (`KERNEL.zh.md:28`) describes neither the definitions nor the proofs.

---

## 10. Where the documents exceed this, and what to put in place

Replacement sentences are in Chinese because the pages are. Each is given in a form true of `main`
today; where a stronger sentence becomes available once the scratch results land, it is marked "after
landing".

**`docs/BREAKTHROUGH.zh.md:16` (diagram edge), `:28` (heading), `:34–35`.**
False: the Lean proves that change, evolution and a finite lossy window necessarily grow four pillars.
No such statement exists and the claim has a counterexample.

> 〔今日可写〕零公理核心证明的是四组各带前提的定理，不是一条涌现定理。每一柱的阻障各有自己的触发条件：
> `P1` 需要目标性质在某条纤维上分裂（[`agreeRefutesClosedCert`]，窗有损本身不够）；`P2` 需要净耗有一致正下界而无补给（[`ziDiscreteUnfedExhausts`]）；`P3` 需要一条传输无不动点的耦合回路（[`twistHolonomyRefutesGlobalSection`]）；`P4` 需要读数族以它所读的载体自身为指标（[`claimsIncomplete`]）。"变化、演进、有限切面"三者合起来推不出其中任何一个。
>
> 〔落地后可加〕四柱共用一个算子 `Gfp (guardBoxOp R T)`（`T` 之内在关系 `R` 下封闭的最大部分）：`R` 取步进即存续核，`R` 取"同一纤维"即经窗可读的最佳可靠证书。经窗 `q` 可读的精确存续证书存在，当且仅当存续核在 `q` 的纤维上闭合；这对每个可读守卫都成立，当且仅当被窗合并的状态有相同的可观察未来。

Heading `:28` and `:34`: "从变化、演进与有限切面必然长出的「元」结构" → "一个算子，四处发问：各带前提的「元」律".

**`docs/BREAKTHROUGH.zh.md:51–53`.** Unsupported: "`3` 个不可约母结构 … `[模内已证]`". Nothing in Lean
counts genera, and "3" is a regrouping of the same atoms as the "4 laws".

> `[论证]` 同一张十四原子表可按类分成四律，也可分成三属（把 `迭` 的"动·施"并入 `境`，"迭·量"并入 `衡`）；两种分法都不是定理。

**`docs/KERNEL.zh.md:28`.** Unsupported: "四条正交母柱".

> 经轴归为四个问题（`P1`–`P4`）：`P1` 与 `P2` 是同一个算子用在两种关系上（同纤维、单步），`P3` 与 `P4` 是对这样一个三元组的两种操作（并置、扩展）；两道不可推边界是 `P1` 的特例。

**`docs/ONTOLOGY-100.zh.md:30`.** Status word wrong: the categorical skeleton is marked `[模内已证]`.

> `[论证]`；Lean 里已有的是它在谓词层的一段：沿任一观察窗 `q` 的 `∃_q`（`fiberDecode`）、回拉与 `∀_q`（`BestSound`），以及步进关系与同纤维关系共用同一个 `Gfp (guardBoxOp R ·)`。Grothendieck 构造、松弛结合与分级尚未形式化。

**`docs/ONTOLOGY-100.zh.md:41`.** Unsupported: "14 枚本体原子删一即不可约".

> 以下 `14` 枚是本体语言的生成元 `[论证]`；其中四条分离已由有限零公理反模型证成 `[模内已证]`：`量` 的加法不由序决定，`施` 不由 `动` 决定，`称` 需要严格分层，`愿` 落在动力学读不到的纤维上。

**`docs/ONTOLOGY-100.zh.md:103`.** Exceeds: "若同时满足 P1–P4 … 则涌现 … 无限纵向迭代".

> 一族微 `子` 若满足 `P1` 闭蕴、合池 `耗不逾补` 与耦合可贯，则其合成体又是一个 `Zi`，且从底线之上出发永不跌破合池底线（充分性构造；两级布尔实例各验一次）。现陈述把图册条件直接写进了步进与守卫，`提格` 只是两个层号的比较，守住的是"不越界"而非"持续运行"。

**`docs/ONTOLOGY-100.zh.md:105`.** False as stated: "三柱缺一，大 `子` 必败".

> 三个零公理反模型各缺一柱：缺 `P1` 时宏观 `象` 不存在；缺 `P2` 时每条运行有限步即止（按现定义，起点仍可在存续盆内）；缺 `P3` 时存续盆为空，因为图册条件写在守卫里。

After landing §4, the last can become the stronger and true: "把存续取为'守卫且可再走一步'之后，三个反模型各使结论失败".

**`ScaleUnit.lean` docstrings (1169–1172, 1534–1536, 1585–1588)** say the same things as `:103`/`:105`
and need the same wording.

---

## 11. What I could not settle

1. **A symmetric four-component theorem.** I found none in which P4 is a working premise, and I gave a
   reason (P4 quantifies over targets for a fixed self-indexed family; P1–P3 quantify over certificates
   for a fixed target). That is a reason, not an impossibility proof.
2. **The tower statement** (strict dissipation and conservation ⇒ no last level) is argued only, and
   needs a conservation law that `Zi` lacks. Whether to add one is a design decision.
3. **Units that choose.** For a controlled unit the operator alternates (`guardOp`, `WinningBelief`).
   Whether the exactness iff of §2.2 and the `ReachLift` iff of §2.3 have equally clean forms there I did
   not work out; `winningBeliefIffSafePolicy` suggests the belief construction is the right carrier. This
   is the dossier's M9 and decides whether the mother operator is `𝒦(R, T)` or its alternating form.
4. **The exact condition for the kernel of continued operation to be readable** (end of §2.3) is argued,
   not compiled.
5. **M11** is argued from standard mathematics; I did not write the transport-generated atlas in Lean.
6. **Partition refinement as one theorem** (P1 × P4 (iv)): the four existing pieces fit, but
   `minimalCausalQuotientUniversal` is stated for a deterministic system with interventions and `eval`,
   and I did not check that its `CausalEquiv` is the limit of "split, then refine" for a general
   `Process`.
7. **The 14 atoms.** I read the four witnesses and nothing else; there is no Lean object for the atom set,
   so "independent" cannot be tested. §2.1 points the other way for one pair (the Lean treats the window
   relation and the step relation uniformly).
8. **Intervention and persistence.** `channels` touches no persistence theorem in Core. Whether 施 belongs
   in the unity theorem (as the unit's own actions, which leads to item 3) or beside it, I leave open.
9. **The map between laws and pillars in §8** is my reading of the pages; the authors may intend another.

---

## 12. Scratch files (all under this directory; none inside the repository)

Run as `cd formal && lake +leanprover/lean4:v4.30.0-rc2 env lean <file>`; each took
under ten seconds; each was run once and passed.

| file | imports | contents | axioms reported |
|---|---|---|---|
| `Joint.lean` | `Dao.Core.Persistence` | §2.2, §2.3, §4 first two facts, descent with enabledness; term mode | none (12 `#print axioms`, all empty) |
| `Open.lean` | `Dao.Core.Openness` | `unfoldsStageNeedsMembers`, `noUnfoldsOnListedCarrier` | `propext`, `Quot.sound` (from `omega`; truth check only) |
| `Glue.lean` | `Dao.Core.ScaleUnit` | gluing iff flat-closed; diagonal as one-patch holonomy; glued process; Möbius deadlock | none |
| `Pipeline.lean` | `Dao.Core.ScaleUnit` | `persistencePipeline`; `brokenPillarTwoSafeDeadlock` (uses `decide`, `rcases`, `subst`) | none |

Absolute paths:
`lean/pillars-Joint.lean`,
`lean/pillars-Open.lean`,
`lean/pillars-Glue.lean`,
`lean/pillars-Pipeline.lean`.
