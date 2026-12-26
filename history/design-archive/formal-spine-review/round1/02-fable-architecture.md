# The Lean spine for the long horizon: unit, criterion, mother laws, shape

Round 1, lens "arch". 2026-12-11. Read-only on the repository; nothing in `theories` was touched.

**What this rests on.**
- Read whole: the dossier `SPINE-REVIEW.zh.md`; reports 01 and the mother-theorem sections of 02, 03, 09; `ONE-WEN.zh.md` §1, §4; `Dao/Core/{Meta, Observation, Unfolding, Boundaries}.lean`; the kernel sections of `Persistence`, `Composition`, `Openness`, `ScaleUnit`, `GroupFactorization`, `SurgicalIntervention`, `CausalPosetAndFeedback`, `Witnesses`; the anchor registry and its gate; `tools/depgraph.lean`.
- Not read: Rank 1–3 sources beyond three signatures (`mechanisticPrefixNeverCertifies`, `memSelfGenIffPpe`, `winningBeliefIffSafePolicy`). What I say about Rank 1–3 leans on the reports.
- **Checked in scratch** (three files, each one run of `lake env lean` against the built oleans):
  - `MotherA.lean` — 21 statements against the real `Dao.Core` definitions, Core style (term proofs, no `simp`/`omega`/`decide`/`funext`/`propext`); `#print axioms` reports no axioms for every one.
  - `MetaB.lean` — four small meta programs run on real declarations of the compiled environment (about 150 lines in all).
  - `UnitC.lean` — the unit pattern on the fishery; the two truth checks there use `omega` (so they depend on `propext`, `Quot.sound`; scratch only).
- Everything else is **argued**. Each signature below carries one of the two words.

---

## 0. The answer in brief

1. **The reading is right, and Lean already has the calculus it asks for.** A 境 is a context (a telescope of carriers and premises); a 理 is a term of a Π-type over it; 辨认 is application, and the map is the argument list; what is missing is the list of unsolved goals. Each defect the review found is a place where the library went around that calculus: a tag where an application belongs, a conjunction where a composition belongs, two carriers for one witness, prose where a converse belongs.
2. **The unit is not "a structure".** It is: *a law with a minimal 境, whose derived results are applications of it, each of a declared kind (sub-law, witness, countermodel), with the kind checked from the proof term.* Name the 境 as a structure only when it is shared, instantiated, or mapped. The library already has named 境 (`ContractiveSublevel`, `ScaleTube`, `VSimulation`, `Unfolds`, `ViabilityCert`); `ContractiveSublevel` has no instance anywhere while its invariance is hand-proved five times. So the form was never the problem; the missing piece is the check.
3. **A conjunction is a theorem only when it is an equivalence in disguise or the unfolding of one notion.** Everything else is a product of laws and should be stated as separate laws. A real combined theorem is a *composition*: one mechanism's conclusion is consumed as the other's premise, and the single conclusion fails when either mechanism's key premise is dropped.
4. **Six mothers, not fourteen.** Four exist (`K0` kernel, `K1` factorisation, `K4` gluing ⇒, `K5` diagonal); two are new and checked (`K2` transfer ⇔ simulation; `K3` comparison with the order dual). M2, M3, M5, M6, M9, M12 are corollaries or instances, most of them checked as such; M8, M10, M14 are identifications of parallel primitives, not laws; M11 needs a tighter 境 than `HorizonAtlas`; M13 is a seam.
5. **P1 and P2 are one construction at two relations.** `Kernel R G := Gfp (guardBoxOp R G)` is the best sound certificate when `R` is indistinguishability and the invariance kernel when `R` is the step relation. The library proves this (`BestSound`, `soundForIffPostFixed`) and never uses it. That object, and `K2`, are the formal content the four-pillar telling has been asking tags to carry.
6. **Most of what 懂 and 说 need is mechanical and cheap**: used premises, premise-connected groups of conjuncts, structure fields actually touched, pass-through versus constructed premises at an application, the goals left after `apply`, and the generated statement "premise *i* cannot be dropped". All six ran in scratch. What is not mechanical: necessity itself (needs a model), and which law is most worth saying (no theorem ranks laws; that is `独 ⊭` applied to the library).
7. **Order.** Additive first (new mothers, new attributes in report mode); then re-prove existing instances *in place* with name and statement unchanged, which cannot break an anchor or a Wen port; only then split staples and move modules, behind aliases. The Wen port should take mothers first and stop copying theorems from the four modules that hold most anchors and most renames.

---

## 1. Is the reading right

Yes. Four sharpenings, each with its Lean evidence.

### 1.1 The dictionary

| Ren's term | In Lean | Already there |
|---|---|---|
| 境 | a telescope `(x₁ : A₁) … (hₙ : Hₙ)`; when named, a `structure` | implicit in every theorem |
| 理 | a term of `∀ 境, C` | `theorem` |
| 道理 = 理 + 境 | the closed term; its type holds both | so a Lean theorem is never a bare sentence in Ren's sense: the 境 is inside the type. What can be bare is the *telling* |
| 辨认 | application `L a₁ … hₙ`; the arguments are the map | kernel-checked |
| 缺什么 | goals left after `apply L` | elaborator |
| 重建境 | the premises the proof term uses | readable off the term |
| 移境 | a model of all premises but one in which `C` fails | the three `ParamIndep` countermodels |
| 境的边 | the converse: proved, refuted, or open | iff statements |
| 说 | forward search over laws whose premises unify with the present context, then a choice | search is mechanical; the choice is not a theorem |

### 1.2 Each finding as a 境 defect, and what catches it

| Finding | 境 reading | Mechanism | Status |
|---|---|---|---|
| unused hypothesis (`openLocusNotSilentUpgrade._hOpen`) | stated 境 wider than used | bound variable absent from the normalised proof term | **checked**: reported `[_hOpen]` |
| stapled conjunction (`ziComposeEmergesMacroZi`) | product of 境 with no map | conjuncts × premises incidence; count connected groups | **checked**: 5 leaves, 4 groups, one leaf uses no premise |
| nominal `@[refines]` (`ziCoherenceIffYunNoSplit → agreeRefutesClosedCert`) | recognition claimed, no map given | target absent from proof term | **checked**: "NOT applied" for three nominal links |
| rename (`agreeRefutesExactClassifier`) | the same 境, the same 理, a second name | law applied at the head, every premise passed through | **checked**: 4 passed, 0 constructed |
| fishery | witness outside its own 境 | carry the domain in the situation; the split must be a term of it | **checked**: `SplitIn fisherySplit …` has no term; on the feasible set `2 ≤ source ↔ store ≤ 1` |
| doc "iff" over a one-way theorem | misstates where the 境 ends | every `⇒` ships its converse status | argued (K2 gives the true iff for the ONTOLOGY-100:81 case, checked) |
| conclusion in the premises (`runtimePassRefinesKernelViability.hClosed`) | the instance did not construct the situation, it assumed it | pass-through count at the application | the measurement is **checked** on eight other declarations (2.4); not run on this one |
| toy as law | a witness told as a law | kind tag: closed term of a situation = witness | argued |

### 1.3 Four things the reading needs added

**(a) Used is not necessary.** `lateMarginBreach` uses `hInit` in its proof (the tool reports all three premises used), and report 01 is right that it is not needed. "Which premises were used" is a property of a proof and is mechanical. "Which premises are needed" is a property of the statement and takes a countermodel. 懂 needs both, and they must not be confused: an unused premise is certainly unnecessary; a used one may still be.

**(b) A named 境 can be too wide exactly as a hypothesis list can.** `ziViableBasinKeepsFloor` takes a `Zi` (12 fields) and touches 2. `ziComposeEmergesMacroZi` takes a `CoupledZiWeb` (18 fields); its proof projects 8 directly and passes the web whole to four other declarations. Bundling moves the unused-hypothesis defect one level down, where the unused-variable linter cannot see it. So "the unit is a structure" is wrong as it stands; the rule has to be about the *smallest* situation.

**(c) A named 境 that nobody is made to construct is not recognised.** `ContractiveSublevel` and `ScaleTube` are exactly the proposed pattern (situation as structure, law over it, `ScaleTube.toContractiveSublevel` as an instance-as-term) and the dossier counts zero instances and five hand proofs of their conclusion. Form does not produce recognition. A check does.

**(d) The domain is part of the 境, and `FiberSplit` has none.** `FiberSplit proj P` quantifies over the whole type. `Observation` already has the relative form (`judgeAlikeOn`, `mergedRefutesJudge` carry `D : S → Prop`) but the bus everything is routed through does not. The fishery is the symptom: its optimisation runs on `source + store = 3`, its blindness is proved over all allocations. The same hole is why `验 ⊭` could be told without its admitted trajectory class. Fix at the root: the split situation carries `D`, or the carrier is the subtype.

---

## 2. The unit

### 2.1 Definition

One unit of the library is a **law** together with its links:

- **Law.** A theorem whose 境 is minimal for its proof: every propositional premise occurs in the proof term; if a premise is a structure, the proof touches every field of it or the law is restated over the smaller structure.
- **Sub-law** (子理). A theorem whose proof is the law applied to a situation it *constructs* from narrower premises. At least one premise of the law is built, not passed through.
- **Witness** (例). A closed term of the situation (no premises), hence a closed instance of the conclusion. It shows the 境 is inhabited. All parts of one witness live on one carrier.
- **Countermodel** (界). A closed term of "all premises but the *i*-th, and not the conclusion". Its statement is generated from the law, so it meets every other premise by construction.
- **Seam** (接缝). A theorem that applies two laws so that one's conclusion is the other's premise.
- **Alias.** A second name. `abbrev`/`alias`, never tagged, never counted.

Nothing else carries a tag.

### 2.2 Structure or plain hypotheses

Plain theorem by default. A telescope is already a 境; naming it buys nothing for a single-use lemma and costs an indirection.

Name the 境 as a structure when one of these holds:
1. two or more laws are stated over it;
2. terms of it are built and passed around (witnesses, sub-laws);
3. there are maps between situations that laws should travel along (forgetting, product, pullback) — in Lean, `extends` gives the forgetful map as a projection, so "a law over the parent applies to the child" is `L child.toParent` and is again an application.

When named:
- **Prop-valued mixin over explicit carriers**, as `Unfolds same f φ : Prop` and `ViabilityCert P guard K : Prop` are. The carriers stay visible in the type, so two laws about the same system visibly share it. Data-carrying bundles (`Zi`, `CoupledZiWeb`, `ContractiveSublevel`) hide the carrier and invite width.
- **Small.** A law takes the smallest structure whose fields its proof uses. `Zi` should be three mixins over one `Process`: a horizon (`K1`'s situation), a ledger (`K3`'s), a guard (`K0`'s).
- **A `Type`-valued structure for split pairs and other witnesses** where the data should be inspectable, with the domain inside it:

```lean
-- checked in scratch (UnitC.lean), no axioms
structure SplitIn {S : Type u} {Q : Type v} (D : S → Prop) (q : S → Q) (P : S → Prop) where
  good : S
  bad : S
  goodIn : D good
  badIn : D bad
  merged : q good = q bad
  holds : P good
  fails : ¬ P bad

theorem SplitIn.noExactReadOff (w : SplitIn D q P) :
    ¬ ∃ d : Q → Prop, ∀ s, D s → (P s ↔ d (q s))

def fisheryUnrestricted :
    SplitIn (fun _ => True) (fun o : FisheryPlace → Nat => o .store) (fun o => 2 ≤ o .source)

-- an instance is an application; Lean checks the statement is the law's at that term
theorem fisheryUnrestrictedBlind :
    ¬ ∃ d : Nat → Prop, ∀ o : FisheryPlace → Nat, True → (2 ≤ o .source ↔ d (o .store)) :=
  fisheryUnrestricted.noExactReadOff

-- checked in scratch with omega: on the domain the optimisation runs on there is no term
theorem fisheryFeasibleHasNoSplit
    (w : SplitIn fisherySplit (fun o : FisheryPlace → Nat => o .store) (fun o => 2 ≤ o .source)) : False
theorem fisheryFeasibleDecoder (o : FisheryPlace → Nat) (h : fisherySplit o) :
    2 ≤ o .source ↔ o .store ≤ 1
```

- **Never a type class.** A state space has many observations, many guards, many ledgers; none is canonical. Instance resolution would choose the map silently, which is the opposite of 辨认.

### 2.3 What `@[pillar]` and `@[refines]` become

Today: 208 `@[pillar]` tags, 109 `@[refines]` links whose only check is that the target name exists.

| New attribute | On | Checked at declaration time, from the proof term |
|---|---|---|
| `@[mother K]` | the six mother laws and their named faces (about a dozen declarations) | no unused premise; a sharpness record for each premise (2.4); at least two `instance_of` consumers on different carriers (gate, at phase end) |
| `@[instance_of M]` | sub-laws | `M` occurs applied in the proof; at least one propositional premise of `M` is constructed, not an own hypothesis passed through; if every one is passed through and the head is `M`, error "this is an alias" |
| `@[witness S]` | closed terms | no premises; type is an application of `S` or of a law over `S` |
| `@[sharp M i]` | countermodels | type is definitionally `necessity% M i` |
| `@[seam M₁ M₂]` | compositions | both applied; one premise-connected group; see §3 |
| `@[recovers M]` | Rank ≥ 1 laws with a zero-error case | statement is an `↔` one side of which is `M`'s notion on `M`'s own objects (this is what M14 asks of the ε-surgical quotient) |
| `@[standalone "why"]` | results that are honestly independent | nothing; the string is the record |

**Pillar becomes derived.** A declaration's pillar is the pillar of the mothers it reaches through `instance_of` edges. A declaration reaching two mothers is, by that fact, a cross-pillar result; the count of those is the honest measure of 贯通. During migration `@[pillar P k]` stays as syntax and is checked against the derived value; afterwards it is only on mothers.

**`@[refines X]`** is replaced by `instance_of`, `recovers` or nothing. Of the 109 present links the dependency pass found 69 with a direct use, 11 indirect, 29 with no path. The 29 either get re-proved as applications or lose the tag.

### 2.4 Three strengths of enforcement, and which to use where

1. **By construction.** The proof *is* `M situationTerm`, and the kernel checks the stated conclusion against `M`'s. This is the default for sub-laws and witnesses and needs no gate. (`realizedQuotientExistsIff` re-proved this way from the indexed mother, checked: the proof is the single application `factorsThroughSectionIff q sec hBack (fun s a => q (next s a))`.)
2. **By attribute.** For what the kernel does not look at: that the application is not a pass-through, that no premise is unused, that a countermodel has the generated type. A `ParametricAttribute` handler runs after type checking and has the value; `Dao.Core.Meta` is already allowed to import `Lean`. Cost: one traversal of one term, paid inside `lake build Dao.<Module>` — which fits the machine rule that a change runs only its own module's compile.
3. **By gate over the graph.** For global facts: every tagged declaration reaches a mother; every mother has two consumers on different carriers; no import is unused; the index for 说 (§5) is regenerated. `tools/depgraph.lean` already reads only oleans in about half a minute; add four columns to it. Run at phase end with the full suite.

What the attribute checks were run on in scratch (`MetaB.lean`, **checked**):

```
agreeRefutesExactClassifier ⟶ agreeRefutesClosedCert: applied (at the head: true); passed through 4, constructed 0
noCutImpliesSelfRefitClosureWall ⟶ agreeRefutesClosedCert: applied (at the head: true); passed through 4, constructed 0
ParamIndep.notEntails ⟶ Closed.notEntails:           applied (at the head: true); passed through 1, constructed 3
prefixMonitorRefutesClosedCert ⟶ agreeRefutesClosedCert: applied (at the head: true); passed through 3, constructed 1
ziCoherenceIffYunNoSplit ⟶ agreeRefutesClosedCert:   NOT applied in the proof
ziComposeEmergesMacroZi ⟶ neutralPairGfpViability:   NOT applied in the proof
endogenousSigmaGenesis ⟶ gapUnsaid:                  NOT applied in the proof
dynamicXiangExistsIffYunClosed ⟶ realizedQuotientExistsIff: applied (at the head: false); passed through 1
```

The first two are aliases, the third and fourth are recognitions, the next three are nominal, the last applies its law under a bridge. That is the review's reading of the same eight, obtained from the proof terms.

Limits of the prototype, so nobody leans on it too far: it looks at top-level premises only (it missed `_hRef`, which is bound inside a conjunct); a proof that ends in a `match` is one opaque leaf; a structure passed whole to another declaration is reported as such and not followed; `apply` unifies only the conclusion.

---

## 3. When a conjunction is a theorem

### 3.1 The splitting test

Write `A₁ ∧ … ∧ Aₙ` as *n* theorems, each with only the premises its own proof uses. If nothing is lost, it was a staple — with two exceptions, which are the only legitimate conjunctions:

- **(E1) An equivalence in disguise.** The parts are the two directions of one characterisation, or a positive and a negative on the same observable under one varied premise ("with `h`, `A`; without `h`, `¬A`" is `A ↔ h` on the shared 境). State it as an `↔`, or as a dichotomy that names the varied component.
- **(E2) The unfolding of one notion.** Sound and complete; is a certificate and is the largest (`kernelLargest`); exists and is unique. Then the conjunction is the introduction form of a definition and should be stated as that definition applied (`IsX obj`), which also names it for the index.

A conjunct whose proof is another conjunct plus one step (`neutralPairGfpViability`'s second, `optimumEndsBeyond`'s `¬ active`) is neither: it is a corollary and is stated separately or not at all.

### 3.2 What a combined theorem is instead

A composition. Law `A` over 境₁ yields a conclusion that is *the* premise law `B` needs in 境₂, and the result is one statement that neither 境 yields alone. Three conditions, the first two mechanical:

1. **Shared carrier, typed.** Both mechanisms act on the same term (the same `Process`, the same `q`), not on two models that share a name.
2. **One premise-connected group** in the incidence of conjuncts and premises, or a conclusion that is not a conjunction at all.
3. **Each mechanism is load-bearing for the single conclusion**: there is a countermodel in which mechanism `A`'s key premise is dropped, everything else holds, and the conclusion fails; and likewise for `B`. This is Codex's finding 8 turned into a requirement ("would the proof survive removal of the mechanism named in the title?").

### 3.3 The mechanical half, run

**Checked** (`#jing` in `MetaB.lean`):

```
ziComposeEmergesMacroZi     premises 7; conjuncts 5; premise-connected groups 4
    [11] [12] use [hP4Lift]      [21] uses []
    [221] uses [hSection, hP1Dyn, hP1Guard]      [222] uses [hP2Net, hP3Glue, hInitFloor]
wideningRefinesSeparates    conjuncts 4; groups 2     ([1] uses only hRefines)
monitorPlantEarlySavesVsBlindCollapse   conjuncts 7; groups 2   (channel 1 | channel 2)
optimumEndsBeyond           conjuncts 3; groups 1     ([22] is joined to the rest only through `mem`)
agreeRefutesClosedCert      conjuncts 3; groups 1     (all use hAgree, hClosed)
```

Reading:
- More than one group is a staple *or* an (E1) contrast. `monitorPlantEarlySavesVsBlindCollapse` is meant as a contrast (same plant, different information, opposite reserve outcome); its two halves share only carriers. The gate should therefore *flag* multi-group conjunctions and require the author to either split or declare the contrast and name the varied component. For this theorem the honest restatement is the dichotomy on one plant: "the monitor's verdict before `tDead` decides whether the floor holds at `tDead`".
- One group is necessary, not sufficient. `optimumEndsBeyond` passes with a link through a membership fact. A reviewer applies 3.1.
- `ziComposeEmergesMacroZi` is the clearest case in the library: four 境 on one carrier, each premise labelled with the pillar it "supplies" and used for exactly one conjunct. It names the four pillars and composes none.

### 3.4 One real seam, to show the shape

**Checked in scratch**, no axioms (dossier M12):

```lean
theorem openUnfoldingNoBoundedRank {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
    {φ : Nat → A → A → B} (U : Unfolds same f φ) (moves : Moves same f)
    (rank : Nat → Nat) (hMono : ∀ k, rank k ≤ rank (k + 1))
    (hDetect : ∀ k, rank k = rank (k + 1) →
      ∀ g, Says same (φ (k + 1)) g → Says same (φ k) g) :
    ¬ ∃ N, ∀ k, rank k ≤ N
```

Proof: `BoundedRankChain.stabilizes` gives a `k` with `rank k = rank (k+1)`; `hDetect` turns that into "stage `k+1` says nothing new"; `Unfolds.neverReturns` refutes it. One conclusion; the first law's output is the second's input. Both mechanisms are load-bearing (**argued**): drop `Unfolds` and take a constant `φ` with constant rank — premises hold, rank is bounded; drop `hDetect` and take the library's own `unfolding` with `rank := 0`.

---

## 4. The mother laws

### 4.1 What earns the name

Report 01 finding 14 is the warning: `respectingReadsAlike` is called the Mother Theorem, is two function applications, and `Closed.notEntails` is routed through it with a `Bool.casesOn` encoding that hides a one-line proof. Generalising downward can produce a calling convention instead of a law. A mother must:

1. be an equivalence or a universal construction, so that it says where its 境 ends;
2. have at least two instances on different carriers that *construct* its premises;
3. not be an application of another mother.

By (1) `agreeRefutesClosedCert` is not a mother: it is the contrapositive of `readsOffIffFibers` at a split. By (3) M2, M5, M6 are not.

### 4.2 K0 — one kernel, indexed by a relation

**Exists** in pieces (`gfpFixed`, `gfpGreatest`, `postFixedGuardBoxOpIff`, `gfpStepViability`, `BestSound`, `kernelIffGfp`/`kernelIffCert`/`kernelStepIff`). New: the name, and the faces for an arbitrary relation. **Checked in scratch**, no axioms:

```lean
def Kernel {S : Type u} (R : S → S → Prop) (G : S → Prop) : S → Prop :=
  Gfp (guardBoxOp R G)

theorem kernelIffReach (R : S → S → Prop) (G : S → Prop) (s : S) :
    Kernel R G s ↔ ∀ t, relClosure R s t → G t

theorem kernelIffCert (R : S → S → Prop) (G : S → Prop) (s : S) :
    Kernel R G s ↔ ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R K

theorem kernelUnionIffCert (R₁ R₂ : S → S → Prop) (G : S → Prop) (s : S) :
    Kernel (fun a b => R₁ a b ∨ R₂ a b) G s ↔
      ∃ K : S → Prop, K s ∧ (∀ a, K a → G a) ∧ Closed R₁ K ∧ Closed R₂ K

theorem kernelKerIffFibre (q : S → Q) (G : S → Prop) (s : S) :
    Kernel (fun a b => q a = q b) G s ↔ ∀ t, q s = q t → G t

theorem kernelExactIffReadsOff (q : S → Q) (G : S → Prop) :
    (∀ s, G s → Kernel (fun a b => q a = q b) G s) ↔ ∃ d : Q → Prop, ∀ s, G s ↔ d (q s)

theorem reachIffRelClosure (P : Process S A) (s t : S) :
    Reach P s t ↔ relClosure (stepRel P) s t
```

What it says. Take `R` to be "the observer cannot tell `a` from `b`": `Kernel R G` is the best sound certificate for `G` (this is `BestSound`, which report 01 lists as never referenced outside its own file). Take `R` to be "the system can step from `a` to `b`": it is `ViabilityKernel` (`kernelIffGfp`). Take the union: it is the largest set that is invariant *and* readable — what can be certified for ever from what is observed. A system is blind to its own danger at `s` exactly when `s` is in `Kernel step G` and not in `Kernel (step ∨ ker q) G`. That is one formal object for "在哪里对自身危机失明", and it is three lines away from what is already compiled. `winningBeliefIffSafePolicy` at Rank 1 is its controlled form (a policy that reads observations only); the invariance form belongs in Core beside it (**argued**: the comparison of the two is not written).

`reachIffRelClosure` is the reachability unification report 01 asked for: `Unfolding.Reach` and `Persistence.relClosure` are the same relation, so `WriteReach`, `EdgeReach` and the hand-rolled rollouts have one thing to be equal to.

Two things K0 does not give and should say so:
- **Invariance is not running.** `ViabilityKernel` holds vacuously at a deadlock (the dossier's `(1,3) → (0,2)` in the P2 failure web). Productive persistence is `Kernel R (fun s => G s ∧ ∃ t, R s t)`. An infinite `Run` out of it needs a selection function or dependent choice; under the zero-axiom rule state it with a given `next` (**argued**).
- **Control.** `Process` merges choice and disturbance. A controlled operator `fun K s => G s ∧ ∃ a, (∃ t, step s a t) ∧ ∀ t, step s a t → K t` is monotone and gets its three faces from `gfpFixed`/`gfpGreatest`. This is all of M9: a definition and three applications, not a new theorem (**argued**).

Instances and what each supplies:

| Existing result | Supplies |
|---|---|
| `ViabilityKernel`, `Zi.ViableBasin`, `BestSound` | the relation (definitional) |
| `monopolarFlow…` (parts 2, 3), `faithfulFieldImageGuidesViableAction`, `frozenWorldTrivialReflexSuffices`, `coupledFeedbackPreservesHostGfp` | a set `K` and its two facts (`ViabilityCert`); today each re-derives through `gfpGreatest` |
| `CausalEquiv` | a different monotone operator (`causalBisimStep`); an instance of Knaster–Tarski, not of `guardBoxOp` |
| `WinningBelief`, `SelfGenSet` (Rank 1) | their operator and a proof it is the Core `Gfp` under `Set X ≃ (X → Prop)` (**argued**; they use Mathlib's lattice today) |

### 4.3 K1 — factorisation ⇔ constancy on fibres

**Exists**: `readsOffIffFibers`, `exactSummaryIffFibers`, `exactSummaryIffClosedFibers`, `realizedQuotientExistsIff`. New: the relative form and the indexed data-valued form. **Checked in scratch**, no axioms:

```lean
theorem readsOffOnIffFibers (q : S → Q) (D P : S → Prop) :
    (∃ d : Q → Prop, ∀ s, D s → (P s ↔ d (q s))) ↔
      ∀ s t, D s → D t → q s = q t → (P s ↔ P t)

theorem factorsThroughSectionIff (q : S → Q) (sec : Q → S) (hBack : ∀ k, q (sec k) = k)
    (f : S → I → V) :
    (∃ g : Q → I → V, ∀ s i, f s i = g (q s) i) ↔ ∀ s t, q s = q t → ∀ i, f s i = f t i
```

The index `I` is there so that no `funext` is needed. M2 is this law at `I := A`, `V := Q`, `f s a := q (next s a)`, **checked** as a literal one-term application. So M1 and M2 are one mother with two constructive faces: Prop-valued (the decoder is an `∃`, free) and data-valued (the decoder needs a section).

Instances and what each supplies:

| Existing result | Supplies |
|---|---|
| every "wall": `extractorBlindspotWall`, `boundedDepthDagParityWall`, `boundedHopCausalChainWall`, `nflOffSampleInvolutionWall`, `privateMonitoringFiberSplitWall`, `lowRankHeadNullspaceFiberSplit`, `oodFlatnessFiberSplitWall`, `zeroTvFiberSplitFloor`, and the ~40 uses of `agreeRefutesClosedCert` | a `SplitIn D q P` term: the readout, the domain, the pair. The combinatorics of the pair (the unread wire, the twin function) is the whole content; "no closed certificate, no decoder" is one shared corollary |
| `验 ⊭` | `q := tracePrefix · T`, `D :=` the admitted class, the pair from `streamPrefixSplit` (4.8) |
| `独 ⊭` | `q := Prod.fst` on `D × V` (`paramIndepIffClosed` already says this), the pair `(d, v)`, `(d, v₀)` |
| `surgicalQuotientExistsIff`, `dynamicXiangExistsIffYunClosed`, `passiveClosedRealizedIff`, `globalActionQuotientIffFiberConsistent`, `faithfulScratchpadQuotientIff`, the one-step part of `IsCausalQuotient` | `f` and the section. `DynamicXiang` and `GlobalActionQuotient` are one notion |
| `staticShieldingIffTwoLevelClosed` and the vertical lemmas | K1 along `p₂ ∘ p₁`; supplies surjectivity of `p₁` |
| `wideningRefinesSeparates` and its three downstream uses; `endogenousSigmaGenesis` | K1 at the paired readout `(q, r)`; supplies `r` and that `P` reads off the pair |

The flagship for `独 ⊭` should be `ParamIndep.entailsIffUniversal` (the dossier says so; it is the sharp form and already has its three countermodels). It is K1's "a closed law that entails `T` entails it on everything the relation reaches from where the law holds", at a relation whose reach from `(d, v)` is all of `{d} × V`.

### 4.4 K2 — every closed law transfers ⇔ the readout is a simulation

**New. Checked in scratch**, no axioms. This is the dossier's M4 with a third face, and M5 falls out of it.

```lean
-- functional form: readout q : X → S, ambient relation T on X, relation R on S
theorem lawTransferIffPathSim (q : X → S) (T : X → X → Prop) (R : S → S → Prop) :
    (∀ P : S → Prop, Closed R P → Closed T (fun a => P (q a))) ↔
      ∀ a b, T a b → relClosure R (q a) (q b)

theorem kernelTransferIffPathSim (q : X → S) (T : X → X → Prop) (R : S → S → Prop) :
    (∀ (G : S → Prop) (a : X), Kernel R G (q a) → Kernel T (fun c => G (q c)) a) ↔
      ∀ a b, T a b → relClosure R (q a) (q b)

-- relational form
def PathSim (T : X → X → Prop) (R : S → S → Prop) (Sim : X → S → Prop) : Prop :=
  ∀ a b s, T a b → Sim a s → ∃ s', relClosure R s s' ∧ Sim b s'

theorem pathSimIffClosedTransfer (T : X → X → Prop) (R : S → S → Prop) (Sim : X → S → Prop) :
    PathSim T R Sim ↔
      ∀ K : S → Prop, Closed R K → Closed T (fun a => ∃ s, K s ∧ Sim a s)

theorem pathSimKernelTransfer (hSim : PathSim T R Sim) (G : S → Prop) {a : X} {s : S}
    (has : Sim a s) (hs : Kernel R G s) :
    Kernel T (fun c => ∃ s', G s' ∧ Sim c s') a

-- process form, each half with its exact condition; the two alphabets may differ
theorem kernelPullbackIff (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ (G : S' → Prop) (s : S), ViabilityKernel Q G (q s) → ViabilityKernel P (fun c => G (q c)) s) ↔
      ∀ s t, Reach P s t → Reach Q (q s) (q t)

theorem kernelPushforwardIff (P : Process S A) (Q : Process S' B) (q : S → S') :
    (∀ (G : S' → Prop) (s : S), ViabilityKernel P (fun c => G (q c)) s → ViabilityKernel Q G (q s)) ↔
      ∀ s r, Reach Q (q s) r → ∃ t, Reach P s t ∧ q t = r

-- the dossier's M5, as a corollary
theorem kernelOfExactProjection {P : Process S A} {Q : Process S' A} {q : S → S'}
    (hpreserve : ∀ s a t, P.step s a t → Q.step (q s) a (q t))
    (hlift : ∀ s a r, Q.step (q s) a r → ∃ t, P.step s a t ∧ q t = r)
    (G : S' → Prop) (s : S) :
    ViabilityKernel P (fun c => G (q c)) s ↔ ViabilityKernel Q G (q s)
```

What it says. A subsystem's laws hold in the whole exactly when every step of the whole reads back as a finite path of the subsystem. Not a one-step square: a path. Macro safety pulls back to micro safety exactly when `q` carries reachable to reachable; micro safety proves macro safety exactly when `q` maps the micro reachable set *onto* the macro one. With the existing `projectionExactIff` (one-step exact ⇔ every finite trace exact) this is the whole theory of "摘要何时不切断贯通" for safety properties: preserve gives one half, lift gives the other, and each half has a converse.

Consequences for the present tree:

- **`ONTOLOGY-100.zh.md:81`** has its true iff. Codex's counterexample (subsystem toggles, ambient stutters) satisfies the path condition by reflexivity and fails the one-step square, as it should.
- **`writeIsolatedShuTransfersLaw` carries a wider 境 than it uses, in a way no tool sees.** `emb` and the retraction only pick the start state. **Checked**:

```lean
theorem readoutIsolatedTransfers (read : T → S) {stepS : S → S → Prop} {stepT : T → T → Prop}
    (hIso : ∀ t t', stepT t t' → stepS (read t) (read t')) :
    (∀ P : S → Prop, Closed stepS P → Closed stepT (fun t => P (read t))) ∧
    (∀ (G : S → Prop) (t : T), Kernel stepS G (read t) → Kernel stepT (fun c => G (read c)) t)
```

  The transfer holds at *every* ambient state, from the readout alone. `ShuEmbed`, the `(embed, proj, sectionEq)` of `OpenDimExtension`, and `CarrierBijection` are three section–retraction structures of which this law needs none.
- **`ziComposeEmergesMacroZi` has a statement to become**: `kernelOfExactProjection` along `macroHorizon`, plus K3 for the floor. Writing it forces the question the dossier flags — `hpreserve`/`hlift` are about *labelled* steps, so enabledness must descend with the update, and today `allowed` may vary inside a fibre. I have not attempted that proof; whether the present `CoupledZiWeb` satisfies `hlift` is **open**.

Instances and what each supplies:

| Existing result | Supplies |
|---|---|
| `writeIsolatedShuTransfersLaw`, `readoutIsolatedComp`, `readoutIsolatedOfModularWriteIsolated` | the one-step condition; a frame law (M10) is a way to produce it |
| `VSimulation.absorbingClosed`, `absorbingRadiusTransfer` | `Sim a s := near a s radius`; `PathSim` from `stepSim`, `nearMono`, `hAbsorb` |
| `ContractiveSublevel.closed`, `ScaleTube.*` | a simulation into the scalar system `r ↦ gain r + ε` on `V` (K3 analyses that system) |
| `neutralPairInvariant` and its floor dual | `q := storage` into `(V, ≥)`, resp. `(V, ≤)`: a Lyapunov function is a readout along which closed sets transfer |
| `emergentGraphCoheresOfFiberRespecting` | the congruence as `Sim` |
| `runtimePassRefinesKernelViability` | should supply a simulation from the runtime to the abstract system; today it assumes the closure (`hClosed`) |
| `rmsTrackingBallInvariant`, `multiEosIssStabilityTubeViability` (Rank 1–2) | a `ScaleTube` over `realOrderedScale` |

### 4.5 K3 — comparison, and the order dual

Pieces **exist** (`OrderedScale`, `sumPairedLe`, `storageStepLe`, `iterMapMono`, `iterMapLeOfAbsorb`, `VSimulation.traceSim`). New: the time-indexed form and the dual. **Checked in scratch**, no axioms:

```lean
def compose (g : Nat → V → V) : Nat → V → V
  | 0, r => r
  | n + 1, r => g n (compose g n r)

theorem comparison (M : OrderedScale V) (g : Nat → V → V)
    (hMono : ∀ i {a b : V}, M.le a b → M.le (g i a) (g i b))
    (e : Nat → V) (hStep : ∀ i, M.le (e (i + 1)) (g i (e i))) :
    ∀ n, M.le (e n) (compose g n (e 0))

theorem comparisonAbsorbing (M : OrderedScale V) (g : Nat → V → V) {radius : V}
    (hAbs : ∀ i {a : V}, M.le a radius → M.le (g i a) radius)
    (e : Nat → V) (hStep : ∀ i, M.le (e (i + 1)) (g i (e i))) (h0 : M.le (e 0) radius) :
    ∀ n, M.le (e n) radius

def dualScale (M : OrderedScale V) : OrderedScale V    -- same zero and add, order reversed
theorem dualRightCancellative (h : RightCancellative M) : RightCancellative (dualScale M)

theorem floorInvariantByDual
    (step : X → U → X → Prop) (out : X → U → Y) (storage : X → V) (supply draw : U → Y → V)
    (hRet : ∀ a u b, step a u b →
      M.le (M.add (storage a) (supply u (out a u))) (M.add (storage b) (draw u (out a u))))
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    (hRepl : ∀ a u, Allowed a u → M.le (draw u (out a u)) (supply u (out a u))) (floor : V) :
    Closed
      (DiscreteDissipative.allowedStepRel (M := dualScale M)
        ⟨step, out, storage, supply, draw, hRet⟩ Allowed)
      (fun a => M.le floor (storage a))
```

The last one is M6, and its proof is `neutralPairInvariant` applied on the dual scale with supply and draw exchanged. `OrderedScale` has no `zero ≤ a` axiom, so the dual is again an `OrderedScale`. Nothing new is proved: the "missing supply side" was one definition away. `ziRetentiveReplenishPreservesFloor`, `serialTracePreservesFloor`, the floor half of `ReservePool`; and `lateMarginBreach`/`concurrentDrainBreachesFloor` as its one-step contrapositive.

M7 splits in two. The order form above is Rank 0 and is what the five hand proofs share (each supplies `e`, the `g i`, monotonicity). The closed form for affine `g i r = ρ i * r + ε i`, namely `e T ≤ e 0 · ∏ρ + Σ_j ε j · ∏_{j<i<T} ρ i`, needs multiplication and lives at Rank 1 as the evaluation of `compose` (**argued**; Codex cites a discrete Grönwall lemma at `Dynamics.lean:702` that I did not read).

Also here: telescoping once (it is proved four times), `CommMonoid` as `OrderedScale` with `le := Eq` (`natEqScale` already models it), one `sum`.

### 4.6 K4 — gluing

**Exists**: `HorizonAtlas.globalIffPairwiseAgree`, `twistHolonomyRefutesGlobalSection` (⇒), `totalSafeIffNested`, `LinearSystem.notContradictsOfExchange`. `CoverSite` is a copy of `HorizonAtlas`.

The mother *situation* for P3 is the atlas: patches, each constraining a shared assignment, and the question whether one assignment satisfies all. The three obstruction laws (fixed-point-free holonomy; an annihilating linear combination; crossed context profiles) are three kinds of certificate for `¬ GlobalSection` and are not corollaries of each other. What is missing is that the second and third are not *stated* as `¬ GlobalSection A` for an atlas built from their data. Doing so gives P3 the formal object `Closed` gives P1 (**argued**).

M11 (the converse of holonomy) is a real theorem but not over `HorizonAtlas`: there `TransportStep.preserves` is only a necessary condition of admissibility, so a holonomy-fixed value need not extend. The converse needs a tighter 境 in which a patch's admissibility *is* its transport equations and transports have two-sided inverses. **Argued**, signature a proposal, not checked:

```lean
structure TransportAtlas (Claim : Type u) (Val : Type v) where
  Edge : Claim → Claim → Type w
  tr : {a b : Claim} → Edge a b → Val → Val
  back : {a b : Claim} → Edge a b → Edge b a
  backTr : ∀ {a b} (e : Edge a b) (x : Val), tr (back e) (tr e x) = x
  trBack : ∀ {a b} (e : Edge a b) (x : Val), tr e (tr (back e) x) = x

-- with Chain/hol as HolonomyChain/holonomy, base : Claim, path : ∀ c, Chain base c
theorem sectionIffHolonomyFixed :
    (∃ g : Claim → Val, ∀ a b (e : A.Edge a b), g b = A.tr e (g a)) ↔
      ∃ v : Val, ∀ loop : Chain A base base, loop.hol v = v
```

`twistHolonomy` and `gapUnsaid` share `Openness.Moves` ("an endomap with no fixed point") — the same refutation shape in P3 and P4. That is a shared premise, not a shared mother.

### 4.7 K5 — the diagonal

**Exists**: `gapUnsaid`, `fixedOfComplete`, `completeIffAlike`; `Unfolds` with `neverReturns`; the witness `unfoldingUnfolds`. This block is already the unit done right: a Prop-valued situation over explicit carriers, a law over it, a term of it. Leave it. Its instances (`claimsIncomplete`, the diagonal conjunct of `noUltimateStaticCodebook`, `sealedMapRefutedByDiagonalOpenness`, `fuelBoundedQuineVsLoebWall`) supply the family `ψ` and the moving map. `endogenousSigmaGenesis` is not one (it is K1 at a paired readout; the tool confirms it does not apply `gapUnsaid`).

### 4.8 M3 is K1 plus one instance — and the instance is the content

**Checked in scratch**, no axioms:

```lean
theorem streamPrefixSplit {A : Type} {a b : A} (hne : a ≠ b) (T : Nat) :
    FiberSplit (fun s : Nat → A => tracePrefix s T) (fun s => ∀ t, s t = a)

theorem finiteLogNeverCertifies {A : Type} {a b : A} (hne : a ≠ b) (T : Nat)
    (refutes : List A → Bool)
    (hSound : ∀ s : Nat → A, (∀ t, s t = a) → refutes (tracePrefix s T) = false) :
    ∃ sBad : Nat → A, ¬ (∀ t, sBad t = a) ∧ refutes (tracePrefix sBad T) = false

theorem noSplitGivesExactPrefixCert (prefixOf : Tr → Q) (D TailProp : Tr → Prop)
    (hNoSplit : ∀ s t, D s → D t → prefixOf s = prefixOf t → (TailProp s ↔ TailProp t)) :
    ∃ clf : Q → Prop, ∀ s, D s → (TailProp s ↔ clf (prefixOf s))
```

The second is the full `验 ⊭` in Core, on list prefixes (function prefixes would need `funext`), and its proof is `soundPrefixMonitorPassesBad` applied to the first. The third is the other side of the 境: on an admitted class with no prefix split, an exact prefix certificate exists. So the boundary is exactly: *finite logs cannot certify* ⇔ *the admitted class contains, for each `T`, two trajectories that agree to `T` and differ in fate*. That premise is what each per-module copy should have been made to supply; `epsQuotientNeverCertifiesEternal`'s `ε ↦ ε + 1` does not supply it, which is Codex's finding 5.

### 4.9 Disposition of M1–M14

| | Disposition | Status |
|---|---|---|
| M1 | **K1**, and the hub `Closed` under **K0** | exists; relative form checked |
| M2 | application of K1 (indexed, with section) | checked as an application |
| M3 | K1 instance + `streamPrefixSplit`; sharpness on the other side | checked |
| M4 | **K2** | checked; third face (kernels) added |
| M5 | corollary of K2; each half given its exact condition | checked |
| M6 | `neutralPairInvariant` on the dual scale | checked |
| M7 | **K3** order form; Rank 1 closed form | checked; argued |
| M8 | identification `tvDist = baseDist`; removes a parallel primitive, not a law | argued |
| M9 | K0 at a controlled operator: one definition, three applications | argued |
| M10 | one definition (`FramedAction`) replacing three; its consequence is a K2 premise | argued |
| M11 | **K4** converse, over a tighter situation than `HorizonAtlas` | argued |
| M12 | seam K3 × K5 | checked |
| M13 | seam at Rank 3: the attention weight enters the observation law, Wald's bound scales as `1/w_N` | argued |
| M14 | `@[recovers]` link: the ε = 0 surgical predicate on the Dirac kernel of `M.stepOf` ⇔ `ModularSurgicalQuotient` | argued |

---

## 5. What 懂 and 说 need from the Lean side

### 5.1 What each law ships

| For | The law ships | Form |
|---|---|---|
| 重建境 | a minimal 境 | no unused premise; over the smallest structure; checked by attribute |
| 移境 | for each propositional premise, a status: **sharp** (name of the countermodel), **constructive-only** (needed for the axiom-free proof, classically droppable: decidability, a section), **convenience** (known droppable; this is a ticket), **open** | `@[sharp M i]` theorems whose type is `necessity% M i` |
| 境的边 | for each `→`, the converse: **proved** (then state the `↔`), **refuted** (countermodel), **open** | same |
| 例 | at least one closed witness on one carrier | `@[witness S]` |
| 辨认 | its links | `instance_of`, `recovers`, `seam` |
| 说 | its shape key | generated (5.3) |

The model for all of it is the `ParamIndep` block: the law, the sharp iff, three countermodels, one per premise. That block should be the template, and its countermodels should have generated statements.

**Checked in scratch**: `necessity% L i` builds, from the type of `L`, the proposition "there are data meeting every premise but the *i*-th at which the conclusion fails". On `ParamIndep.cannotEntail`:

```
necessity% ParamIndep.cannotEntail 0 :
  ∃ D V law Target d v v₀, law d v ∧ ¬Target v₀ ∧ ¬¬∀ d' v', law d' v' → Target v'
necessity% ParamIndep.cannotEntail 2 :
  ∃ D V law Target d v v₀, ParamIndep law ∧ law d v ∧ ¬¬∀ d' v', law d' v' → Target v'
```

(binders flattened here for reading; Lean prints nested `Exists fun {D} => …`), and the first is proved by the data of the library's own `independentNecessaryCountermodel`, with no axioms. This is the memory note "a witness for 'this premise is needed' must meet every other premise, checked by program" made into a type: the countermodel cannot omit a premise because it does not write the statement.

### 5.2 What is cheap to extract from the compiled environment

All **checked in scratch** on real declarations, about 150 lines of meta code reading oleans:

1. **Premises the proof uses**, and those it does not.
2. **Conjunct × premise incidence** and the number of premise-connected groups.
3. **Structure fields the proof touches** (`Zi`: 2 of 12; `CoupledZiWeb`: 8 of 18 directly), and where a structure is passed on whole.
4. **Application shape**: is law `M` applied; at the head or under a bridge; which of its premises are passed through, which constructed.
5. **Recognition**: `apply M` against a goal; the remaining goals are what is missing. On the fishery sentence with `fiberSplitRefutesClosedCert`:

```
applies; still to supply (4):
  ⊢ FiberSplit ?proj fun s => 2 ≤ s FisheryPlace.source
  ⊢ Closed (fun x y => ?proj x = ?proj y) cert
  ⊢ Type ?u        ⊢ (FisheryPlace → Nat) → ?S₂
```

   The law applies; missing are the split and *which readout*. Note what that last line means for Wen: the sentence did not determine the map. Unification finds a map only when the conclusion pins it; otherwise the use of a law has to name it. "懂 = rebuild the 境 from the sentence" therefore puts a requirement on sentences, not only on the reader.
6. **Generated necessity statements** (5.1).

Already in `depgraph.tsv`: which definitions a statement mentions (so: which situations a law is about), and who uses whom (so: the instance order).

Not extractable: necessity (a model has to be found), minimal generality (`readoutIsolatedTransfers` is a strictly more general statement than `writeIsolatedShuTransfersLaw` and every field of `ShuEmbed` is used in the latter's proof), and whether a name tells its statement.

### 5.3 The index for 说

说 is: given a context, find the laws whose premises it meets, then choose. The first half is forward search and is mechanical; with six mothers and on the order of a hundred sub-laws, saturation is cheap. What the Lean side ships:

- **Shape key per law**: the head constants of its premise types and of its conclusion (`{Closed, SplitIn} ⊢ ¬∃ decoder`; `{Process, PathSim} ⊢ Kernel`). A discrimination tree over premise types answers "which laws could apply to a context containing these facts".
- **The instance order**: `M ⊒ L` when `L` is `instance_of M`. Given several applicable laws, the lowest ones are the most specific to the present 境.
- **Strength marks**: iff over implication; sharp over not-known-sharp.

The choice of the "most worth saying" is not a kernel notion and should not be made to look like one. The order above gives defensible defaults (most specific; exact; mentions the focus of the 境). The rest is a parameter, and by `ParamIndep.entailsIffUniversal` no law that ignores that parameter fixes it.

### 5.4 Toward the Wen side

A Wen-Core `立律` is a telescope and a conclusion: the same unit. Two consequences.

- ONE-WEN §4.4 plans one Lean bridge file per contract with a `↔` per law. If instances are applications on both sides, the bridge is needed **for the mothers only**; an instance bridges by applying the two bridged mothers to corresponding terms.
- The port copies statement shapes. Every staple and rename in the spine is being copied a second time (the dossier's §7). Six mothers plus the *constructions* of situations is a much smaller thing to port than 168 anchored theorems.

---

## 6. What does not fit

### 6.1 Results that are independent and should stay so

Tag `@[standalone]` with the reason; do not invent a mother for them.

- `coproductNotDerivableInIpcFromNegAndProd` (a five-element Heyting algebra; logic, its own file).
- `coprimePhaseHit`, Bezout, the pigeonhole and cycle lemmas (`revisitsWithin`, `hasPredecessorsIffReachedFromCycle`): arithmetic and combinatorics; they are *used by* instances as the construction of a split or a collision, which is their real connection.
- `leastOfRoom` / `optimaLackIffBounded` / `risingOptimumIff`: an order-theoretic characterisation of what optimising an observed family does to unobserved stock. It is the dynamics *behind* a P1 split, not an instance of K1.
- `totalSafeIffNested`; `LinearSystem.notContradictsOfExchange` (K4 situation, own certificates).
- `spacelikeDisjointFootprintsCommute`, `discreteSmallGainUniformBound`.
- `minimalCausalQuotientUniversal`: it *uses* K0 (a greatest fixed point), K1 and a pigeonhole bound; its terminality statement is its own.
- Rank 1: Welch, Dobrushin, the KL data-processing inequality, Donsker–Varadhan, Wald, Ville, the base-norm duality; the rational interval and stochastic soundness theorems; `cutMaskAndTaintPathMutex`. These are quantitative mathematics with Mathlib as their natural neighbour. What they owe the spine is `@[recovers]` at zero error where there is one, nothing more.
- `MultiEigenvalueEoS`: real analysis about a surrogate map. Its link is one `ScaleTube` term at the end.
- `QuantumExactSlice`, `DifferentialRing`: islands. Keep as examples outside the pillar map, or move beside whoever uses them.

### 6.2 Where I think the direction is wrong, or needs a limit, for a proof library

1. **Do not reify 境.** A type `Situation` with an interpretation function would be a second logic inside Lean, with its own substitution and its own bugs, and every law would be stated twice. Structures and Π-types are the 境 calculus. The reflective object, if Wen needs one, belongs on the Wen side with Lean as the judge.
2. **"A 道理 is never a bare sentence" is true of tellings, not of Lean theorems.** A closed Lean theorem carries its 境 in its type. The discipline the sentence asks for is that *documents* never quote a conclusion without its telescope, and that is best enforced by generating the telling from the statement, not by a rule in the library.
3. **Not every result is an instance, and forcing it makes fake mothers.** `respectingReadsAlike` is what that pressure produced. The three conditions in 4.1 are the guard. Principle 4 ("generalise downward") needs the rider: *the general statement must have content at its own level*.
4. **Sharpness for every premise cannot be mandatory.** Under the zero-axiom rule some premises are there for constructivity (decidable equality in `completeIffAlike`, the section in `realizedQuotientExistsIff`); their necessity is not refutable in Lean without choosing a logic. Hence the status **constructive-only**. And some countermodels are open problems. An honest `open` is better than a forced toy.
5. **"Most worth saying" is not provable.** See 5.3. The library should ship the order and stop.
6. **Witnesses are not second-class.** `sixUnitSeamLoopPlant`, the Möbius tricycle, `unfoldingUnfolds` are where a 境 is shown to exist. The complaint "toy as law" is about the telling. Tagged as witnesses, with the law they inhabit named, they are the part a reader can check by hand, and Codex is right that the six-unit plant is the best door into the project.
7. **The four pillars may not be the right cut.** By content, P1 and P2 are one construction (K0) at two relations with K2 between them; P3 is a constraint-satisfaction situation; P4 is the diagonal. Two of the four are closer to each other than either is to the rest. I would let the derived pillar (2.3) report what the links say and see whether the four-way tag survives.

---

## 7. Target shape of `formal/Dao`

### 7.1 Rank 0

| Module | Holds | From |
|---|---|---|
| `Meta` | the attributes of 2.3 and their checks; `necessity%` | `Meta` |
| `Arithmetic` | Nat/Int toolkit, Bezout/CRT, pigeonhole | `Arithmetic` minus §5 and aliases; number theory from `Composition` |
| `Unfolding` | `Process`, `Trace`, `Run`, `Reach`; one positive reachability; `reachIffRelClosure`; rollouts as `detProcess` | `Unfolding`; `WriteReach`/`EdgeReach` merged |
| `Kernel` **(K0)** | `Box`, `Closed`, `Gfp`/`Lfp`, `Kernel` and its faces, the union form, the controlled operator | `Observation` §1; `Persistence` §1 |
| `Factor` **(K1)** | read-off (relative), exact summaries, `SplitIn`, quotient dynamics, vertical closure, widening by a pair | `Observation` §2–3; the M2 family from `SurgicalIntervention`, `ScaleUnit` §2; the kernel lemmas of `CompoundDynamics`, `AttentionAndCompression`, `IntersubjectiveField`, `ImpermanentBecoming` |
| `Transfer` **(K2)** | `PathSim`, law and kernel transfer, exact projection, `VSimulation` | new; `Composition` §1; `GroupFactorization` §5; trace projection stays in `Unfolding` |
| `Scale` **(K3)** | `OrderedScale`, dual, one `sum`, telescoping once, comparison, `DiscreteDissipative`, `Network`, tubes | `Persistence` §2; `Composition` §1, §5; `ReservePool` |
| `Gluing` **(K4)** | one atlas, sections, holonomy, linear contradiction, nested profiles | `ScaleUnit` §3; `CoproductAndCovering` covering part; `Composition` §2 and `LinearSystem` |
| `Diagonal` **(K5)** | `Says`, `gap`, Lawvere, `Unfolds` | `Openness` §1–2 |
| `Boundaries` | the two `⊭` in full: `finiteLogNeverCertifies` with its admitted-class premise and the sharpness side; `entailsIffUniversal` as flagship; countermodels | `Boundaries`; monitor block from `Persistence` §4 |
| `Frame` | `FramedAction` as the one write-isolation; modular systems; surgical quotient | `CausalPosetAndFeedback`; `SurgicalIntervention`; `ZiWriteIsolated` |
| `CausalQuotient` | `CausalEquiv`, terminality, leverage threshold | `CausalCompression` minus `noUltimateStaticCodebook` |
| `LowerBounds` | parity wall, pointer chasing, NFL, basis determination — each a `SplitIn` construction | `AdaptiveHorizons` |
| `Optimum` | hidden-stock floor, closed-capture lock | `Observation` §4–5 |
| `Unit` | the macro unit as an application of K2 and K3 over three mixins | `ScaleUnit` §1, §4 |
| `Logic` | IPC and the `∨` undefinability | `CoproductAndCovering` logic part |
| `Witnesses` | terminal: one witness per situation, one countermodel per sharp premise, each on one carrier | `Witnesses`; the scattered `…Witness` theorems |

Twenty-two modules become seventeen, and the seven later modules (the dossier: 27 of 70 pillar tags with no new content) dissolve into `Factor`, `LowerBounds` and `Witnesses`.

Not placed, because I read too little of them to say: `GroupFactorization` §1–4 (the equivariant image factorisation; by the dossier's reading it is K1 for a function and would go to `Factor`), and `Openness` §3–6 (the tri-valued verdict, `OpenDimExtension`, endogenous genesis; the last is K1 at a paired readout).

**Moves out of Core**: the JSON wire mirror in `SituationOperator` and the focus-resolver correctness in `CoproductAndCovering` go beside Wen (`wen/proofs`), keeping `CarrierBijection` only if something still needs it after K2; `Arithmetic` §5 (`residualStackUniformFloor`) goes to Learning — and note the Wen port is waiting for exactly this theorem, whose statement the dossier shows degenerate (`m < k` forces every layer to be a translation); it should be restated before it is ported, not after. `DifferentialRing` leaves the pillar map.

### 7.2 Ranks 1–3

- Rank 1 works in Mathlib's own types (`dotProduct`, `stdSimplex`); the ~30 bridge lemmas for the private `eucDot`/`FinDist` go. M8 identifies the two distance worlds. `Synthesis` splits into sequential testing, repeated games, belief control. The affine closed form of K3 lives here. `QuantitativeLift` ships a `@[recovers]` for each notion it lifts (M14 is the missing one).
- Ranks 2–3 lose every boundary copy (7 + 7 in Learning, 2 + 2 in Alignment, 1 + 1 in `QuantitativeLift`); where a module has a real admitted class and a real split it states *that* as a `SplitIn` and applies `Boundaries`. Aliases with pillar tags go. The six "Vs" theorems of `Mechanistic` split; M13 replaces one of them.

### 7.3 Order

| Phase | Does | Changes a name or statement? |
|---|---|---|
| 0 | Fix the tellings that have counterexamples (dossier 3.1). Land the extraction as a *report* beside `tools/`. Give the port session three lists: port now (spine, §4 of the dossier); do not port (aliases and boundary copies — port the mother); hold (anything whose statement will change: the fishery, `ziComposeEmergesMacroZi`, `openLocusNotSilentUpgrade`, `residualStackUniformFloor`, the stapled "Vs" theorems) | no |
| 1 | Add `Kernel`, `Transfer`, the new faces of `Factor` and `Scale`, `SplitIn`, `streamPrefixSplit`, `finiteLogNeverCertifies`; add the attributes in report mode. Purely additive. `Core.lean` and `Test/Axioms.lean` are hotspots: one landing at a time | no |
| 2 | Re-prove existing instances **in place**: same name, same statement, proof becomes the application. The kernel certifies the statement did not move, so no anchor, no Wen copy and no README row can break. Tag `instance_of`; turn the check on per module as it goes green | no |
| 3 | Statement changes, one theorem at a time, each under a new name with the old name kept as a deprecated alias for a phase: split staples; state contrasts as dichotomies; move witnesses onto one carrier; drop unused premises; make `entailsIffUniversal` and `totalSafeIffNested` the flagships | yes, behind aliases |
| 4 | Module moves to 7.1, old modules left as import-only shims that re-declare the anchored names | paths, behind shims |
| 5 | After the port has drained: delete shims and aliases; pillar tags only on mothers; full build, `lake test`, axiom sweep, `cutover_verify.py --with-lean`, once | removals |

Phases 0–2 can run while the port runs. Phase 2 is the bulk of the gain and is the safe part.

### 7.4 What must not break while anchors are being ported

1. **Every name in `wen/spec/lean_anchor_registry.json` resolves**: 253 anchors, 168 of them theorems. The gate (`check_anchor_registry.py`) resolves names against declarations parsed from the `.lean` source text (so its docstring says; I did not read its parser), so an alias should be a textual declaration at the old full name; I would not rely on `export`.
2. **The statement of an already-ported anchor does not change under its name.** Nothing machine-checks a Wen law against its Lean anchor today (ONE-WEN counts zero checked correspondences; the gate checks names). A statement edited in place would leave the Wen copy silently describing a theorem that no longer exists. New statement, new name.
3. **Where the anchors are.** By module: `AttentionAndCompression` 28, `CoproductAndCovering` 23, `IntersubjectiveField` 21, `CompoundDynamics` 20 — 92 of 253, in the four modules the review found thinnest. `Observation`, `Persistence`, `Boundaries` together hold 18. The consumers with the most references are `compression_tree_v1.json` and `compound_dynamics_v1.json`. So the port has so far reached mostly for the layer that Phase 2 will show to be instances, and the kernel is barely anchored. Reversing that — mothers first — costs the port little now and saves it the second copy of every rename.
4. **Core stays Init-only and axiom-free**; `Test/Axioms.lean`'s module list is updated in the same landing as any new module (it already misses `MultiEigenvalueEoS`). Every scratch statement above marked "no axioms" was proved in that style for this reason.
5. **Import ranks**; the `core-isolated` build.
6. **No full build per step.** Phase 1 and 2 landings are `lake build Dao.Core.<Module>` plus the static gate; the full suite is Phase 5.

---

## 8. Open, and not checked

- Whether `CoupledZiWeb` can satisfy `hlift` of `kernelOfExactProjection` along `macroHorizon` (does enabledness descend?). This decides whether the macro-unit theorem survives as a statement about running systems or only about invariance.
- The K4 converse (`sectionIffHolonomyFixed`): argued on paper only; needs the tighter atlas.
- M13 needs joint convexity of the library's `klDiv` (which has `log 0 = 0`; the absolute-continuity side conditions will enter). Not read.
- The comparison between `kernelUnionIffCert` and `winningBeliefIffSafePolicy` (invariance versus control under partial observation): stated, not proved.
- The attribute checks were prototyped as commands, not as `ParametricAttribute` handlers; I expect no obstacle (the handler has the value after type checking) but did not run one, because an attribute cannot be defined and used in one file.
- The prototype's limits listed at the end of 2.4.
- I did not re-derive any of the dossier's Rank 1–3 findings.

Scratch files, all under `lean/arch-`: `MotherA.lean` (+ `MotherA.log`), `MetaB.lean` (+ `MetaB.log`), `UnitC.lean`.
