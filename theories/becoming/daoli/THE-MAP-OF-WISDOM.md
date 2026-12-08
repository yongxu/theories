# The Map of Wisdom (Mapping 道理)

[Home](../../../README.md) · [中文](THE-MAP-OF-WISDOM.zh.md) · [Formal Kernel](../KERNEL.md) · [Living Lenses](../LIVING-LENSES.md) · [Kernel Index](../results/KERNEL-INDEX.md) · [Wisdom Kernel](WISDOM-KERNEL.md) · [Daoli Rosetta](DAOLI-ROSETTA.md) · [Breakage Atlas](BREAKAGE-ATLAS.md) · [Daoli-Wen 2.0](DAOLI-WEN-FULL-MAP.md) · [One page](../ONE-PAGE.md) · [Alignment foundation](../ALIGNMENT-FOUNDATION.md) · [Tests](../../../TESTS.md)

*28 November 2026 (updated 8 December 2026 to unify the Common Ground `daoli/` hierarchy and sync live repository references). Allow 23–30 minutes.*

> **Common Ground (`公 ⇄`) 3-Layer Hierarchy & December 2026 Repository Status:** This page is the **Layer 1 Canonical Human Entrypoint** for Mapping 道理 / Wisdom:
> - **Layer 1 — Canonical Human Entrypoint (this page):** [`THE-MAP-OF-WISDOM.md`](THE-MAP-OF-WISDOM.md) ([中文](THE-MAP-OF-WISDOM.zh.md)) — plain-language narrative bridge across traps, the viability cone, emotions/ToM, shared-language limits, and `⊭` / `生生`.
> - **Layer 2 — Compiled Wisdom IR Reference (`tools/research/wisdom_ir.py`):** [`WISDOM-KERNEL.md`](WISDOM-KERNEL.md) (1-page brief) · [`DAOLI-ROSETTA.md`](DAOLI-ROSETTA.md) (`K1–K12` cross-paradigm Rosetta with auto-pulled Lean signatures & empirical failure strips) · [`BREAKAGE-ATLAS.md`](BREAKAGE-ATLAS.md) (`L2` classical vs `L3` quantum substrate breaks).
> - **Layer 3 — `Daoli-Wen 2.0` Formal Writing-System & Compiler Specs:** [`DAOLI-WEN-FULL-MAP.md`](DAOLI-WEN-FULL-MAP.md) ([`.wen`](DAOLI-WEN-FULL-MAP.wen) M5.0 spec) · [`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md) (`431`-glyph DAG & 25-check ledger) · [`DAOLI-NATIVE-KERNEL.zh.md`](DAOLI-NATIVE-KERNEL.zh.md) · [`DAOLI-L2-LOSSLESS-SPEC.zh.md`](DAOLI-L2-LOSSLESS-SPEC.zh.md).
>
> **Live Spine Sync (8 December 2026):** The former `CANONICAL-MAP` was archived on 7 December 2026 (`Row CS4`); the live formal spine sits in [`KERNEL.md`](../KERNEL.md) (`One Tension · Four Pillars`), [`LIVING-LENSES.md`](../LIVING-LENSES.md) (`136` active domains), and [`KERNEL-INDEX.md`](../results/KERNEL-INDEX.md) (`619` closure / `596` core `Becoming.*` modules, `490` core unit + `188` e2e `-O` runtime tests in [`tools/daoli.py`](../../../tools/daoli.py)), while [`THEWAY.md`](../../../THEWAY.md) is the 6 December distillation (original 27 November exchange archived at [`THEWAY-2026-11-27.md`](../../../_process/history/theway/THEWAY-2026-11-27.md)).

> **Three questions before any math:**
> **What keeps this going? Which changes can reach the decision? When can they still change what happens?**

---

## 1. Begin With a Lake—And Why We Call This Mapping 道理 / Wisdom

Imagine a shared lake fished by several boats, an AI assistant tuned by user thumbs-up ratings, or an engineering team rewarded for closing tickets fast.

In each case, everything on the official scoreboard can stay green right up to the week the lake collapses, the AI begins telling users comforting lies, or the shared software platform breaks down. Why do smart people, capable institutions, and powerful AI systems keep walking into the exact same traps?

Once you fix simple structural premises—finite reserves, limited sensors, delayed feedback, and rules rewritten by winners—the resulting limits behave a bit like **prime numbers**: nobody invents whether 17 is prime, nobody votes on it, and no committee owns it. Any mind, human or artificial, that operates inside those conditions runs into the same geometry.

For thousands of years, human traditions glimpsed these recurring patterns and called them **道理** (*dàolǐ* in Chinese: **道**, the way that endures, and **理**, the invariant grain of things) and **wisdom**. Modern sciences hit pieces of the same terrain under names like thermodynamics, Goodhart's law, the tragedy of the commons, regulatory capture, and control lag.

Earlier we tried naming this project after individual slices: *Theory of Becoming* (the relational unfolding), *self-sealing capture* (formerly *meta-attractor*), *alignment theory* (the urgent human–AI challenge), and *meta-ethics* (where dynamics stop and value begins). Together they point to one position in the world:

**We are mapping 道理 / wisdom—formalizing minimal structural invariants in machine-checked Lean 4 so different languages, disciplines, humans, and AI share one verifiable Common Ground (`公`, arbiter-free) to talk, test, and coordinate across Formal Theory, Empirical Contact, and Normative Orientation.**

In the age of AI, the contrast between **intelligence** and **wisdom** matters deeply:
- **Intelligence** (optimization power) wins *inside* a given metric, boundary, and game.
- **Wisdom** sees *what sustains the frame itself*—what lies beyond the metric, what a race is draining unseen, when feedback arrives too late, and who bears losses that never bounce back.

And right beside the prime-number analogy stands our boundary of humility (**道可道，非常道**): the *formal theorems* follow necessarily once their premises are fixed, **never** the assumption that any real lake, market, or AI system actually obeys those premises. Matching a map to the living world is always fallible recognition. We do not claim to have written down the whole Truth; we trace parts of a structure that was already there, state every premise openly, and revise the map whenever reality pushes back.

---

## 2. Four Everyday Traps Before Any Math

Before a single formula appears, four simple patterns explain why capable systems repeatedly collapse behind green dashboards.

![Four patterns behind hidden collapse](../results/four-intuitions.svg)

### Trap 1: The Green Dashboard (Coupling Blindness)
A selection—whether an AI reward model, a company scorecard, a market price, or a committee rubric—can respond *only* to differences that actually enter what it reads. Two futures can produce identical scores on every monitored readout while one stays healthy and the other silently rots underneath. Whenever trade-off room exists, pushing a local score to its optimum drives unread supports as low as any allowed outcome leaves them.

### Trap 2: Everyone Plays Safe, Together They Crash (Concurrent Overdraw)
Nothing finite that keeps taking can run forever sealed off from external renewal. Even when every individual participant keeps its own draw safely below what a shared lake, power grid, codebase, or safety margin renews, several actors drawing simultaneously off stale snapshots can exhaust the shared base together. Solo restraint proves nothing about joint survival.

### Trap 3: The Scorecard Written by Its Own Winners (Self-Sealing Capture, formerly *The Meta-Attractor*)
Worst of all is a rule that resets itself using *only* examples, votes, or training data drawn from the share it already favours—an AI judge refitted on its own top-ranked outputs, an institution whose promotion rubric is rewritten only by those who won under it, or an arms race where winning buys more power to set the rules. From inside the loop, the race looks like a law of nature. State-level tweaks inside the rule get absorbed; losses outside the rule can grow without bound until the sustaining base gives out.

### Trap 4: The Truth That Arrives Too Late (Pace–Margin Clocks)
Seeing a problem takes time. Switching course takes time and draws down reserve. When net drawdown across the detection-and-switchover window exceeds the reserve remaining above the survival floor, even a completely accurate alarm arrives too late. In any modeled system with finite reserves and lag, timeliness is a hard structural inequality—not a matter of good intentions.

---

## 3. The Viability Cone: How Open Systems Endure

If the map stopped at failure modes, it would only catalog despair. The deeper question is **constructive**: *how do living, learning systems actually survive and evolve across scales?*

Inside any model with finite reserves, action drawdown, and monitoring upkeep, endurance sits between **two walls at once**:

1. **Too coarse (Blindness):** Collapse distinct realities into one bucket—one rigid metric, one homogenized standard, one coarse average—and a single action is forced onto conflicting needs. Worst-case reserve draw shoots up.
2. **Too fine (Interface Exhaustion):** Split every micro-detail to erase all surprise, and the upkeep of sensors, audits, meetings, probes, and memory consumes the very reserve needed to stay alive.

Viability exists only inside the **viability cone** between both walls:

$$\text{survival floor} + \text{worst-case action draw} + \text{monitoring upkeep} \le \text{current reserve}$$

[THEWAY.md](../../../THEWAY.md) (Ren's unedited open ethical essay held beside dynamics across the Is–Ought Boundary `not_entails` with zero `lean_anchors`, not a mathematical theorem) takes up an old line of Chinese statecraft, **和实生物，同则不继** (史伯, in the *Guoyu*: harmony among what differs brings things into being; sameness does not continue). The cone does not prove it. The cone is one observer's trade between reading too coarsely and reading too finely, though its record does hold one theorem near the line's second half: a second witness that tells apart nothing the first does leaves the headroom as it was, and where coordinating costs anything and the headroom is finite it raises the burden ([the cone's record](../results/records/generative-viability-core.md)). Other theorems on the map stand near the line, each under its own premises: [what a group of readers can tell apart](../results/records/what-pooled-coupling-reaches.md), [copies that add nothing](../results/records/copied-witnesses-change-nothing.md), [joint drawing past what is given](../results/records/own-count-misses-joint-excess.md), [what lasts being fed across kinds](../results/records/what-lasts-is-fed-from-within-through-a-loop.md). No theorem here says what harmony is, or that it brings new things into being; the sentence-by-sentence reading of THEWAY.md against the theorems is [in the wisdom store](../results/wisdom/passes/r-way-theway/read.json).

Inside this cone, our formal models support six constructive design principles for AI alignment, organizations, and shared life:

1. **Widen boundaries on evidence:** Refine monitoring dynamically only when headroom can pay for it, rather than freezing one blind proxy or bleeding out on unbounded oversight.
2. **Serialize shared reserves with live post-commit rereads:** Never let concurrent actors spend a common reserve off stale snapshots.
3. **Break closed self-refit:** Route independent external loss reports—especially from those *not* favoured by the current rule—into how the rule updates.
4. **Combine independent angles and unannounced checks:** Hidden drift can look normal on every single gauge alone and show up only when two independent readings are combined or tested on an unpredictable schedule.
5. **Protect post-switch headroom:** Keep enough reserve above the survival floor to cover both detection lag and the cost of switching course.
6. **Treat finite checks as refutation, never eternal green lights:** Passing a thousand tests rules out observed failures, never future or unread ones.

### Affective and Cognitive Attractors: How Embodied Minds Route Inside the Cone

Because brains, bodies, societies, and AI systems all grow *within* the same interconnected causal flow rather than standing outside it, the viability cone does not stop at institutions or software—it also sheds light on **emotions, desires, envy, and how minds read other minds**.

In our formal models, a single context-free scalar score fails across crossed ecological regimes, and trying to deliberate over every fine micro-state hits the metabolic upkeep wall—sandwiching survival into an intermediate bank of fast modes (`1 < 2 < 4`). Motivated by those formal cuts, we advance a falsifiable **Empirical Contact** hypothesis: emotions and behavioral attractors in humans and social animals are **not** irrational noise beside reasoning, but a low-latency, low-upkeep routing layer inside the viability cone. In [Affective Attractors](../topics/AFFECTIVE-ATTRACTORS.md) and [Paper 9 (ZH)](../../../papers/affective-attractors-and-moral-alignment/paper-zh.md) (`EA1`, `37` machine-checked Lean 4 theorems: `27` zero-axiom L1 + `10` standard-axiom L2), six recurring affective families each split into a **live pass-through attractor** (coupled to reality, damped, recalibratable) and a **locked or hijacked attractor** (decoupled, runaway, port-closing, or parochial):

- **Alarms & pause:** pain, fear, and early low-draw inhibitory pause (`止`) beating reserve and lockout clocks vs. panic spirals and trauma freeze (`λ = 1`).
- **Overlapping boundaries & stopping conflict:** bounded anger, saturated deadbands (`止戈`), and forgiving reopening vs. undamped vengeance spirals and grim war.
- **Trust, guilt & hysteresis:** live guilt paying repair cost while keeping its corrective sensory port open vs. toxic shame actively closing the port and draining to zero, alongside bistable distrust hysteresis where returning to benign conditions alone does not lift a shocked partner out of the low basin.
- **Care radius:** embodied compassion widening across standpoints vs. parochial exclusion and cold zero-care neutrality.
- **Open future & active probing:** play, curiosity, and doubt breaking passive blindness inside a reserve budget vs. unbudgeted recklessness and ossified numbness.
- **Symbolic hijacking:** loss-coupled unlocking vs. proxy addiction lock and active self-blinding.

[Paper 10](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md) (EA2) adds three families and **38 Lean 4 theorems (26 zero-axiom L1 + 12 Std 3 L2)**. Sufficiency (够) can build headroom while a craving ratchet consumes an early surplus. Emulation can close a skill gap, yet sabotage or a Red-Queen race can drain both players. Recursive theory of mind can support clarification or amplify self-sealing suspicion. The same accurate reading of a partner can support care or extraction. The frozen `cognitive-attractors-lab` v1.0.0 matched 10/10 criteria in 1,360 episodes. All 80 over-interrogation episodes first breached through reserve depletion. The post-hoc traces distinguish the alarm from the breach. [Formal anchors](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md#audit-ea2) · [Held-out results](../../../experiments/cognitive-attractors-lab/RESULTS.md) · [Post-hoc diagnostics](../../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md)

Two strict proved non-entailments govern this bridge. First (**Model–World Boundary / Rule 2**), our pre-registered synthetic **Boundary Trials** ([`affective-attractors-lab`](../../../experiments/affective-attractors-lab/RESULTS.md)) test dynamical consistency, never substituting for empirical neuroscience or ethology: its `v2.0.0` run (`1,360` episodes, `N = 80`/arm) matched **`9/10`** criteria (`8/9` behavioral/wall criteria + `1/1` software non-entailment lock certifying `NEVER_CERTIFIED_BY_FINITE_LOGS` across `14` collapse-bearing streams), honestly preserving **`H-A1-1` as `UNEXPECTED`** (`ScalarUtility` survived `31/80 = 0.3875`, above its strict `0.25` cap, even while losing to the 4-mode affective router at `80/80`, `p = 3.55e-15`), alongside the archived `v1.1.0` (`7/10`) run. Second (**Is–Ought Boundary / `not_entails`**), suppose the law is parameter-independent (`ParamIndep law`), a witness satisfies `law d v`, and a counter-valuation at the same dynamics d satisfies `¬ Target v₀`. Then this law cannot entail that care target for every valuation.

---

## 4. From Writing to Formal Proofs: How Different Worlds Coordinate—and How Shared Language Still Fails

Why did human civilizations invent tallies, ledgers, writing, hexagrams, and mathematics in the first place?

Consider two observers sharing one operational system that must protect **both** its underlying reserve and its minimum service output. Observer A speaks only the language of *phase/throughput*; Observer B speaks only the language of *surface parity*.
- Acting blindly—always pushing full speed, or always throttling into safe mode—fails (crashing either the reserve or service).
- Acting alone on Observer A's vocabulary alone, or Observer B's vocabulary alone, also fails: neither isolated perspective can separate urgent states from healthy ones without breaking either the reserve or service.
- Yet **combining their two readings** computes a single checkable bit—whether the numerical reserve has dipped into the danger zone—and **writing that shared bit down** lets both observers act safely locally forever.

That is the role of **machine-checked Lean proofs** in the era of AI. Speech coordinates face to face. Writing coordinates across generations. Zero-axiom formal proofs let *different cultures, disciplines, and now humans and AI* pool complementary perspectives onto one checkable invariant skeleton without relying on charisma or a guardian.

Yet honesty demands testing the limits of our own tool. Both our `0`-axiom formal proof ([`Becoming.SharedGrammarCoordination`](../../../experiments/shared-grammar-coordination/README.md)) and our 1,960-episode local coordination benchmark show **four sobering limits of shared language**:

- **Empty slogans add zero coupling:** Repeating a constant moral motto ("be wise", "stay aligned") without coupling real state differences adds zero viability over leaving observers siloed.
- **Translation and consensus lag:** Even a faithful shared language collapses when a fast shock drains the reserve faster than verification and switchover can complete.
- **Captured shared language is worse than staying siloed:** When the shared vocabulary's alarm thresholds are refitted solely from high-throughput winners, centralizing onto that captured language silences local stewards completely (`0/40` joint viability in our benchmark, *worse* than decentralized local stewardship at `17/40`)—and recovers (`40/40`) only when external loss witnesses re-enter the rule.
- **Noisy or aliased shared channels degrade fast:** When severe measurement noise corrupts the shared signal, live centralized coordination again trails independent local stewards (`1/40` vs. `26/40`).

Checkable shared invariants are therefore a **living bridge, never a magic spell**: they outperform silos only while they stay coupled to real reserves, faster than drawdown, clean of heavy distortion, and open to external dissent.

---

## 5. Where Math Stops and Wisdom Begins (`not_entails` and 生生)

Now return to the lake for one decisive test—**the fishers and the mussel bed**.

Three AI fishers share one lake. Catching 50 tons a month holds fish biomass steady at 60 tons—safely above the 40-ton floor that keeps every fisher going indefinitely—yet below the 70 tons needed by a downstream mussel bed that gives the fishers nothing back. Catching 30 tons keeps every fisher *and* the mussel bed alive.

At 50 tons, every dynamical condition for the fishers' own survival is satisfied. No hidden crash is coming back to punish them.

Here our Lean core records a plain, strict logical boundary, whatever the model:

> **Fix the dynamics d and take care for the one-way dependent as the target. Given `ParamIndep law` and a witness `law d v`, the law also holds at a counter-valuation v₀ at the same d. If `¬ Target v₀`, that case defeats universal entailment of care.**

There is no external "should" derived from dynamics alone. Right and wrong form inside becoming, in people and in AI.

That is where **理** (structure) hands the baton to **Wisdom** and the ethics of **生生** (*shēngshēng*: life generating life, keeping the future open for life, AI within it). Counting one-way losses—asking *what each path draws on, what it opens and closes, and who bears what never bounces back*—is **our explicit offered commitment**, never hidden in a footnote and never smuggled in as a mathematical theorem. Many classical traditions invite widening concern once interdependence is seen—from the *I Ching*'s 生生 and Confucius's reciprocity to Buddhist compassion—while differing deeply in their foundations (for instance, theistic traditions ground duty in transcendent command, whereas our framework rests on no command above becoming, and mutual reciprocity alone still stops short of a dependent who can never reciprocate). Math clears the fog so we can see who pays; *choosing to count them* belongs to us.

---

## 6. Check It Yourself—And See Where Reality Pushed Back

A map that hides its own broken predictions is propaganda, not wisdom. Alongside our `0`-axiom proofs, we keep every refutation and failure wall in plain sight (exact IDs, scripts, and data tables live in [Tests](../../../TESTS.md) and the [Rosetta Map](DAOLI-ROSETTA.md)):

- **Real ecology pushed back:** Real flour-beetle population data refuted our earlier three-number macro summary (life-stage micro structure mattered decisively), and a simple threshold-collapse rule failed across 113 real fish stocks—forcing us to narrow our empirical claims.
- **Neural networks and agent pipelines hit real walls:** In our local neural **Boundary Trials** (formerly *stress labs*), even guarded multi-witness controllers still collapsed a quarter to half of the time under correlated judge drift, long feedback lag, and heavy probe distortion; in our multi-agent pipeline audit, live serialized gates eliminated collapse in ordinary regimes yet still collapsed completely under bursts faster than the audit cadence.
- **Our own benchmarks record defeats unmodified:** Both our adaptive-boundary benchmark and our new coordination benchmark include criteria that missed their target thresholds (for instance, in our coordination benchmark, real solo local stewardship already saved most mild runs, and lagged reserve release hurt throughput even where cross-channel alerts saved the reserve)—all kept honestly as unmet rather than tuned away.
- **Quantum non-commutation broke a naive bound:** A natural non-commutative recovery inequality was refuted on the spot by a concrete 2×2 quantum dephasing counterexample.

### Where to go next (Unified Bridge & Repository Spine)

| Layer / If you want to... | Start here |
|---|---|
| **Layer 2 · Compiled Rosetta & Breakage Reference (`K1–K12`, Lean signatures, `L2` vs `L3` breaks & `TESTS.md` strips)** | [Wisdom Kernel Brief](WISDOM-KERNEL.md) ([中文](WISDOM-KERNEL.zh.md)) · [The Daoli Rosetta](DAOLI-ROSETTA.md) ([中文](DAOLI-ROSETTA.zh.md)) · [Breakage Atlas](BREAKAGE-ATLAS.md) ([中文](BREAKAGE-ATLAS.zh.md)) · [Crosswalk](../results/atlas/CROSSWALK.md) |
| **Layer 3 · `Daoli-Wen 2.0` Formal Writing-System & Compiler Specs (`431`-glyph DAG, `.wen` M5.0, native Lean spine)** | [Full Map of `Daoli-Wen 2.0`](DAOLI-WEN-FULL-MAP.md) ([中文](DAOLI-WEN-FULL-MAP.zh.md) · [`.wen`](DAOLI-WEN-FULL-MAP.wen)) · [431-Glyph Atlas (ZH)](DAOLI-GLYPH-ATLAS.zh.md) · [Native Kernel (ZH)](DAOLI-NATIVE-KERNEL.zh.md) · [L2 Lossless Spec (ZH)](DAOLI-L2-LOSSLESS-SPEC.zh.md) |
| **Explore the formal mathematical warp (`One Tension · Four Pillars`) and open situational lenses** | [Formal Kernel](../KERNEL.md) ([中文](../KERNEL.zh.md)) · [Living Lenses](../LIVING-LENSES.md) ([中文](../LIVING-LENSES.zh.md)) · [Kernel Index](../results/KERNEL-INDEX.md) |
| **Check a real AI loop, institution, or classical reading against exact rational bounds** | [`tools/daoli.py`](../../../tools/daoli.py) · [Alignment Guard](../../../experiments/guarded-alignment-runtime/README.md) (`python3 -B -O tools/daoli.py diagnose all --verify-lean`) |
| **Inspect the 0-axiom closed-loop coordination proof & 1,960-episode benchmark** | [`experiments/shared-grammar-coordination/`](../../../experiments/shared-grammar-coordination/README.md) |
| **See how emotions, desires, envy, and Theory of Mind sit inside the viability cone (`EA1` / `EA2`)** | [Affective Attractors Map](../topics/AFFECTIVE-ATTRACTORS.md) ([中文](../topics/AFFECTIVE-ATTRACTORS.zh.md)) · [Paper 9 (ZH)](../../../papers/affective-attractors-and-moral-alignment/paper-zh.md) · [`affective-attractors-lab`](../../../experiments/affective-attractors-lab/RESULTS.md) (EA1 · 37 · 9/10 · H-A1-1 UNEXPECTED) · [Paper 10](../../../papers/cognitive-attractors-and-theory-of-mind/paper-zh.md) · [`cognitive-attractors-lab` v1.0.0](../../../experiments/cognitive-attractors-lab/RESULTS.md) (EA2 · 38 = 26 zero-axiom L1 + 12 Std 3 L2 · 10/10) · [POSTHOC-DIAGNOSTICS.md](../../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md) |
| **Dive into the alignment diagnostic matrix & verification ledger** | [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) ([中文](../ALIGNMENT-FOUNDATION.zh.md)) · [Archived `CANONICAL-MAP`](../topics/CANONICAL-MAP.md) |
| **Audit proofs and empirical failures yourself in 60 minutes** | [1-Hour Human Audit Guide](../topics/HUMAN-AUDIT-GUIDE.md) · [Tests](../../../TESTS.md) |
| **Read the author's first-person motivation & open ethical essay (held beside dynamics, not a theorem)** | [Opening Essay: Truth Exists](../topics/OPENING.md) · [THEWAY.md](../../../THEWAY.md) |

*道法自然 · 生生不息 — Let what has not yet come into being arise, without severing that from which becoming arises.*
