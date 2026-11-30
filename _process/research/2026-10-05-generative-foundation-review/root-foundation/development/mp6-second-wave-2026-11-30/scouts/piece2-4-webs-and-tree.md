# Row MP6, scout for pieces 2 and 4: webs of bounded degree below the threshold, and the binary tree as a web by proof

*AI-written, 30 November 2026. Read-only: no Lean run, no build, nothing in the repository changed.*

`L` = `experiments/integrated-correction/general-framework/generative-basis/lean`; modules below are in `L/becoming/Becoming/`.

**Read in full:** `WebEnsembles.lean` (731 lines), `TreeThreshold.lean` (946). **Read in part, statements opened:** `TreeSubcritical.lean` (header, its call of `share_le_first_moment` at l. 136); `Typicality.lean` ll. 85–215 and 598–650; `Correlation.lean` ll. 88–240 and 600–650; `ConditionalWeights.lean` ll. 185–290, 425–560, 700–800, 925–972; `Weighted.lean` ll. 135–165 and 525–565 (`mass`, `IncludedOn`, `mass_mono`, `openSteps`, `joinMap`); `Prelude.lean` ll. 660–830 (`Distinct`, `length_le_of_matched`, `total`, `distinct_map_on`); `Flow.lean` ll. 160–206; `VotedElimination.lean` ll. 225–262; `SurvivingDraws.lean` ll. 150–176; `CountedCodes.lean` ll. 395–420; `LinearGluing.lean` ll. 160–175. **Grepped:** every `Becoming/*.lean` for cylinder / all-kept / `Perm` / union-bound lemmas, and for who imports `WebEnsembles`, `TreeThreshold` and `TreeSubcritical`; `check_becoming.py` lists; records `rising-events-hold-together`, `tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped`, `tree-reach-below-the-threshold-falls-at-the-mean-rate-up-to-constants`; `chapters/05-COLLECTIVES.md` ll. 150–159; board rule 9.

---

## Piece 2: connection below the threshold on webs of bounded degree

### 1. What exists already

**What a web, a link, a course and a weight are** (read the definitions):

- A **web** has no type of its own. It is `ups : α → List (α × Nat)` for any `α : Type`. Each pair `(a, i) ∈ ups b` is a link **into** `b` from `a` (`b` waits on `a`), and the course keeps it where `Correlation.entry w i = true`. `ups` lists *in*-links. Out-links are not stated anywhere in the module.
- A **course** is `w : List Bool`. The ensemble is `Typicality.courses n : List (List Bool)` (l. 112), which holds exactly the lists of length `n` (`mem_courses_iff : w ∈ courses n ↔ w.length = n`), latest step first.
- `Correlation.entry : List Bool → Nat → Bool` (Correlation l. 608) reads position `i` from the latest step: `entry [] _ = false`, `entry (b :: _) 0 = b`, `entry (_ :: w) (i+1) = entry w i`. **A position at or past the course's length is never kept.**
- `Typicality.weight p q : List Bool → Nat` (l. 101): `[] ↦ 1`, `true :: w ↦ p * weight w`, `false :: w ↦ q * weight w`. The whole is `total_weight : total (courses n) (weight p q) = (p + q) ^ n`.
- `Weighted.mass (domain : List Ω) (weight : Ω → Nat) (event : Ω → Bool) : Nat` (Weighted l. 533) adds `weight h` over the listed `h` where `event h = true`. An entry listed twice counts twice.
- **The map from links to steps is not one to one, and it need not be onto.** No premise in the module ties them. Several listed links may carry the same position: the module's own witness `Star.links` lists each undirected link at both ends with the same position (`source ↦ [(hub, 0)]`, `hub ↦ [(source, 0), …]`). Nothing forbids two unrelated links sharing a position, a link listed twice, or a position `≥ n` (always dropped).

**Declarations** (statements read):

- `keptThreshold` (l. 214):
  `def keptThreshold {α : Type} (k : α → Nat) (ups : α → List (α × Nat)) (w : List Bool) (s : α → Bool) (a : α) : Bool := s a || Nat.ble (k a) (Tolerance.countTrue (fun e => entry w e.2 && s e.1) (ups a))`
- `KeptReach` (l. 244), an inductive `(ups) (w) (s₀ : α → Bool) : Nat → α → Prop` with constructors `start : s₀ b = true → KeptReach … 0 b`, `stay : KeptReach … t b → KeptReach … (t+1) b`, `link : KeptReach … t a → (a, i) ∈ ups b → entry w i = true → KeptReach … (t+1) b`.
- `kept_reach` (l. 264): `∀ t b, Law.orbit (keptThreshold (fun _ => 1) ups w) s₀ t b = true ↔ KeptReach ups w s₀ t b`.
- `kept_reach_within` (l. 308): `(every : ∀ a, a ∈ all) (reached : KeptReach ups w s₀ t b) : KeptReach ups w s₀ all.length b`.
- `kept_connected` (l. 340): `(every : ∀ a, a ∈ all) (b : α) : (∃ t, KeptReach ups w s₀ t b) ↔ Law.orbit (keptThreshold (fun _ => 1) ups w) s₀ all.length b = true`.
- `kept_correlate` (l. 357): for `(h : ProductWeighting W P Q T) (t₁ t₂ n)`,
  `mass (courses n) W (fun w => orbit (keptThreshold k ups w) s₀ t₁ b) * mass (courses n) W (fun w => orbit … t₂ c) ≤ mass (courses n) W (fun w => orbit … t₁ b && orbit … t₂ c) * T n`.
- `kept_share_mono` (l. 376): `(order : p * q' ≤ p' * q) (n) : (share (courses n) (weight p q) (fun w => orbit (keptThreshold k ups w) s₀ t b)).le (share (courses n) (weight p' q') (…))`.
- Count helpers in the same module (l. 163–207): `countTrue_mono`, `countTrue_le_cons`, `one_le_countTrue`, `exists_of_countTrue`.
- `keptStep`, `keptReach_iter`, `iter_keptReach` (ll. 278–299) tie `KeptReach` to `Iteration.iter`.

**Mass tools** (statements read):

- `ConditionalWeights.mass_le_of_entries` (l. 219): `(le : ∀ x, (if e x = true then w x else 0) ≤ (if e' x = true then w' x else 0)) : ∀ l, mass l w e ≤ mass l w' e'`.
- `ConditionalWeights.mass_product` (l. 502): `mass (openSteps as bs) (fun c => w₁ c.1 * w₂ c.2) (fun c => e₁ c.1 && e₂ c.2) = mass as w₁ e₁ * mass bs w₂ e₂`. Also `mass_pairs` (l. 483), `mass_first` (l. 541), `mass_joinMap` (l. 245), `mass_map` (l. 238), `mass_append`, `mass_mul_left/right`, `mass_eq_total` (l. 273), `mass_congr`, `mass_congr_mem`.
- `ConditionalWeights.courses_add` (l. 955): `Typicality.courses (k + n) = joinMap (fun u => (Typicality.courses n).map (· ++ u)) (Typicality.courses k)`; `weight_append` (l. 967): `weight p q (v ++ u) = weight p q v * weight p q u`.
- `Correlation.mass_succ` (l. 230): `mass (courses (n+1)) (weight p q) e = p * mass (courses n) (weight p q) (fun w => e (true :: w)) + q * mass (courses n) (weight p q) (fun w => e (false :: w))`; general form `ProductWeighting.mass_step`.
- `Weighted.mass_mono` (l. 558): `IncludedOn domain before after → mass domain weight before ≤ mass domain weight after`.
- **Union bound, stock:** `SurvivingDraws.mass_any_le` (l. 160, core): `mass xs w (fun x => hs.any (fun h => event h x)) ≤ total hs (fun h => mass xs w (event h))`.
- `Flow.total_swap` (l. 161): `total as (fun a => total bs (q a)) = total bs (fun b => total as fun a => q a b)`.
- **Cylinder mass** (the weight of the courses in which a given list of distinct positions are all kept): **not found in what was read** (grep for cylinder, all-kept, `entries_true`, any statement over `entry w` with a list of positions; only `Correlation.mass_entry_zero`, one position on courses of one step, exists).

**The stock first-moment neighbours** (statements read):

- `Flow.count_le (q : α → Nat) (as : List α) : count as q ≤ total as q`. The number of positive members is at most the total. It is a count, not a weighted moment.
- `VotedElimination.survivors_first_moment` (l. 249): `total (draws xs m) (fun c => drawWeight w c * (Narrowing.learn B (record f c)).length) = total B (fun h => mass xs w (fun x => h x == f x) ^ m)`. This is the exact shape piece 2 needs: weight × count of survivors, summed over the ensemble, equals the sum over candidates of each candidate's survival mass. It swaps the sums by `total_swap` over an indicator. Its ensemble is `draws`, not `Typicality.courses`, so it is a model to copy, not a lemma to call.
- `TreeThreshold.reached_le_moment` / `moment_closed` (ll. 426, 487): the same pattern on the tree's own ensemble.

### 2. The candidate targets

**T1 (as proposed: from the source, out-degree `Δ`, a self-avoiding chain of `n` kept links).**

- *Out-degree is not stated in the module's terms.* `ups` lists in-links. "At most `Δ` links out of `a`" needs either a list `all` of formations with `DecidableEq α`, to count `(a, _) ∈ ups b` over `b`, or a second list. The cleanest form gives an out-list `downs : α → List (α × Nat)` with the premise `covers : ∀ a b i, (a, i) ∈ ups b → (b, i) ∈ downs a` and `∀ a, (downs a).length ≤ Δ`. On a symmetric web like `Star`, `downs = ups`. This needs neither `all` nor decidable equality.
- **Formation-distinct is not enough: the degree premise does not save the bound.** Because positions may be shared, a chain through `n + 1` distinct formations can use one step twice, and its kept share is then `p^(n−1)`, not `p^n`. **Wall:** take a path `x → y → z` with both links on step `0` (`Δ = 1`). At `p = q = 1` on courses of 1 step, `z` is at distance 2 on mass 1 of 2. T1 would claim `1 · 2^2 ≤ 1 · 2^1`, which fails. The premise T1 needs is that **a step keeps one link, or one link and its reverse**:
  `oneLink : ∀ a b a' b' i, (a, i) ∈ ups b → (a', i) ∈ ups b' → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')`.
  `Star` meets it.
- *The event.* "Some formation at distance at least `n` is reached" lies inside "some formation is at distance exactly `n`", because the shortest chain to a farther formation passes one. The module's own terms give the exact-distance event without self-avoidance as a premise:
  `exactly ups w s₀ : Nat → α → Bool`, with `0 ↦ s₀ b` and `n+1 ↦ orbit (n+1) b && !orbit n b` (orbit of `keptThreshold (fun _ => 1) ups w`). **Careful at `n = 0`:** the brief's "gives at `n` and not at `n − 1`" is `false` at `n = 0` under truncated subtraction, so the zero case must be `s₀ b`.
  **The key lemma, constructive with no well-founded recursion:** from `exactly … (n+1) b = true`, the last constructor of a `KeptReach (n+1) b` derivation cannot be `stay`, and it is a `link` from some `a` with `exactly … n a = true`. Otherwise `KeptReach (n−1) a` with the link gives `KeptReach n b`, against `!orbit n b` (`kept_reach`). Inducting gives a chain `a₀ … aₙ` with `aₖ` at exact distance `k`. Its formations are distinct because exact distances are unique: `KeptReach j a → KeptReach (j + s) a` by `stay`. Its positions are distinct by `oneLink`: a shared position forces `aⱼ = aₖ` or `aⱼ = aₖ₊₁ ∧ aⱼ₊₁ = aₖ`, both against the distances. So **the self-avoiding chain is a theorem, not a premise**, and `exactly` is the clean event.
- **True, in this form (target form, in-degree, native to `ups`):**
  `∀ a, (ups a).length ≤ Δ` → `oneLink` → `mass (courses N) (weight p q) (fun w => exactly ups w s₀ n b) * (p + q) ^ n ≤ (Δ * p) ^ n * (p + q) ^ N`.
  This counts chains backward from `b`: at most `Δ^n`, any number of starts, each chain's start fixed and its `s₀` test deterministic. **True, in source form:** with `downs`, `covers`, out-degree `≤ Δ` and every start listed in `srcs` (`s₀ a = true → a ∈ srcs`), the event "some formation is at distance exactly `n`" weighs, times `(p+q)^n`, at most `srcs.length · (Δ·p)^n · (p+q)^N`. Without an `all` list this event is stated as the `any` over forward chains of "positions distinct, all kept"; through `all` it is `all.any (exactly … n)`.
- *Stock it would call:* `kept_reach`, `KeptReach` constructors, `SurvivingDraws.mass_any_le`, `Correlation.mass_succ` (in the cylinder lemma), `Weighted.mass_mono`, `Typicality.total_weight`. **New:** chain listing with `length ≤ Δ^n`, the cylinder lemma, a Boolean test of distinct positions with its soundness.
- *Already proved?* Not found in what was read. The only first-moment results on `Typicality.courses`-indexed webs are none. The tree's is on its own ensemble.

**T2 (`c · Σ_a mass(a reached) ≤ (p+q) · whole`, `c + Δp = p + q`).** True, with these premises: one source (or `srcs`, a factor `srcs.length`); `downs` / `covers` / out-degree `≤ Δ`; `oneLink`; and **`Distinct all`**, the list summed over. Without `Distinct all` the sum double-counts and grows with repetitions. The best form states it **for every step `t`, not only for connection**:
`c * total all (fun b => mass (courses N) (weight p q) (fun w => orbit (keptThreshold (fun _ => 1) ups w) s₀ t b)) ≤ srcs.length * (p + q) * (p + q) ^ N`.
The connection form is then a corollary at `t = all.length` through `kept_connected`, which needs `every`. The proof has five steps:
1. Per course, `countTrue (orbit t) all ≤ Σ_{n ≤ t} countTrue (kept, distinct positions) (fchains n)`. Each reached `b` is matched to its exact-distance chain, and no chain is matched to two `b` because a chain has one end. This uses `Prelude.length_le_of_matched`, with `Distinct` on the filtered `all`. The exact distance of `b` is found by descending on `t`, constructively, since `orbit` is Boolean.
2. Weighted and summed, the two sides swap (`Flow.total_swap`, `mass_eq_total`), as in `survivors_first_moment`.
3. Each chain is bounded by the cylinder lemma: `p^n · (p+q)^(N−n)`, stated without subtraction.
4. Chains are counted: `≤ srcs.length · Δ^n`.
5. A geometric identity, `c · Σ_{n ≤ t} (Δp)^n (p+q)^(t−n) + (Δp)^(t+1) = (p+q)^(t+1)`, is stated by induction without subtraction. Taken as `≤`, it gives the bound.

At `c = 0` the statement is trivial; it says something only where `Δ·p < p + q`. **It is a finite statement for each web and each `N`, uniform in the size of the web.** That is the most a finite statement carries of "no giant component below `1/Δ`". It is not that statement. The brief's form "`(p+q)/c` of the whole" matches it with one source.

**T3 (walls).** All three are decidable on small webs, and the module's witnesses already close by `decide`:
- (a) **Degree needed.** A star with three leaves on three steps, `Δ = 1` claimed, `p = q = 1`: the event "some formation at distance 1" weighs `7` of `8`, against the claimed `1 · 2^3 / 2 = 4`. The brief's "many parallel routes" is the same wall: `m` parallel links on distinct steps.
- (b) **`oneLink` needed.** This wall is not in the brief and is sharper: the path with both links on step `0` above. The degree premise holds there with `Δ = 1`.
- (c) **The count `Δ^n` is met.** For the first moment itself this is an equality: where every formation has exactly `Δ` out-links on distinct positions below `N`, the weighted number of kept chains is exactly `Δ^n p^n (p+q)^(N−n)`. That generalizes `TreeThreshold.moment_closed`. For the event, the directed binary tree at `Δ = 2` gives sharpness up to constants, but only by proof term once piece 4's coding stands: `TreeSubcritical.subcritical_rate` then says the web event's share is at least `(2q+p)c/(2q²) · (2p/(p+q))^n`. On a symmetric web the binary tree has degree 3, and the count `Δ^n` overcounts backtracking chains. The sharp self-avoiding count `Δ(Δ−1)^(n−1)` needs a non-backtracking enumeration (§3).

**T4 (comparison with the tree).** **Not in reach as a comparison theorem, and not needed.** The stock tree is binary only, on its own type `Tree`, with its own ensemble `confs`, and it is not a web. A Δ-ary tree ensemble does not exist. Domination of the web's event (not of its first moment) by the path tree's is a coupling statement: the web shares links among routes, the path tree copies them. That is a different and much harder argument (an exploration coupling), not in the core's stock. **The direct first-moment count is the form to take.** The tree then joins as a *case* of it at `Δ = 2` through piece 4, not as a comparison.

### 3. Better forms

- **The first-moment equality** (generalizing `TreeThreshold.moment_closed` and copying `survivors_first_moment`): `total (courses N) (fun w => weight p q w * countTrue (keptChain w) cs) = total cs (fun c => mass (courses N) (weight p q) (keptChain · c))`. Where each listed chain has `n` distinct positions below `N`, this equals `cs.length · p^n · (p+q)^(N−n)`, in subtraction-free form `… * (p+q)^n = cs.length * p^n * (p+q)^N`. T1 is then this equality with one inclusion, through `mass_le_of_entries` and the count-positive step of `Flow.count_le`. This is the exact counterpart of `reached_le_moment` with `moment_closed`.
- **The cylinder lemma as an iff-grade equality:** for `is` with `Distinct is` and every member `< N`, `mass (courses N) (weight p q) (fun w => is.all (entry w)) * (p+q)^is.length = p^is.length * (p+q)^N`. With repetitions allowed, the exponent is the number of distinct positions; the `≤` form needs no premise at all, which may be the more useful lemma. It is a general law of independent steps (the product rule for cylinders) and belongs in `Correlation` or a small module below `WebEnsembles`. Its rank-1 case is `Correlation.mass_entry_zero`.
- **The exact-distance chain lemma** ("from `exactly … n b` a chain `a₀ … aₙ` with `aₖ` at exact distance `k`") is a constructive *shortest path* on `KeptReach` and stands independently. It also yields, without `every`, that the formations at exact distance `n` are reached along `n` distinct formations.
- **The non-backtracking count** `Δ·(Δ−1)^(n−1)` for symmetric webs (`downs = ups`) would make the binary tree's symmetric web (`Δ = 3`) tight. It costs a listing of chains that never return along the reverse link, about 80 more lines. It is optional.
- **A floor on general webs** (§4) is the join with the tree's supercritical side.

### 4. Out of reach

- **A giant component** (a linear-size cluster above the threshold on a growing family): it needs a family of webs, a limit in size and second-moment or sprinkling arguments. Not in reach. The nearest in reach is T2's uniform bound below the threshold.
- **A critical probability on a lattice** (Kesten's `1/2`): planar duality and Russo–Seymour–Welsh arguments, far out of reach. The nearest in reach is T2 on the square grid, which has `Δ = 4`, read as a case: no kept share below `1/4` connects a linear number of formations on any finite grid. The grid as a web would need its own listing (an instance), and the case needs no new law.
- **A lower bound on general webs above `1/Δ`.** False as stated for general webs: a path has `Δ = 2` in symmetric form and no floor. The nearest true form is **monotonicity in the web plus an embedded binary tree**: adding links never lowers reach, and a web containing a coded binary tree from the source, on distinct positions, inherits the tree's floor `TreeThreshold.share_floor`. That needs piece 4's coding plus a re-indexing of positions: a mass is invariant when the positions read by an event are moved by an injection. That re-indexing law is not found and is the costly part, perhaps 200 lines or more. Name it for a later row.
- **The exact rate or limit on general webs** is not stated.

### 5. Size and risk

| Part | Lines (core style) |
|---|---|
| Chain listing (`bchains` from `ups`, `fchains` from `downs`), with `length ≤ Δ^n` | 60–90 |
| Cylinder lemma: shift positions down a step on `true :: w` / `false :: w`, drop position 0, `Distinct` kept under the shift, induction on `N` through `Correlation.mass_succ` | 150–250 |
| Boolean distinct-positions test and its soundness | 40 |
| Exact-distance chain extraction, distinct formations, then distinct positions by `oneLink` | 120–180 |
| T1, target and source forms (union bound by `mass_any_le`) | 80–120 |
| First-moment equality (swap of sums) | 60–100 |
| Per-course matching count for T2 (`length_le_of_matched`) and the geometric identity | 120–180 |
| T2 and its connection corollary | 60–80 |
| Walls by `decide` (three small webs) | 40–60 |
| **Total** | **≈ 700–1100** |

**The hardest step** is the cylinder lemma's shift: positions in `entry` count from the latest step, so on `b :: w`, position `0` is `b` and `i + 1` is `entry w i`. The list of positions must be split into "contains 0" and "the rest, shifted". The split needs a Boolean membership on `Nat` lists, a `filterMap` of predecessors with its length and `Distinct`, and exponent bookkeeping without subtraction.

**Risks:**
1. Prop and Bool plumbing between `KeptReach` and `orbit`. Mitigated: `kept_reach` is already an iff.
2. `decide` in walls on courses of more than about 4 steps grows as `2^N`; keep wall webs to 3 or 4 steps.
3. A count lemma over `filter` with `Distinct` may be missing (`Distinct (l.filter f)` from `Distinct l`: not found in what was read, about 15 lines).
4. Avoid `omega` and `simp` in the exponent arithmetic. The tree module shows the style: `Nat.pow_succ`, `calc`, `Becoming.add_mul_split`.

### 6. Imports and the ring rule

A new core module, say `Becoming.KeptChains` (or `WebSubcritical`), would import `Becoming.WebEnsembles` (for `keptThreshold`, `KeptReach`, `kept_reach`, `kept_connected`; this brings `Correlation`, `Typicality`, `ConditionalWeights`, `Weighted`, `Prelude`) and `Becoming.SurvivingDraws` (`mass_any_le`), plus `Becoming.Flow` (`total_swap`) if it is not already reached. Checked against `check_becoming.py`: `WebEnsembles`, `Correlation`, `Typicality`, `ConditionalWeights`, `Weighted`, `Prelude`, `Flow`, `VotedElimination`, `SurvivingDraws` (l. 121), `Tolerance`, `Lasting`, `RisingIteration` and `Iteration` are all in `CORE`; none is in `INSTANCES` (12) or `APPLICATIONS` (7). Nothing imports `WebEnsembles` except the root `Becoming.lean`, so no cycle. Rule 9 has two options. The cylinder lemma could go into `Correlation` (a general law of product weightings), which is another row's landed module and needs its owner's yes. Or it stays in the new module and is said once there.

### 7. Records and homes touched

- **Home:** `theories/becoming/chapters/05-COLLECTIVES.md`, a new paragraph with a new anchor (for instance `r-kept-chains-below-one-over-degree`) placed **after `#r-rising-events-hold-together` (l. 150–151) and before `#r-tree-reach-keeps-a-floor-…` (l. 153)**. It would refer back to the connection events and forward to the tree as the case `Δ = 2`.
- **Answers to items in the record `rising-events-hold-together.json`:** its `does_not_show` scope item "No threshold for a whole web, giant component, critical kept share … is stated" is answered **in part**. A subcritical bound for every web of degree `≤ Δ` below the kept share `1/Δ` is stated; no giant component and no critical value are. That record's scope sentence would then be narrowed by its owner. Its `next_delta` (per-step share monotonicity) is not touched.
- The paragraph in `05-COLLECTIVES.md` l. 151 ("No threshold for a whole web … is stated") would need the same narrowing.

---

## Piece 4: the binary tree as a `WebEnsembles` web by proof

### 1. What exists already

**`TreeThreshold`** (statements read):

- `inductive Tree | leaf | node : Bool → Tree → Bool → Tree → Tree` (l. 93).
- `linkWeight p q : Bool → Nat` (`true ↦ p`, `false ↦ q`); `weight p q : Tree → Nat`, `leaf ↦ 1`, `node a l b r ↦ (linkWeight p q a * weight p q l) * (linkWeight p q b * weight p q r)` (l. 103).
- `joined : Tree → Bool`, `leaf ↦ true`, `node a l b r ↦ (a && joined l) || (b && joined r)` (l. 108).
- `branches l = openSteps [true, false] l` (l. 119). `graft x = .node x.1.1 x.1.2 x.2.1 x.2.2` (l. 122).
- `confs : Nat → List Tree`, `0 ↦ [.leaf]`, `n+1 ↦ (openSteps (branches (confs n)) (branches (confs n))).map graft` (l. 127).
- `whole p q n = mass (confs n) (weight p q) (fun _ => true)`, `reached p q n = mass (confs n) (weight p q) joined`, `cut p q n = mass (confs n) (weight p q) (fun t => !joined t)` (ll. 132–139).
- `Full : Nat → Tree → Prop`; `mem_confs`, `full_of_mem`, `distinct_confs : ∀ n, Distinct (confs n)`.
- `mass_succ` (l. 256): `mass (confs (n+1)) (weight p q) e = mass (openSteps (branches (confs n)) (branches (confs n))) (fun x => branchWeight p q x.1 * branchWeight p q x.2) (fun x => e (graft x))`.
- `mass_branches` (l. 236): `mass (branches l) (branchWeight p q) e = p * mass l (weight p q) (fun t => e (true, t)) + q * mass l (weight p q) (fun t => e (false, t))`.
- `share_le_first_moment` (l. 497): `theorem share_le_first_moment (p q n : Nat) : reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n`, proved by `reached_le_moment` and `moment_closed`.
- **Monotonicity in the kept share (`p : q`) on the tree: not found in what was read.** `share_nonrising` is monotonicity in depth `n`, for fixed `p`, `q`. **Positive correlation of two leaves being reached: not found.** `subtree_failures_independent` is the equality case for the two subtrees, explicitly marked as not a call of `Correlation.harris`.

**`Typicality`:** `courses`, `weight` as in piece 2.

**Listing tools** (statements read):

- `CountedCodes.total_perm (f : α → Nat) {l l' : List α} (p : l.Perm l') : total l f = total l' f` (l. 402, core; `List.Perm` is in `Init`). `LinearGluing.totalOf_perm` is the same for an ordered scale.
- `Prelude.distinct_map_on`: mapping one to one on the members keeps `Distinct`. `Prelude.length_le_of_matched` gives counts only, as the brief says.
- **A lemma "two `Distinct` lists with the same members are a `Perm`": not found in what was read.** `Coverage.Perm.length_eq`, `Decidedness.Perm.mem` and `ListFootprints.nodup_of_perm` go the other way.
- `ConditionalWeights.courses_add`, `mass_joinMap`, `mass_map`, `weight_append`, `Correlation.mass_succ`: what a mass-level coding would use (piece 2 §1).

### 2. The candidate targets

**U1 (a coding under which `confs n` lists `courses (2^(n+1) − 2)` once each).** The list-level statement (a `Perm`) is **true but the costly route**. The two listings run in different orders: `extend` alternates `true :: w`, `false :: w`, while `branches` lists all `true` branches, then all `false` ones. A `Perm` needs a "same members and both distinct" lemma that is not found. **The cheaper, sufficient form is the mass identity for every event**:
`code_mass : ∀ n (E : List Bool → Bool), mass (Typicality.courses (len n)) (weight p q) E = mass (confs n) (TreeThreshold.weight p q) (fun t => E (code t))`,
with `len 0 = 0`, `len (n+1) = (len n + 1) + (len n + 1)` (equal to `2^(n+1) − 2`, with no subtraction in the statement) and `code (node a l b r) = (a :: code l) ++ (b :: code r)`. The proof is by induction on `n`, for all `E` at once:
1. The course side splits by `courses_add (len n + 1) (len n + 1)`, `mass_joinMap`, `mass_map (· ++ u)` and `weight_append`, then `Correlation.mass_succ` on each `courses (len n + 1)`.
2. The tree side splits by `TreeThreshold.mass_succ`, `mass_joinMap` over `openSteps` and `mass_branches`.
3. The two sides meet by the induction hypothesis applied with events that depend on the outer variable.

The weight is kept by `weight_append` and `linkWeight`, one case each. This is **all that U2 and U3 need**. `Distinct` and decoding are not needed.

The second half of U1, that `joined` goes to a web event, has **two orientations**:
- **Reversed** (leaves start, links point to the parent): `ups parent = [(left, iₗ), (right, iᵣ)]`, `ups leaf = []`, `s₀ = isLeaf`. Then `joined t = orbit (keptThreshold (fun _ => 1) ups (code t)) s₀ n root`, **one formation's event**, so `kept_reach`, `kept_correlate` and `kept_share_mono` apply at `b = root` directly. **This is the orientation to take for U2 and U4.**
- **Forward** (root starts, links point to the children): `joined t` is `leaves.any (orbit … n)`, not one formation's event. It is still rising, so `WebEnsembles.ensemble_correlate` and `ensemble_share_mono` apply with `read = any over leaves` (`orbit_event_rising` takes any upward `read`). This orientation is the one for "reaching two leaves is positively correlated".

A sink formation "some leaf reached" is **impossible**: every link must be kept by a course step, and no step is always kept.

**Formations** can be paths from the root (`List Bool`, length `≤ n`). The position of the link into a path is computed with the coding: at depth `n+1`, left child `0`, right child `len n + 1`, then offsets `1` and `len n + 2` into the subtrees. It needs `entry (v ++ u) (v.length + i) = entry u i`, about 20 lines, not found as such, and `(code t).length = len n` for `Full n t`.

**U2.** True, given `code_mass` and the reach coding: `reached p q n = mass (courses (len n)) (weight p q) (fun w => orbit (keptThreshold (fun _ => 1) (treeUps n) w) isLeaf n root)`, and `whole p q n = (p + q) ^ len n` (`code_mass` at `E = fun _ => true`, then `mass_eq_total` and `Typicality.total_weight`; the closed form is a new corollary, not found stated). **The hardest step of the whole piece is the reach coding:** `joined t ↔ KeptReach (treeUps n) (code t) isLeaf n root`. It needs the depth-`(n+1)` web restricted to a subtree to be the depth-`n` web with positions shifted. Either reach is carried across a formation embedding with a position offset, or both sides are characterized by the same recursion `J (n+1) w = (w₀ && J n left) || (w_k && J n right)` and the web's reach is shown to obey it. The second is simpler: in a tree web, `KeptReach` into a node runs only through its descendants.

**U3, web laws read on the tree** (none is in `TreeThreshold` now):
- `kept_share_mono` gives, through U2 and `whole = (p+q)^len`: where `p * q' ≤ p' * q`, `reached p q n * whole p' q' n ≤ reached p' q' n * whole p q n`. **A new tree law**, monotone in the kept share; the tree module has only monotonicity in depth.
- `kept_correlate` (reversed web) at two nodes gives positive correlation of two subtrees' being joined; nested subtrees are trivial, disjoint subtrees independent. `ensemble_correlate` (forward web, `read` = a leaf) gives **positive correlation of reaching two leaves**, which is new.
- `kept_correlate` under every `ProductWeighting` gives the tree with **a weight per link**. The tree module has one weight; this follows only if `code_mass` is proved for a product weighting. With one weight it follows for `p : q` only. An implementer should prove `code_mass` for `weight p q` and leave the per-link form out, or do it once for `ProductWeighting` if cheap. It is probably not cheap: link positions then matter.

**Tree laws read on the web:** the recursion, the floor (`share_floor`, `floor_limit`), `share_le_four_over`, `threshold_floor`, `floor_iff` and `subcritical_rate` all become laws of **this one family of webs' root-reach event**. A floor for *other* webs needs the re-indexing law (piece 2 §4) and is out of this piece.

**U4 (the join with piece 2; `share_le_first_moment` byte-identical as a call of the web bound).** At `Δ = 2`, the target form of T1 on the reversed tree web, with `exactly … n root` equal to `orbit … n root` because the root is never reached before step `n`, gives `mass(…) * (p+q)^n ≤ (2p)^n * (p+q)^(len n)`, which **is** `share_le_first_moment` through U2. That needs an extra lemma: `orbit (n−1) root = false` on every course, by depth; `exactly` at `n = 0` is `isLeaf root = true`. In the reversed web, `oneLink` holds because each position is one link, and `(ups a).length ≤ 2`.

**Cost and placement under board rule 9** ("the special module imports it and derives its law from it, and the direct proof goes"):
- **No import cycle.** Nothing imports `TreeThreshold` except `TreeSubcritical` and the root, and nothing imports `WebEnsembles` except the root. `TreeThreshold` may import the piece-2 module.
- **The obstacle is placement.** The coding needs `Tree`, `confs` and `weight`, which are defined in `TreeThreshold` itself, so it cannot live in a module `TreeThreshold` imports. There are three options:
  - (a) **The coding inside `TreeThreshold`, before l. 497**, with `share_le_first_moment` keeping its statement byte for byte and its body becoming a call of the web bound. `TreeThreshold` grows by about 500–700 lines, to roughly 1500, and its import closure grows by `WebEnsembles`'s (`Tolerance`, `Lasting`, `RisingIteration`), so it and `TreeSubcritical` rebuild later in the chain.
  - (b) **A new module `TreeWeb`** importing `TreeThreshold` and the piece-2 module. It declares `share_le_first_moment` **moved** there under the same full name: `namespace Becoming.TreeThreshold` can be reopened in another file. `TreeThreshold` loses the theorem and `TreeSubcritical` imports `TreeWeb`; its call at l. 136 is unchanged. The statement stays byte-identical, and the record's `proof_bindings` (source `TreeThreshold.lean`) and the home's module pointer change.
  - (c) `TreeWeb` with a second, differently named derivation beside the old one: **ruled out by rule 9.**

  I judge **(b)** the better: `TreeThreshold`'s ensemble stays self-contained, the coding sits with the web, and only one theorem moves. (a) is the literal reading of "the special module imports it", and both satisfy rule 9. The owner (row MP, which landed `TreeThreshold`) decides.
- **Helpers left uncalled by `share_le_first_moment`:** `reached_le_moment`, `lines_pos`, `entry_le`, and through `moment_closed` also `moment_succ`, `branch_moment`, `spread_lines`, `twice_form`, `moment_step`, `moment_zero`; `lines`, `branchLines`, `moment` remain used by `Witness.moments` (l. 921). `moment_closed` itself is the exact first moment, a distinct fact. It can stay, or become the case of piece 2's **first-moment equality** through a further coding lemma `lines t = countTrue (keptChain (code t)) (bchains 2 n root)`, about 80 lines. With that lemma, `moment_closed` too derives from the web and the whole moment block goes. Without it, `moment_closed` and its helpers stay as a separate exact count and `reached_le_moment`, `lines_pos` and `entry_le` go.

### 3. Better forms

- `code_mass` **for every event** is stronger than U1's list statement and is exactly what is used.
- **The closed form** `whole p q n = (p + q) ^ (len n)` is new and falls out at once. It would also simplify `whole_succ`'s readers.
- **The tree's share is monotone in the kept share** (via `kept_share_mono`), and **reaching two leaves is positively correlated** (via `ensemble_correlate`). These are the two new tree laws that justify the coding beyond the join.
- **`moment_closed` as a case of piece 2's first-moment equality**: optional, §2.

### 4. Out of reach

- **A per-link weight on the tree** (a `ProductWeighting` version of `code_mass`): position bookkeeping across the coding is heavy. The nearest form is one weight `p : q`.
- **A floor for every web containing a binary tree**: it needs a mass law under re-indexing of positions by an injection, not found. The nearest form is the floor for the coded tree web only.
- **The `List.Perm` statement of U1** is in reach only with a "same members, both distinct" lemma that was not found (about 100 lines). It is not needed.

### 5. Size and risk

| Part | Lines |
|---|---|
| `code`, `len`, length lemma, `entry` over append | 50–70 |
| `code_mass` (induction for all events) | 150–250 |
| Tree web (`treeUps n` over paths, positions), `oneLink` and degree `≤ 2` for it | 80–120 |
| Reach coding `joined t ↔ KeptReach … n root` (the hardest step) | 200–350 |
| `whole` closed form, U2, the root never reached before `n` | 40–60 |
| U3 corollaries (share mono, forward-web correlation; the forward web's reach coding adds about 100) | 60–160 |
| U4: the re-derivation and the move | 30–50 |
| **Total** | **≈ 600–1050** |

**Risks:**
1. The reach coding over paths with position offsets. Choose formations and positions so that `entry (code (node a l b r)) (offset + i)` reduces by one `entry_append` lemma; prove reach by the shared recursion, not by a general embedding theorem.
2. Equations about `len` are definitional, `(len n + 1) + (len n + 1)`; never write `2^(n+1) − 2` in a statement.
3. Placement (a) or (b) touches a landed module and its record binding: the owner's yes is needed.
4. `decide` cannot check `code_mass` beyond depth 2 (`len 2 = 6`, 64 courses: fine; depth 3 has 16384, too slow). Witnesses at depths 0–2 only.

### 6. Imports and the ring rule

`TreeWeb` (option b) would import `Becoming.TreeThreshold` (core; it imports `ConditionalWeights`, `SituationTraces`) and the piece-2 module (core, through `WebEnsembles`); `TreeSubcritical` would then import `TreeWeb`. Under option (a), `TreeThreshold` itself imports the piece-2 module. All are in `CORE`; none is in `INSTANCES` or `APPLICATIONS`. No cycle: neither `WebEnsembles` nor anything below it imports a tree module.

### 7. Records and homes touched

- **`tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped.json`:** its `next_delta` is this piece verbatim ("Code each configuration as a course of 2^(n+1) − 2 independent steps … so that … positive association and kept-share monotonicity apply to it by proof term"). Its `does_not_show` correspondence item ("That the tree is a web of kept links … is a recognition: no coding into courses of independent steps is proved") is answered and would be removed or turned into a law. Its `proof_bindings` source changes under option (b).
- **`rising-events-hold-together.json`:** gains the tree as a proved case (a `related` link).
- **Home:** `05-COLLECTIVES.md` l. 154 (`#r-tree-reach-keeps-a-floor-…`). Its sentence "That reaching depth `n` is the connection event of a web of kept links … is a recognition: no coding into courses of independent steps is proved" is replaced by the proved coding, and the new tree laws (share monotone in `p : q`, two leaves positively correlated) are added there. `TreeThreshold.lean`'s header paragraph "Joins attempted (target 6)" (ll. 61–72) and its sentence on the stock neighbours are rewritten. `TreeSubcritical`'s record `next_delta` is untouched.

---

## How the two pieces join

1. **Piece 2's T1 in target form, at `Δ = 2` on the reversed tree web, is `share_le_first_moment`** once piece 4's `code_mass` and reach coding stand. That is the join by proof term, and it makes the tree's first-moment bound a case of the web's. Piece 2's first-moment equality likewise makes `moment_closed` a case, given a further coding lemma.
2. **The tree's lower bound is the sharpness wall for piece 2.** `TreeSubcritical.subcritical_rate`, read through the coding, shows that the rate `(Δp/(p+q))^n` of T1 cannot be improved, up to constants, at `Δ = 2`. So T3(c) becomes a theorem rather than a remark.
3. **Order:** piece 2's module first (it needs no tree), then piece 4's `TreeWeb`, which imports it. Piece 4's U3 (share monotonicity and correlation on the tree) needs only `WebEnsembles` and could land without piece 2; its U4 needs piece 2.

## Recommendation

**Piece 2: targets to freeze** (module `Becoming.KeptChains`, core, importing `WebEnsembles`, `SurvivingDraws`, `Flow`):

1. P2.1, **the cylinder law**: for every list of positions `is`, `mass (courses N) (weight p q) (fun w => is.all (entry w)) * (p+q)^is.length ≤ p^is.length * (p+q)^N` where `Distinct is`, with equality where also every member is `< N`.
2. P2.2, **the shortest chain**: from `exactly ups w s₀ n b = true`, a chain of `n` kept links through formations at exact distances `0 … n`. Under `oneLink`, its positions are distinct.
3. P2.3, **the first-moment equality** over a listed set of chains (the counterpart of `survivors_first_moment` / `moment_closed`).
4. P2.4, **T1, target form**: `(∀ a, (ups a).length ≤ Δ) → oneLink → mass (courses N) (weight p q) (fun w => exactly ups w s₀ n b) * (p+q)^n ≤ (Δ*p)^n * (p+q)^N`. **Source form** with `downs`, `covers` and `srcs`.
5. P2.5, **T2 at every step `t`**, with `Distinct all`, then the connection corollary through `kept_connected`.
6. P2.6, **walls**: degree (a star with 3 leaves), `oneLink` (two links on one step), each by `decide`.

**What the row must say stays unproved:** a giant component; any critical value on a lattice (only the bound below `1/Δ` holds on finite grids, as a reading); a lower bound or floor on general webs above `1/Δ` (false for paths; a floor for webs containing a coded tree needs a re-indexing law, not found); the sharp self-avoiding count `Δ(Δ−1)^(n−1)` unless it is taken; a comparison (coupling) theorem with a tree; limits in `N` or in the web's size.

**Piece 4: targets to freeze** (module `Becoming.TreeWeb`, core, importing `TreeThreshold` and `KeptChains`):

1. P4.1, `code`, `len`, and **`code_mass` for every event**.
2. P4.2, **the reversed tree web** `treeUps n` (paths, positions), with `oneLink` and in-degree `≤ 2`.
3. P4.3, **the reach coding**: `joined t = true ↔ KeptReach (treeUps n) (code t) isLeaf n root`, and the root is not reached before step `n`.
4. P4.4, **U2**: `reached p q n` is the mass of the root-reach event; `whole p q n = (p+q)^(len n)`.
5. P4.5, **U3**: the tree's share is nondecreasing in `p : q` (through `kept_share_mono`). Optionally, reaching two leaves is positively correlated (forward web, `ensemble_correlate`).
6. P4.6, **U4**: `TreeThreshold.share_le_first_moment` moved by name into `TreeWeb` (option b), statement byte-identical, proved by P2.4. `reached_le_moment`, `lines_pos` and `entry_le` retired; `moment_closed` kept, or made the case of P2.3 with one more coding lemma. **Needs row MP's yes as `TreeThreshold`'s owner**, and `TreeSubcritical`'s import changed.

**What stays out:** a per-link weight on the tree; the `List.Perm` form of the coding; a floor for other webs from the tree.

**Order of work:** P2.1 → P2.2 → P2.3/P2.4 → P2.6 → P2.5 (piece 2 can be frozen and land alone); then P4.1 → P4.2 → P4.3 → P4.4 → P4.5 → P4.6. Scratch-build one module at a time. **Estimated sizes:** piece 2 ≈ 700–1100 lines, piece 4 ≈ 600–1050 lines. **The two hardest steps** are P2.1's position shift and P4.3's reach coding.
