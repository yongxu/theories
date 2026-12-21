# dep-cut-resilience-v1 protocol

Status: frozen before any outcome data were collected. This is a pre-analysis registration on retrospective public data, not a prospective blind trial. Base commit `f2273b62de`, takeover branch `neon/takeover-01a296fd`.

## Question

[`HypergraphRegen.lean`](../../../formal/Dao/Alignment/Theory/HypergraphRegen.lean) says that a thing is rebuilt only when every prerequisite in one of its rules survives. A shock to a node without an admitted replacement therefore blocks everything above it. In a real software ecosystem, does that structural property predict how long a project stays exposed to real, unannounced upstream shocks? We compare it with naive size counts.

The shocks are OSV advisories (RustSec, GHSA) for crates.io. None of them was known at the snapshot instant T. Our code did not author them, and nothing in the predictors can see them.

## Substrate and sample (fixed before collection)

- Ecosystem: crates.io (Rust). This is disjoint from the Python repositories in `empirical/agents/l5-oss-commit-split-v3`.
- Snapshot instant: T = 2024-01-01T00:00:00Z.
- Roots: walk crates.io's all-time download ranking (`sort=downloads`, 100 per page, at most 10 pages, in order). Accept a crate when all of these hold:
  - it was created before 2023-01-01;
  - its repository URL (host/owner/repo) was not used by an earlier accepted root;
  - it has a non-yanked, non-pre-release version published before T;
  - the resolved graph at T has at least 10 transitive dependencies.

  Stop at 60 roots. Fewer than 30 roots means `UNDERPOWERED`.
- The ranking is read at collection time. It selects on popularity, not on outcomes.

## Resolution as of a past instant (`resolver.py`)

- Eligible versions: published at or before t and not yet yanked at t. Publication timestamps come from `deps.dev` v3 for crates with zero yanked releases (and `crates.io` `/versions` for all root crates, crates with any yanked release, or any version missing from `deps.dev`). crates.io does not publish yank times, so for a yanked version the API's `updated_at` is used as the yank time. During development we found that yanking rewrites that field: on 2026-12-02 every old `pin-project-lite` release except 0.1.12, 0.2.5 and 0.2.6 was yanked within seconds, and `futures-util` 0.3.0–0.3.30 are also yanked today. If versions yanked today were treated as never available, resolution at T would break. A metadata edit after a yank would delay the estimated yank time, which is a stated bias.
- Each requirement picks the newest eligible match. Requirements are grouped per crate and Cargo compatibility class (leftmost nonzero component), and each class picks the newest version matching all of its requirements. Conflicts are counted.
- Dependency kinds: normal and build. Dev dependencies are skipped. Target-specific dependencies are kept when their `cfg()` holds for `x86_64-unknown-linux-gnu`.
- Features: the root uses its `default` features. A dependency gets default features when any parent asks for them, plus every feature parents request. Optional dependencies switch on through `dep:`, implicit features, or `dep/feature`. Weak `dep?/feature` applies only if the dependency is on.
- Not modelled: lockfiles, `[patch]`, `links` conflicts, resolver-v2 feature separation, minimal-versions resolution. These are approximations, so the resolved graph is a replay, not a historical lockfile.

## Predictors at T (from the root's resolved graph at T only)

- `B1_direct`: number of distinct direct dependency nodes of the root.
- `B2_transitive`: number of nodes minus one.
- `B3_max_fanout`: largest number of distinct children of any node.
- **`H_rigid_cut` (primary)**: size of the single-fault regeneration cut, computed by [`mirror/hypergraph_cut.py`](../../../mirror/hypergraph_cut.py) `regeneration_cut`. Each package node needs its resolved release together with all of its dependencies (one conjunctive rule). A node also has an admitted replacement release when every parent requirement on it admits the next patch release of the resolved version. `H` counts the nodes whose single fault, meaning the loss of the resolved release, leaves the root unbuildable even when admitted replacements are allowed. On these graphs that is the number of nodes that have at least one incoming requirement which excludes the next patch: an exact pin, a cap, or a pre-release pin.
- `H2_extra_constraints` (secondary): distinct edges − (nodes − 1). This counts the extra parent constraints that all have to admit a replacement together.

Controls: `B2_transitive`, root `crate_size` at its T version, `age_days` (T minus the first release), and `activity_prior_365d` (root releases in [T − 365 d, T)).

## Outcome (collected only after the freeze)

- Candidate packages: every crate in the root's resolved graphs at T and at T + 91 k days, for k = 1…8.
- OSV records for those crate names (`querybatch`, then `vulns/{id}`). Records are grouped by aliases. A group is dropped if every record in it is withdrawn. Groups keep their crates.io `affected` entries and the earliest `published` time.
- Window: groups published in (T, T + 730 d].
- Exposure event: at the group's publication time t0, the root's newest release at t0 resolves to a graph that contains a version affected by the group.
- Lag: the first instant t in (t0, C] at which the root's resolution excludes every affected version. C = 2026-12-01T00:00:00Z. Candidate instants are the publication and yank times of releases of the root, of the affected crates, and of every ancestor of an affected node in the t0 graph. Without such an instant the lag is censored at C − t0.
- Root outcome **`Y` = exposure-days**, the sum of lags over the root's events.

## Hypotheses, tests and verdict rules

- **G0, data adequacy**: n_roots ≥ 30 and at least 15 roots with Y > 0. Otherwise the verdict is `UNDERPOWERED`.
- **G1, primary**: partial Spearman correlation between H and Y, controlling for the four controls. All variables are rank-transformed, both sides are residualized on the control ranks by OLS, and the residuals are correlated. The two-sided permutation p-value permutes the H residuals 100,000 times with seed 20261221 and is reported as (hits + 1)/(B + 1). PASS requires rho > 0 and p < 0.05. An exact permutation over 60! orderings is infeasible, so this Monte Carlo randomization test is the registered substitute.
- **G2, beats naive baselines**: the raw Spearman rho(H, Y) must exceed each of rho(B1, Y), rho(B2, Y) and rho(B3, Y).
- The verdict is `PASS` only if G0, G1 and G2 all pass. It is `DEFEATED_DEGENERATE` if H is constant across the sample, and `DEFEATED` otherwise.
- Secondary and diagnostic results carry no verdict weight:
  - the same partial test for H2;
  - H against non-informational exposure-days;
  - H against the event count;
  - an event-level one-sided permutation Mann–Whitney test: are lags longer when the affected node had a rigid incoming requirement at t0? This is a mechanism check that is partly mechanical by construction, so it is not evidence for the hypothesis;
  - the number of events absorbed at the same instant and the number censored.

## What would make this 过家家, and the guards

- Closed menu: the shocks are real third-party advisories published after T. The sample, the graph and the shock list are not authored by us.
- Circularity: H uses only requirement strings and versions at T. Y uses post-T advisories and post-T releases. Some coupling remains: a rigid requirement can block a later fix mechanically. That coupling is why the event-level check is labelled diagnostic, and why the primary test is at root level with size controls.
- A capability-free baseline that reproduces the effect: B1, B2 and B3 are that baseline. H must beat them (G2) and add information beyond size (G1).
- Development exposure, disclosed: before freezing, the author resolved graphs at T for a few crates (for example `reqwest`) to debug the resolver, inspected one OSV record (`RUSTSEC-2020-0016`) for schema, and queried OSV once for `reqwest` with no version filter (0 records). No outcome metric was computed before the freeze.

## Files

`cargo_semver.py`, `resolver.py`, `fetch.py`, `pipeline.py`, `analyze.py`, `freeze.py`, `../../../mirror/hypergraph_cut.py`, `test_dep_cut_resilience.py`. Raw responses are cached outside the repository (`DEPCUT_CACHE`). `data/snapshot.json` records the cache tree digest.
