# WEN8 Structural MDL Compression & Verified Online 凝字机 Report

**Track:** WEN8 Wave 1A (`w8-mdl-compressor`)  
**Tooling:** [mdl_compressor.py](file:./mdl_compressor.py) · [test_mdl_compressor.py](file:./test_mdl_compressor.py)  
**Verification Scope:** Strictly `EXACT_LEAN=0` (zero `lean`/`lake` invocations, pure Python 3.11+ `int` / `fractions.Fraction`, zero bare `assert`, zero `float` literals). Every accepted abstraction is dual-kernel verified via `node --no-maglev` against `daoli_elab_wasm.wasm` (`goal_origin === "daoli-goal"`), frozen `daoli_kernel_wasm.wasm` (`178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`, `op 1` `stratum === "S1"`), and self-hosted `wen-kernel.wasm` (`194,449 B`, SHA-256 `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4`, `0` imports, `WebAssembly.validate === true`, `op 1` matching + byte-identical `op 2` 0-axiom Lean 4 export).

---

## 1. Corpus Baseline: Structural AST/DAG vs UTF-8 Bytes

We parsed all **19** Classical Wen modules (`13` L0 modules in `daoli-wasm/wen-becoming/*.wen` totaling `373` distinct L0 theorems / `925` source `律` declarations, and `6` M4 modules in `daoli-wasm/wen-meta/*.wen` totaling `293` exported M4 theorems / `298` source `律` declarations) plus read-only WEN7 salvage baselines (`refs/salvage/wen7-w1-foundation-design-20261208` and `refs/salvage/wen7-w2-p1p4-core-20261208`).

Each AST is alpha-normalized (De Bruijn binder indices + surface sugar canonicalization: `同于` $\equiv$ `=`, `由 A 至 B` $\equiv$ `A → B`, `命` $\equiv$ `Prop`, `自同` $\equiv$ `DEq.refl`, `同之归` $\equiv$ `DEq.rec`, etc.) and hash-consed into a maximal sharing DAG.

### 1.1 Per-File Measurements (`wen-becoming/` L0 + `wen-meta/` M4)

| Group | File | Lines (Tot/Code) | UTF-8 Bytes | Tokens | Source `律` / `定` / `型` | AST Nodes | Per-File DAG Nodes | Exact `B / AST` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| L0 | `验界.wen` | 41 / 36 | 2,714 | 1,163 | 10 / 2 / 1 | 803 | 336 | 3.38 |
| L0 | `观盲.wen` | 308 / 293 | 28,621 | 11,796 | 91 / 23 / 8 | 9,787 | 3,168 | 2.92 |
| L0 | `对角.wen` | 142 / 121 | 11,432 | 4,352 | 39 / 10 / 4 | 3,332 | 1,283 | 3.43 |
| L0 | `迭核.wen` | 193 / 164 | 17,507 | 6,313 | 43 / 12 / 4 | 5,500 | 1,835 | 3.18 |
| L0 | `合阻.wen` | 485 / 416 | 48,994 | 18,962 | 73 / 32 / 14 | 15,341 | 5,257 | 3.19 |
| L0 | `耗散.wen` | 526 / 447 | 47,349 | 19,425 | 47 / 51 / 10 | 16,310 | 5,114 | 2.90 |
| L0 | `耗散下.wen` | 498 / 446 | 46,574 | 17,261 | 25 / 54 / 8 | 15,630 | 4,735 | 2.98 |
| L0 | `存核.wen` | 562 / 484 | 48,365 | 18,635 | 89 / 43 / 13 | 14,293 | 5,271 | 3.38 |
| L0 | `存核下.wen` | 371 / 341 | 34,987 | 14,477 | 56 / 27 / 8 | 11,390 | 4,151 | 3.07 |
| L0 | `限计.wen` | 730 / 637 | 52,908 | 19,428 | 115 / 27 / 5 | 14,551 | 5,130 | 3.64 |
| L0 | `限计下.wen` | 789 / 704 | 58,001 | 20,780 | 132 / 22 / 3 | 19,042 | 5,293 | 3.05 |
| L0 | `独界上.wen` | 704 / 627 | 49,897 | 13,317 | 131 / 54 / 7 | 10,784 | 3,750 | 4.63 |
| L0 | `独界下.wen` | 473 / 421 | 39,024 | 10,237 | 74 / 32 / 10 | 7,800 | 2,636 | 5.00 |
| **L0 Sum** | **13 files** | **5,822 / 5,137** | **486,373** | **176,146** | **925 / 379 / 95** | **144,563** | **47,959** (global **36,185**) | **3.36** |
| M4 | `层次代数.wen` | 510 / 413 | 36,475 | 10,841 | 59 / 17 / 9 | 8,012 | 2,787 | 4.55 |
| M4 | `污点不干涉.wen` | 514 / 424 | 40,919 | 10,061 | 54 / 21 / 7 | 7,166 | 2,342 | 5.71 |
| M4 | `受限可靠.wen` | 413 / 343 | 29,702 | 9,078 | 32 / 24 / 8 | 6,460 | 2,120 | 4.60 |
| M4 | `擦除保义.wen` | 436 / 361 | 32,191 | 8,074 | 30 / 24 / 8 | 5,575 | 1,808 | 5.77 |
| M4 | `文核规约.wen` | 609 / 522 | 49,330 | 12,003 | 37 / 28 / 9 | 8,856 | 2,951 | 5.57 |
| M4 | `解码归约规约.wen` | 790 / 657 | 51,910 | 16,374 | 86 / 54 / 19 | 13,181 | 4,970 | 3.94 |
| **M4 Sum** | **6 files** | **3,272 / 2,720** | **240,527** | **66,431** | **298 / 168 / 60** | **49,250** | **16,978** (global **14,599**) | **4.88** |
| **Total** | **19 files** | **9,094 / 7,857** | **726,900** | **242,577** | **1,223 / 547 / 155** | **193,813** | **64,937** (global **50,161**) | **3.75** |

### 1.2 Read-Only Comparison vs WEN7 Salvage Baselines

| Salvage Artifact (`refs/salvage/wen7-*`) | Lines (Tot/Code) | UTF-8 Bytes | Tokens | `律` / `定` / `型` | AST Nodes | DAG Unique Nodes |
|---|---:|---:|---:|---:|---:|---:|
| `daoli-wasm/wen-core/素序.wen` (w1 & w2 identical) | 86 / 77 | 7,336 | 2,978 | 11 / 13 / 9 | 2,062 | 806 |
| `daoli-wasm/wen-core/一观盲.wen` (w2 Pillar 1) | 240 / 215 | 16,952 | 6,433 | 19 / 14 / 0 | 4,514 | 1,510 |
| `daoli-wasm/wen-core/四展开.wen` (w2 Pillar 4) | 192 / 163 | 11,695 | 4,353 | 18 / 10 / 1 | 3,088 | 1,218 |

### 1.3 Why AST/DAG Structural MDL Differs Fundamentally from UTF-8 Byte Ratios

1. **Surface Encoding Skew (`2.90` vs `5.77` Bytes/AST node):** In `wen-becoming/` (`耗散.wen` `2.90 B/AST`, `观盲.wen` `2.92 B/AST`), `compress-v2` syntax uses 1–3 byte ASCII/symbolic operators (`=`, `->`, `⟨a,b⟩`), whereas `独界下.wen` (`5.00 B/AST`) and `wen-meta/` (`擦除保义.wen` `5.77 B/AST`, `污点不干涉.wen` `5.71 B/AST`) use Classical Han connectives (`同于` = 6 B vs `=` = 1 B; `由...至...` = 6 B vs `->` = 2 B; multi-character Han identifiers = 6–15 B). A byte-level compressor can gain ~`2x` merely by renaming Han identifiers to 1-byte ASCII names (`a`, `b`, `x`), destroying human auditability without removing a single structural node.
2. **Alpha-Equivalence & Structural Identity:** Our canonical AST maps `x = y` and `x 同于 y`, `A → B` and `由 A 至 B`, and alpha-renamed binders (`α` vs `U` vs `S`) to the exact same AST structure. Cross-file hash-consing immediately drops the sum of per-file DAGs from `64,937` to **`50,161`** global DAG unique nodes (`14,776` pure cross-file duplicate nodes), and total AST nodes from `193,813` down to `50,161` (`3.86x` raw-to-DAG redundancy).
3. **True MDL Charges for Abstraction Definitions (`|B_0| + |Dict| + |Corpus'|`):** Unlike raw DAG sharing (which ignores the cost of naming/parameterizing abstractions) or UTF-8 gzip (which conflates lexical repetition with semantic reuse), structural MDL charges `|B_0| = 34` basis atoms (from `drafts/2026-12-08-wen-finite-basis/basis_table.json`), plus the full AST size of every learned dictionary entry (including hole/free-variable binders), plus the rewritten corpus AST size.

---

## 2. Exact Structural MDL Results (Verified Online 凝字机)

Running `VerifiedLibraryLearner` (`max_rounds = 16`, De Bruijn closure penalty enabled on open subtrees) over the full 19-file L0 + M4 corpus:

| Metric | Value (Exact `int` / `Fraction`) | Notes |
|---|---:|---|
| Basis Size `\|B_0\|` | **`34`** | Exact count from `basis_table.json` |
| `MDL_before` | **`193,847`** | `34 + 0 + 193,813` AST nodes |
| `MDL_after` | **`173,493`** | `34 + 8,559 (140 dict entries) + 164,900 (rewritten corpus)` |
| Exact Structural Savings | **`20,354` AST nodes** | `193,847 - 173,493` |
| Exact Compression Ratio | **`193847 / 173493`** | `~1.117x` over 16 online verified rounds |
| Exact Structural Reduction | **`20354 / 193847`** (`10.50%`) | Strict monotone reduction (`delta_mdl < 0` on all 140 accepted) |
| Kernel Rejections in Negative Tests | **3 / 3 rejected** | MDL-increasing (`delta_mdl = +5`), ill-typed (`0 = succ 0`), and `[S3]`-tainted candidates all rejected |

---

## 3. Testing Ren's Conjecture: Convergence onto `B_0` + `素序` + `四柱` vs Novel Emergent Patterns

Grouping all **140** dual-kernel verified abstractions learned online by convergence category:

| Category | Verified Dictionary Entries | Net AST Nodes Saved (`-∑ delta_mdl`) | Share of Total Savings | Empirical Findings |
|---|---:|---:|---:|---|
| **`素序` (Shared Logical/Order/List Foundation)** | **37** | **6,409** | **31.49%** | Directly rediscovered `Exists` (12x), `Le` (12x), `fstP` (12x+5x), `sndP` (12x+5x), `eq_subst` (10x+5x), `List` (10x), `eq_symm` (9x+5x), `isZero` (9x), `eq_trans` (8x+3x), `le_of_succ_le` (8x), `succ_le_succ` (7x), `le_trans` (6x), `congrSucc` (6x), `congr_arg` (5x), `ex_elim` (5x+4x), `le_pred`/`le_of_succ_le_succ` (5x+3x), `dadd_succ` (5x+2x), `add_le_add` (4x), `数同`/`natEq` (4x), `not_succ_le_self` (4x), `add_comm` (4x+2x), `da_comm` (2x), `da_zero` (2x), `Mem` (3x+2x), `pred` (5x). |
| **`四柱` (Mother-Pillar Cores)** | **4** | **656** | **3.22%** | Directly rediscovered `OrderedScale` (5x, `-419`), `Box` (5x, `-91`), `Closed` (4x, `-74`), plus `OrderedScale`/`DiscreteDissipative` structures across `合阻`/`耗散`/`耗散下`/`存核`/`存核下`/`观盲`/`验界`. |
| **`M4_Meta` (Meta-Kernel Helpers)** | **1** | **119** | **0.58%** | `natEq` (3x across `wen-meta/*.wen`, `-119`). |
| **`Novel` (Emergent Proof/Subgraph Combinators)** | **98** | **13,170** | **64.70%** | High-frequency relational Pi-chains, curried eliminator lambda wrappers, and tactic skeletons not explicitly named as standalone lemmas in `素序`/`四柱`. |
| **Total** | **140** | **20,354** | **100.00%** | Every entry verified `daoli-goal` + `S1` on both kernels with byte-identical Lean 4 export. |

### 3.1 Top Verified `素序` & `四柱` Rediscoveries (Sample)

| Learned ID | Tag | Occurrences | Dict Cost | `delta_mdl` | Source Corpus Names |
|---|---|---:|---:|---:|---|
| `R00_hoist_le_of_succ_le_16` | `素序` | 8 | 63 | `-433` | `le_of_succ_le` |
| `R00_hoist_OrderedScale_59` | `四柱` | 5 | 106 | `-419` | `OrderedScale` |
| `R00_hoist_add_le_add_145` | `素序` | 4 | 137 | `-407` | `add_le_add` |
| `R00_hoist_succ_le_succ_50` | `素序` | 7 | 67 | `-395` | `succ_le_succ` |
| `R00_hoist_eq_subst_1` | `素序` | 10 | 43 | `-377` | `eq_subst` (L0 `{A:Type u}` variant) |
| `R01_hoist_Le_11` | `素序` | 12 | 28 | `-296` | `Le` |
| `R01_hoist_le_trans_15` | `素序` | 6 | 59 | `-289` | `le_trans` |
| `R01_hoist_eq_symm_12` | `素序` | 9 | 29 | `-223` | `eq_symm` |
| `R01_hoist_eq_trans_13` | `素序` | 8 | 33 | `-223` | `eq_trans` |
| `R02_hoist_fstP_22` / `R02_hoist_sndP_23` | `素序` | 12 / 12 | 18 / 18 | `-186` / `-186` | `fstP` / `sndP` |
| `R02_hoist_Exists_0` | `素序` | 12 | 16 | `-164` | `Exists` |
| `R05_hoist_Box_2` / `R07_hoist_Closed_2` | `四柱` | 5 / 4 | 24 / 26 | `-91` / `-74` | `Box` / `Closed` |

### 3.2 Novel Emergent High-Savings Combinators (Beyond `素序` + `四柱`)

1. **Relational Curried `Pi`-Chain Combinators (`R00_comb_Pi_218`, `R00_comb_Pi_221`, `R00_comb_Pi_241`, `R01_comb_Pi_223`):** Repeating invariant/step-preservation implication chains `∀ x y, R x y → P x → ...` occur `29–98` times (`-288` to `-491` AST nodes each).
2. **`OrderedScale.rec` Projection Lambdas (`R01_comb_Lam_243`, `R01_comb_Lam_244`, `R01_comb_Lam_245`):** Repeated 8-binder eliminator lambdas (`OrderedScale.rec ... (fun z ad le hr ht hza haz ha => ...)` duplicated verbatim across `OS_zero`/`OS_add`/`OS_le`/`OS_le_refl`/`OS_add_le` in `耗散.wen` & `耗散下.wen`) save `-273` AST nodes each (`5` occurrences each).
3. **Destruct-and-Exact Tactic Blocks (`R00_comb_By_215`, `delta_mdl = -368`):** Repeated `拆 ... 曰 ⟨...⟩、确 ...` proof skeletons recur across `观盲`/`存核`/`限计`/`解码归约规约`.
4. **Empirical Universe/Implicitness Split (`L0` vs `M4`):** Notice that `eq_subst`, `eq_symm`, `eq_trans`, `fstP`, `sndP`, `ex_elim` split into two exact hoist clusters (`10x` in L0 with `{A:Type u}` vs `5x` in M4 with `(A:Sort u)`). Standardizing `素序` on `Sort u` (or unifying implicitness) directly collapses that split.

---

## 4. Verification Receipt

```sh
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest daoli-wasm/wen-ideal/test_mdl_compressor.py -v
```
- **Pure-Python AST audit:** `0` bare `assert`, `0` `float` literals, `0` absolute home paths, `0` `lean`/`lake` calls.
- **Frozen kernel check:** `daoli_kernel_wasm.wasm` (`178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`) untouched.
- **Negative controls:** MDL-increasing (`delta_mdl = +5`), ill-typed (`0 = 继 0`), and `[S3]`-tainted (`愿` offer leaked to `S1`) candidates all rejected cleanly.
