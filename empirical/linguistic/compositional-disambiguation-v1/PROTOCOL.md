# compositional-disambiguation-v1

**PRE-REGISTERED.** The freeze is `FREEZE-SPEC.json`, written once by `freeze.py` before any arm is scored on real text. No result counts without a verified `FREEZE-SPEC.json`.

**Registration kind:** Pre-analysis registration on public Classical Chinese texts the project had already read (`archive/v1-final`, identical pinned blobs to `shared-roots-code-v1`). Not a blind test. Before freezing, we inspected only corpus run counts, `wen/atlas` H1 slot multiplicity, particle overlap with `A_slot`, and reversible-pair occurrence counts (`>= 20` in `TRAIN`). **No arm was scored on any real text (`TRAIN`, `TUNE`, `H1`, `H2`, `H3`) prior to freezing.** All arms and gates were validated strictly on synthetic worlds before freezing (`test_compositional_disambiguation.py`).

**Epistemic & Architecture Boundaries:**
- `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) — finite held-out classical corpora test specific falsifiable predictions; they never certify universal claims about Chinese or language in general.
- `normative_boundary`: `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`) — linguistic/structural performance carries no Alignment or normative prestige.
- `strict_single_run`: Once `FREEZE-SPEC.json` is committed, `run.py` is executed **once**. Results (`PASS`, `MIXED`, or `DEFEATED`) are reported verbatim with zero post-hoc tuning.

---

## 1. Question & Relation to `shared-roots-code-v1`

In `empirical/linguistic/shared-roots-code-v1`, flat single-character bags from `wen/atlas` (`W_dyn`, 166 mostly modern `H4` dynamics; `W_fam`, 7 families) were tested on left-only unseen bigram prediction (`p -> c`) and scored `TRACE` (`DEFEATED` in the ledger: 0.13% / 0.05% bit savings vs the 0.5% bar). Two structural blind spots were explicit in that design:

1. **No bilateral context or order:** A one-sided bigram reader (`p -> c`) ignores `before ++ _ ++ later` (`Dao.Core.Kernel.Expression.alikeIffReplaceable`) and cannot distinguish order reversals (`AB` vs `BA`, `Expression.orderAlsoShared`).
2. **Modern single-label bags instead of Pre-Qin functional slots:** 416/493 labels in `W_dyn` came from modern `H4` senses, whereas `wen/atlas` also assigns Pre-Qin `H1` functional/operator slots (`slot` across 12 syntactic-functional roles) to 496 folded characters.

This experiment tests a **genuinely different hypothesis** on the same pinned Classical Chinese texts:

> **Given an unordered 2-character bag `{A, B}` (`A ≠ B`) that naturally occurs in both orders `AB` and `BA` in Classical Chinese, how much out-of-sample order-disambiguation signal is carried by (1) ordered bilateral context `(l, r)` vs unordered neighbor bags `{l, r}` and one-sided contexts `l` / `r`, and (2) `wen/atlas` Pre-Qin `H1` functional slots (`W_slot`) vs frequency-matched random deals (`R_shuf`), a simple particle/content baseline (`P_func_A` / `P_func_all`), and same-size unsupervised distributional classes (`L_12`)?**

Alongside out-of-sample scoring, we instantiate the exact quadratic (`Fraction`) counterpart of `Dao.Analysis.Decision.ListenerLoss` (`threeParts`, `recordShowsTheSum`, `misreadNonneg`, `retellingAdds`) on the held-out empirical distributions to separate channel loss (`gap`) from finite-sample estimator error (`misread`).

---

## 2. Material, Cleaning, Overlap Mask, and Reversible-Pair Selection

- **Texts:** Exact same 158 pinned git blobs under `archive/v1-final` as `shared-roots-code-v1` (`INPUTS.json`), cleaned by `shared-roots-code-v1/build_inputs.py` and folded Traditional→Simplified via `shared-roots-code-v1/fold.tsv`. Nothing is downloaded and no corpus text is copied into `empirical/`.
  - `READ` (55 files): cut into 2,000-Han-character blocks; every 10th block is `TUNE` (5 blocks), the remaining 50 blocks are `TRAIN`.
  - `H1` (19 files: 尚書, 國語, 左傳): primary held-out set 1.
  - `H2` (83 files: 周易·易傳, 王陽明 傳習錄): primary held-out set 2.
  - `H3` (1 file: 雜阿含經 BS01): secondary cross-genre transfer set (reported, not gating).
- **Strict 4-character overlap filter on `H1`, `H2`, `H3`:** Using `read_windows(READ)` (12-char folded windows), any occurrence `(l, A, B, r)` inside a clause run is dropped if **any** non-boundary character in `{l, A, B, r}` falls inside a masked 12-char window that also appears in `READ`. Thus neither the target span nor its immediate bilateral frame touches any memorized `READ` passage.
- **Reversible pairs (selected strictly from `TRAIN`):**
  - Scan every adjacent 2-character span `(a, b)` inside clause runs of `TRAIN` with `a ≠ b`.
  - Canonical unordered pair key `pk = (min(a, b), max(a, b))`. Binary target `z = 1` if span is `pk[0] + pk[1]`, `z = 0` if `pk[1] + pk[0]`.
  - Left context `l` is the preceding character in the same clause run (or `"^"` at run start); right context `r` is the following character (or `"$"` at run end).
  - Keep `pk` iff `count_TRAIN(z = 1) >= 20` AND `count_TRAIN(z = 0) >= 20`.
- **Evaluation slices:**
  - `ALL`: all kept occurrences of selected pairs.
  - `INT`: interior occurrences with `l != "^"` and `r != "$"` (clause boundaries completely excluded so no model can rely on sentence-initial/final position).
  - `INT_UNSEEN`: occurrences in `INT` whose exact lexical bilateral frame `(pk, l, r)` never occurred in `TRAIN`.
  - `INT_BOTH_ATLAS` (diagnostic): occurrences in `INT` with both `l ∈ A_slot` and `r ∈ A_slot`.
  - `INT_BOTH_ATLAS_NONPART` (diagnostic): occurrences in `INT_BOTH_ATLAS` with neither `l` nor `r` in the 26-character classical particle list `PARTICLES_ALL`.

---

## 3. Character Representations & Strong Baselines

Let `A_slot` be the set of folded `wen/atlas/glyphs/*.json` characters (at the frozen commit) having at least one `H1` (Pre-Qin) sense (`|A_slot| = 496`). The single fold collision (`着`/`著`) is resolved deterministically by higher unfolded `TRAIN` frequency (`著`). Every character outside `A_slot` maps to `"rest"` in all `A_slot`-scoped class arms; clause boundaries `"^"` and `"$"` stay distinct in `Slice ALL` and do not occur in `Slice INT`.

| Arm | Channel / Mapping | Description |
|---|---|---|
| `B0` | `pk` | Flat unordered character-bag prior `{A, B}` (no context) |
| `B_unordered` | `(pk, {l, r})` | Unordered neighbor multiset (knows which neighbors appear, not left vs right) |
| `B_left` | `(pk, l)` | Left-only lexical context (one-sided channel of `shared-roots-code-v1`) |
| `B_right` | `(pk, r)` | Right-only lexical context |
| `M_bilat_lex` | `(pk, l, r)` | Ordered bilateral lexical frame with Naive Bayes + joint backoff |
| `W_slot` | `(pk, S(l), S(r))` | Primary (first-listed) Pre-Qin `H1` functional slot from `wen/atlas` (12 classes on `A_slot`) |
| `W_fam` | `(pk, F(l), F(r))` | `wen/atlas` 7 families on `A_slot` |
| `P_func_A` | `(pk, P_A(l), P_A(r))` | Simple 2-class `{particle, content}` baseline on the **same** `A_slot` (19 particles in `A_slot`) |
| `P_func_all` | `(pk, P_all(l), P_all(r))` | Simple 2-class `{particle, content}` baseline on **all** characters (26 folded classical particles: `不与为之乎也于以凡则及哉可必所故无未焉矣者而若莫非其`) |
| `L_12` | `(pk, L12(l), L12(r))` | 12 unsupervised distributional classes on `A_slot`, learned strictly from `TRAIN` bigrams by mutual-information exchange clustering |
| `L_7` | `(pk, L7(l), L7(r))` | 7 unsupervised distributional classes on `A_slot` (same cardinality as `W_fam`) |
| `R_shuf` | 999 random deals of `W_slot` | Frequency-stratified permutations of `W_slot` inside 10 equal `TRAIN`-frequency bins of `A_slot` (pure-stdlib `random.Random(20261222 + i)`, `i = 0..998`) |
| `M_hybrid_slot` | Lexical `(l, r)` backed off to `W_slot` | Tests whether `W_slot` reduces out-of-sample `misread` on unseen interior lexical frames |
| `M_hybrid_L12` | Lexical `(l, r)` backed off to `L_12` | Learned-class counterpart to `M_hybrid_slot` |

---

## 4. Exact Rational (`int`/`Fraction`) Estimator & Scoring

All primary predictions, scores, and `ListenerLoss` decompositions use **exact `int` / `fractions.Fraction`** arithmetic (zero floating-point rounding).

- **Pair prior:** `p0(pk) = Fraction(n_TRAIN(pk, 1) + 1, n_TRAIN(pk) + 2)`.
- **Exact rational quantization grid:** Every raw probability `f ∈ (0, 1)` is mapped via exact rational round-half-to-even (`round(f * Q)`) onto `m ∈ {1, ..., Q - 1}` with `Q = 10000`, yielding `q = Fraction(m, 10000)`. Clamping to `[1/10000, 9999/10000]` enforces strict `AbsCont` (`0 < q < 1`), guaranteeing `misread >= 0` for both Brier and log2 cross-entropy.
- **Single-key estimator (`B_left`, `B_right`):**
  `raw(pk, k; alpha) = (n(pk, k, 1) + alpha * p0(pk)) / (n(pk, k) + alpha)`, tuning `alpha ∈ ("prior", 1, 2, 5, 10, 20, 50, 100)` on `TUNE`.
- **Symmetric unordered neighbor-bag estimator (`B_unordered`):**
  Uses the **exact same** 24-point `(alpha_1, alpha_2)` Naive Bayes + joint backoff architecture as `M_bilat_lex`, except left and right neighbor counts are pooled into position-blind single-neighbor counts `n_any(pk, c) = n_L(pk, c) + n_R(pk, c)` and unordered joint pair counts `n_unord(pk, {l, r})`. Thus `B_unordered` and `M_bilat_lex` have identical backoff capacity and differ **solely** in whether left-vs-right position is preserved (`Expression.orderAlsoShared`).
- **Ordered bilateral estimator (`M_bilat_lex`, `W_slot`, `W_fam`, `P_func_A`, `P_func_all`, `L_12`, `L_7`, `R_shuf`):**
  1. Left/right smoothed posteriors `qL`, `qR` with `alpha_1 ∈ ("prior", 2, 5, 10, 20, 50)` (`"prior"` sets `q_nb = p0(pk)`).
  2. Exact rational Naive Bayes combination:
     `q_nb = (qL * qR * (1 - p0)) / (qL * qR * (1 - p0) + (1 - qL) * (1 - qR) * p0)`.
  3. Joint bilateral backoff:
     `raw = (n(pk, (gl, gr), 1) + alpha_2 * q_nb) / (n(pk, (gl, gr)) + alpha_2)` for `alpha_2 ∈ ("none", 2, 10, 50)` (`"none"` sets `raw = q_nb`).
  Every arm and every random deal tunes `(alpha_1, alpha_2)` on the matching `TUNE` slice (`TUNE[ALL]` for `ALL`, `TUNE[INT]` for `INT`), breaking ties deterministically toward stronger shrinkage (`"prior"` > larger `alpha_1`; `"none"` > larger `alpha_2`). Notice `("prior", "none")` equals `B0`, so no arm is forced to overfit noise.
- **Hybrid estimator (`M_hybrid_slot`, `M_hybrid_L12`):** Replaces `p0(pk)` in the lexical bilateral estimator with the class prediction `q_base = q_struct(pk, l, r)` (where `q_struct` was tuned on `TUNE[INT]`), and tunes lexical `(alpha_1, alpha_2)` on `TUNE[INT_UNSEEN]` (compared against `M_bilat_lex` tuned on `TUNE[INT]` and also reported when tuned on `TUNE[INT_UNSEEN]`).
- **Primary metrics (exact `Fraction`):**
  - **Brier loss:** `Brier(q) = sum_i (Q * z_i - m_i)^2 / (N * Q^2)` (lower is better; strictly proper).
  - **Accuracy:** `Acc(q) = count((m_i >= Q // 2) == (z_i == 1)) / N` (higher is better).
- **Companion diagnostic (float):** Mean log2 cross-entropy in bits (`-mean(log2(q_i if z_i == 1 else 1 - q_i))`).
- **Exact `ListenerLoss` Brier 3-part decomposition (`Fraction`):**
  For source `X = (pk, l, r)`, channel `Y = K(X)`, and quantized listener `q(Y)`:
  `loss(Y, q) = undecided(X) + gap(X -> Y) + misread(Y, q)`
  where `undecided(X) = E[p_X(1 - p_X)]`, `gap(X -> Y) = E[(p_X - p_Y)^2]`, and `misread(Y, q) = E[(p_Y - q(Y))^2]`.
  For any coarsening `Y -> V`, `retellingAdds` states `gap(X -> V) = gap(X -> Y) + gap(Y -> V)`.
  *Epistemic note:* On finite held-out text, singleton lexical frames `(pk, l, r)` have empirical `p_X ∈ {0, 1}`, so empirical `undecided(X)` understates true world uncertainty (`验 ⊭`). The decomposition is an exact algebraic audit of empirical channel capacity vs estimator misread; all generalization verdicts `H1..H3` and `H4b` rest solely on out-of-sample `TRAIN -> TUNE -> H1/H2` scores.

---

## 5. Pre-Registered Hypotheses & Pass/Defeat Gates

Every gate below is evaluated on **BOTH** `H1` and `H2` in exact `Fraction` arithmetic (no rounding tolerance).

### H1 — Bilateral Order Beats Flat Bag, Unordered Neighbor Bag, and Both One-Sided Contexts
- **Gate (`H1` PASS iff ALL hold on BOTH `H1` and `H2`):**
  1. On `Slice ALL`:
     - `(B0 - M_bilat_lex) / B0 >= Fraction(1, 5)` (`>= 20%` relative Brier reduction over flat bag `{A, B}`),
     - `(B_unordered - M_bilat_lex) / B_unordered >= Fraction(1, 10)` (`>= 10%` relative Brier reduction over unordered neighbor bag `{l, r}`),
     - `B_left - M_bilat_lex >= Fraction(1, 100)` (`>= 0.01` Brier gain over left-only `l`),
     - `B_right - M_bilat_lex >= Fraction(1, 100)` (`>= 0.01` Brier gain over right-only `r`).
  2. On `Slice INT` (zero boundary markers `^`/`$`):
     - `M_bilat_lex < min(B0, B_unordered, B_left, B_right)`, AND
     - `(B_unordered - M_bilat_lex) / B_unordered >= Fraction(1, 20)` (`>= 5%` relative Brier reduction over unordered interior neighbors).

### H2 — Wen Classical `H1` Functional Slots (`W_slot`) Carry Structural Signal on Interior Contexts
- **Gate (`H2` PASS iff ALL hold on BOTH `H1` and `H2` on `Slice INT`):**
  1. `W_slot < B0`,
  2. Exact permutation p-value among `W_slot` + 999 `R_shuf` deals satisfies `Fraction(1 + count(deal <= W_slot), 1000) <= Fraction(5, 1000)` (`p <= 0.005`), AND
  3. Relative Brier reduction vs median random deal `R_med` satisfies `(R_med - W_slot) / R_med >= Fraction(1, 50)` (`>= 2%`).

### H3 — Anti-Confound Gate: `W_slot` vs Simple Particle Baseline (`P_func_A`) and Learned `L_12`
- **Gate (`H3` PASS iff BOTH `H3a` and `H3b` hold on BOTH `H1` and `H2` on `Slice INT`):**
  - **H3a (Beyond particles on same `A_slot`):** `(P_func_A - W_slot) / P_func_A >= Fraction(1, 100)` (`>= 1%` relative Brier reduction over 2-class `{particle, content}`).
  - **H3b (Competitive with same-size learned classes):** `W_slot <= L_12 * Fraction(1005, 1000)` (within `0.5%` relative Brier loss of unsupervised 12-class `L_12`).
  *(Comparison vs full-vocabulary 26-particle `P_func_all` and ablation on `INT_BOTH_ATLAS_NONPART` are reported alongside as pre-registered diagnostics.)*

### H4 — Exact `ListenerLoss` Conservation & Hybrid Backoff on Unseen Interior Frames
- **H4a (Algebraic conservation):** Across all evaluated channels on `H1`, `H2`, and `H3`, `loss - (undecided + gap + misread) == Fraction(0, 1)`, `misread >= Fraction(0, 1)`, and `retellingAdds` residual `== Fraction(0, 1)`.
- **H4b (Falsifiable hybrid generalization):** On `Slice INT_UNSEEN` (interior frames `(pk, l, r)` unseen in `TRAIN`), `M_hybrid_slot < M_bilat_lex` on BOTH `H1` and `H2` (with `M_hybrid_L12` reported beside it).
- **Gate:** `H4` PASS iff BOTH `H4a` and `H4b` hold.

### Overall Verdict Rule
- **`PASS`**: `H1`, `H2`, `H3`, and `H4` all `PASS`.
- **`MIXED`**: At least one of `H1..H4` is `PASS` and at least one is `DEFEATED`.
- **`DEFEATED`**: `H1`, `H2`, and `H3` are all `DEFEATED`.

### Pre-Freeze Forecast (Recorded Before Scoring, Not a Gate)
We forecast **`MIXED`**: `H1` (`PASS`, bilateral order strongly separates reversible pairs even inside clauses), `H2` (`PASS`, Pre-Qin `H1` functional slots beat frequency-matched random shuffles), `H3` (`DEFEATED` or borderline — `L_12` or `P_func_A` may match or beat `W_slot`), and `H4a` (`PASS`) with `H4b` genuinely uncertain.
