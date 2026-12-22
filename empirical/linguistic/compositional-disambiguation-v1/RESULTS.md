# compositional-disambiguation-v1: results

**Outcome: `DEFEATED` (`H1: DEFEATED`, `H2: DEFEATED`, `H3: DEFEATED`, `H4: DEFEATED` [`H4a: PASS` (algebraic code check), `H4b: DEFEATED`]).**

The pre-registered plan is [PROTOCOL.md](PROTOCOL.md), frozen in [FREEZE-SPEC.json](FREEZE-SPEC.json) (commit `eab6a89b48`, sha256 `6f28292f56dafa3af2c709787ed797cb00f857484cf6dc936f2e0f5f55e1528b` — verify via `freeze.py verify`) **before any arm was scored on any real text**. It is not a blind test: the texts (`archive/v1-final`) are public, `shared-roots-code-v1` scored the same pinned corpora about 20 minutes earlier in the repository, and `build_dataset.py counts` (which prints held-out slice counts without scoring any arm) was run before freezing. It was scored **once**, on 22 December 2026, with zero post-hoc tuning. One protocol deviation (`H4a` channel scope) and one `PROTOCOL.md` block-count typo (`50/5` vs actual `208/23`) are recorded verbatim in Section 5 without modifying any frozen file. All exact `int`/`Fraction` numbers are in [RESULTS.json](RESULTS.json).

> **Epistemic Boundaries:**
> - `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
> - `normative_boundary`: `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`)
> - Pure Python 3 standard library (`fractions.Fraction`, `int`), `$0.00 USD` offline CPU run, zero Alignment prestige borrowed.

---

## 1. Plain-English Answer

After `shared-roots-code-v1` defeated flat single-character bags of `文` (`W_dyn`, `W_fam`) on left-only unseen bigram compression, we tested a different hypothesis on the same pinned Classical Chinese corpora: disambiguating **240 naturally reversible 2-character pairs** (`AB` vs `BA`, e.g. `之谓/谓之`, `者也/也者`, `之道/道之`, `不以/以不`) out-of-sample on `H1` (尚書/國語/左傳, `n=4,493`), `H2` (周易·易傳 + later commentaries such as 正義/外傳/略例 + 王陽明 傳習錄, `n=7,970`), and `H3` (雜阿含經, `n=18,067`, reported only).

1. **`H1` is `DEFEATED` (`5/6` sub-checks passed on both `H1` and `H2`; `ALL` vs `B_unordered` fell well short of the `10%` bar).**
   - `M_bilat_lex` reduced exact Brier loss over flat character-bag prior `B0` by **33.37% (`H1`) / 38.10% (`H2`)** (`ALL`) and **28.64% / 36.95%** (`INT`), and beat both one-sided channels `B_left` and `B_right` by `0.025–0.031` Brier points.
   - On interior contexts (`INT`, zero clause boundaries `^`/`$`), ordered `M_bilat_lex` beat the unordered neighbor-bag baseline `B_unordered` by **7.10% (`H1`)**, **9.45% (`H2`)**, and **7.10% (`H3`)**, clearing the pre-registered `>= 5%` interior bar on all three corpora.
   - On `ALL`, however, `M_bilat_lex` beat `B_unordered` by only **4.55% (`H1`)** and **6.82% (`H2`)**, falling well short of the pre-registered `10%` bar (`all_vs_Bunordered_ge_10pct`). Two factors contribute: (a) distinct boundary symbols `^` and `$` already indicate side inside an unordered set `{^, r}` or `{l, $}`, and (b) even on pure interior spans (`INT`, no boundaries), the gain was below `10%` (`7.10%` and `9.45%`), so boundary dilution alone does not explain missing `10%` (the `ALL` `10%` and `INT` `5%` bars were poorly matched before freezing). Note also that while `B_unordered` uses the same 24-point `(alpha_1, alpha_2)` grid as `M_bilat_lex`, pooling left and right counts changes effective single-neighbor counts and how the Naive Bayes product behaves, so estimator misfit differences may account for part of the observed `M_bilat_lex` vs `B_unordered` gap.
2. **Wen's Pre-Qin `H1` functional slots (`W_slot`) do NOT generalize across genres and lose to both unsupervised clustering and a 26-particle list (`H2: DEFEATED`, `H3: DEFEATED`).**
   - **Atlas contact disclosure (critical caveat):** `H1` and `H2` are held out from the *statistical reader*, NOT from the *authors of `wen/atlas`*. Across `wen/atlas/glyphs/*.json`, `203 / 724` H1-era senses (`165 / 497` primary H1 senses that directly supply `W_slot`, and `185 / 497` glyphs overall) cite held-out works (`HELD_OUT_NAMES`: 左传, 尚书, 国语, 周易, 系辞, 传习录, 王阳明, etc.). Because this contact likely favors `W_slot`, the `DEFEATED` verdict is safe, whereas `W_slot`'s favorable rank on `H2` (`2/1000`, Monte Carlo `p=0.0020`, `+4.72%` vs median deal; beating `P_func_A` by `+5.37%`) and `TUNE` (`3/1000`, `p=0.0030`, `+5.35%`) **cannot** be treated as blind or author-independent signal (no `A6`-style citation-exclusion ablation was pre-registered here).
   - On historical narrative prose (`H1` 尚書/國語/左傳), even with that authoring contact, `W_slot` was **indistinguishable from random deals** (rank **`416/1000`**, Monte Carlo `p=0.4160`, `+0.30%` vs median random deal) and **lost to the 2-class `{particle, content}` split `P_func_A`** (`0.17160` vs `0.16992`, `-0.99%`).
   - Across **both `H1` and `H2`** (`Slice INT`), `W_slot` lost decisively to **same-size unsupervised `L_12`** (`+4.66%` worse on `H1`, `+4.88%` worse on `H2`) AND to the **26-character classical particle baseline `P_func_all`** (`0.16491` on `H1`, `0.16997` on `H2`, `0.18333` on `H3` — beating `W_slot` on all three corpora).
   - Two distinct effects should not be conflated: (i) `wen/atlas` omits 7 high-frequency classical particles (`乎 也 其 哉 焉 矣 莫`), which helps explain why `W_slot` loses to full-vocabulary `P_func_all`, and (ii) **that missing-particle gap does NOT explain why `W_slot` loses to `P_func_A` (on `H1`), `L_12` (on `H1`, `H2`, `H3`), or `R_shuf` (rank `416/1000` on `H1`)**, because `W_slot`, `P_func_A`, `L_12`, and `R_shuf` all share the exact same `A_slot` vocabulary (`496` chars).
3. **`H4` is `DEFEATED` (`H4a: PASS` as an algebraic code check over 9 `ALL`-slice channels; `H4b: DEFEATED`).**
   - `H4a` verified exact `Fraction(0, 1)` conservation `loss == undecided + gap + misread` and `retellingAdds` across 9 channels on `Slice ALL` (`H1`, `H2`, `H3`). This is an **algebraic implementation sanity check**, not an empirical pass, and it deviated from `PROTOCOL.md`'s wording ("all evaluated channels") by auditing 9 channels on `ALL` only (see Section 5, Deviation D1).
   - On unseen interior bilateral frames (`INT_UNSEEN`, `H4b`), backing off lexical `(l, r)` to `W_slot` (`M_hybrid_slot`) **hurt** exact Brier loss on both `H1` (`0.14414` vs `0.14026`) and `H2` (`0.14370` vs `0.14091`). By contrast, backing off to learned `L_12` (`M_hybrid_L12`) marginally improved Brier loss on `H1` (`0.140251`) and `H2` (`0.140596`) while hurting `H3` (`0.150176` vs `0.146956`).

**Bottom line:** Every primary pre-registered hypothesis (`H1`, `H2`, `H3`, `H4`) was **`DEFEATED`**. Even after moving from flat modern single-character bags (`shared-roots-code-v1`) to Pre-Qin `H1` functional slots (`W_slot`) inside ordered bilateral frames (`Expression.alikeIffReplaceable`), `wen/atlas`'s character classes remain a **domain-specific formal notation** that loses to unsupervised `L_12` on the same vocabulary and to a 26-particle list on general Classical Chinese. For bilateral lexical order (`H1`), `5/6` sub-checks passed on both `H1` and `H2` (including `7.10%` / `9.45%` interior Brier reductions over `B_unordered` and `28.64%` / `36.95%` over `B0`), while the overall `H1` gate failed on the `ALL`-slice `10%` threshold against `B_unordered`.

---

## 2. Pre-Registered Gate Verdicts

| Gate | Verdict | `H1` (尚書/國語/左傳) | `H2` (周易/傳習錄) | Threshold |
|---|---|---|---|---|
| `H1` | **`DEFEATED`** | 5/6 pass (`ALL` vs `B_unordered`: `4.55%` < `10%`; `INT` vs `B_unordered`: `7.10%` ≥ `5%`) | 5/6 pass (`ALL` vs `B_unordered`: `6.82%` < `10%`; `INT` vs `B_unordered`: `9.45%` ≥ `5%`) | All 6 sub-checks on both `H1` & `H2` |
| `H2` | **`DEFEATED`** | rank `416/1000` (`p=0.416`), `+0.30%` vs `R_med` (**FAIL**) | rank `2/1000` (`p=0.002`, non-blind to atlas citations), `+4.72%` vs `R_med` | `W_slot < B0`, `p <= 0.005`, and `>= 2%` vs `R_med` on both `H1` & `H2` |
| `H3a` | **`DEFEATED`** | `W_slot` vs `P_func_A`: `-0.99%` (**FAIL**) | `W_slot` vs `P_func_A`: `+5.37%` (pass) | `>= 1%` over `P_func_A` on both `H1` & `H2` |
| `H3b` | **`DEFEATED`** | `W_slot / L_12 = 1.0466` (**FAIL**) | `W_slot / L_12 = 1.0488` (**FAIL**) | `<= 1.005` on both `H1` & `H2` |
| `H3` | **`DEFEATED`** | Both `H3a` & `H3b` failed | `H3a` pass, `H3b` failed | Both `H3a` and `H3b` |
| `H4a` | **`PASS`** *(code check; D1)* | Exact `0/1` residual across 9 `ALL` channels & 7 chains | Exact `0/1` residual across 9 `ALL` channels & 7 chains (`H3` too) | Exact `Fraction(0, 1)` |
| `H4b` | **`DEFEATED`** | `M_hybrid_slot 0.14414` > `M_bilat_lex 0.14026` (**FAIL**) | `M_hybrid_slot 0.14370` > `M_bilat_lex 0.14091` (**FAIL**) | `M_hybrid_slot < M_bilat_lex` on both |
| `H4` | **`DEFEATED`** | `H4a` pass (code check), `H4b` failed | `H4a` pass (code check), `H4b` failed | Both `H4a` and `H4b` |

*Pre-freeze forecast check:* We forecast `MIXED` (`H1 PASS`, `H2 PASS`, `H3` likely `DEFEATED`, `H4a PASS`, `H4b` uncertain). Both positive forecasts (`H1`, `H2`) were wrong: `H1` missed its `ALL`-slice `10%` bar against `B_unordered`, and `H2` collapsed on `H1` historical prose.

---

## 3. Main Out-of-Sample Scores (Exact `Fraction` Brier & Accuracy; Companion Bits)

Lower Brier and lower Bits are better; higher Accuracy is better. Exact rational numerators/denominators are stored in [RESULTS.json](RESULTS.json).

### Slice `ALL` (all unmasked occurrences of the 240 `TRAIN`-selected reversible pairs)

| Arm | `H1` Brier (`n=4,493`) | `H1` Acc | `H1` Bits | `H2` Brier (`n=7,970`) | `H2` Acc | `H2` Bits | `H3` Brier (`n=18,067`) | `H3` Acc |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0` (flat bag prior) | `0.184491` | `74.43%` | `0.7936` | `0.196375` | `69.05%` | `0.8298` | `0.148188` | `79.34%` |
| `B_left` (`l` only) | `0.147931` | `78.72%` | `0.6464` | `0.150736` | `76.81%` | `0.6597` | `0.117388` | `84.98%` |
| `B_right` (`r` only) | `0.151340` | `79.28%` | `0.6622` | `0.152718` | `76.60%` | `0.6664` | `0.118394` | `84.59%` |
| `B_unordered` (`{l, r}` bag) | `0.128785` | `82.08%` | `0.5714` | `0.130458` | `80.33%` | `0.5744` | `0.102273` | `86.78%` |
| **`M_bilat_lex` (`(l, r)`)** | **`0.122919`** | **`82.93%`** | **`0.5480`** | **`0.121561`** | **`81.69%`** | **`0.5416`** | **`0.096985`** | **`87.76%`** |
| `W_slot` (12 H1 slots) | `0.150820` | `76.19%` | `0.6540` | `0.151346` | `77.28%` | `0.6649` | `0.123216` | `83.01%` |
| `W_fam` (7 families) | `0.159474` | `75.96%` | `0.6946` | `0.162850` | `75.62%` | `0.7118` | `0.134064` | `81.66%` |
| `P_func_A` (2-way on `A_slot`) | `0.156202` | `75.87%` | `0.6803` | `0.159405` | `75.93%` | `0.6936` | `0.130623` | `82.09%` |
| `P_func_all` (26 particles) | `0.149952` | `77.85%` | `0.6567` | `0.149548` | `76.94%` | `0.6544` | `0.121644` | `82.93%` |
| `L_12` (12 learned on `A_slot`) | `0.149109` | `77.14%` | `0.6520` | `0.147308` | `78.02%` | `0.6474` | `0.124140` | `82.98%` |
| `L_7` (7 learned on `A_slot`) | `0.155159` | `75.76%` | `0.6742` | `0.149929` | `77.40%` | `0.6584` | `0.127330` | `82.45%` |

### Slice `INT` (interior contexts ONLY: zero `^`/`$` clause boundaries; primary gate for `H2` & `H3`)

| Arm | `H1` Brier (`n=2,429`) | `H1` Acc | `H1` Bits | `H2` Brier (`n=5,051`) | `H2` Acc | `H2` Bits | `H3` Brier (`n=8,169`) | `H3` Acc |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0` | `0.185061` | `72.75%` | `0.7912` | `0.201477` | `67.39%` | `0.8466` | `0.210569` | `70.20%` |
| `B_left` | `0.150652` | `78.43%` | `0.6604` | `0.149743` | `76.50%` | `0.6532` | `0.157585` | `79.81%` |
| `B_right` | `0.158196` | `76.82%` | `0.6833` | `0.162896` | `74.72%` | `0.7067` | `0.177123` | `76.85%` |
| `B_unordered` | `0.142155` | `79.83%` | `0.6262` | `0.140301` | `78.88%` | `0.6138` | `0.150456` | `80.66%` |
| **`M_bilat_lex`** | **`0.132064`** | **`81.31%`** | **`0.5874`** | **`0.127037`** | **`80.99%`** | **`0.5640`** | **`0.139770`** | **`82.65%`** |
| `W_slot` | `0.171596` | `73.69%` | `0.7463` | `0.171930` | `74.16%` | `0.7577` | `0.192370` | `73.12%` |
| `W_fam` | `0.173468` | `74.10%` | `0.7533` | `0.182400` | `72.28%` | `0.7867` | `0.204108` | `71.00%` |
| `P_func_A` | `0.169921` | `74.85%` | `0.7408` | `0.181694` | `72.18%` | `0.7788` | `0.200335` | `72.41%` |
| `P_func_all` | `0.164910` | `76.20%` | `0.7232` | `0.169970` | `73.85%` | `0.7349` | `0.183328` | `72.79%` |
| `L_12` | `0.163951` | `75.26%` | `0.7176` | `0.163932` | `75.53%` | `0.7151` | `0.190435` | `73.75%` |
| `L_7` | `0.175150` | `73.28%` | `0.7584` | `0.168737` | `74.40%` | `0.7315` | `0.195738` | `72.75%` |

### Monte Carlo Permutation Test of `W_slot` vs 999 Frequency-Stratified Random Deals (`Slice INT`)

*(Monte Carlo permutation `p = (1 + deals_le_w_slot) / 1000` from 999 deterministic `R_shuf` deals; individual deal scores were not persisted in `RESULTS.json`, only summary rank/min/median/max.)*

| Split | `W_slot` Brier | Median Deal `R_med` | Best Deal `R_min` | Rank (`/1000`) | Monte Carlo `p` | Saving vs `R_med` |
|---|---:|---:|---:|---:|---:|---:|
| `TUNE` (`n=1,623`) | `0.145944` | `0.154194` | `0.142441` | `3` | `0.0030` | `+5.35%` |
| `H1` (`n=2,429`) | `0.171596` | `0.172109` | `0.164174` | `416` | `0.4160` | `+0.30%` |
| `H2` (`n=5,051`, non-blind to atlas citations) | `0.171930` | `0.180456` | `0.170565` | `2` | `0.0020` | `+4.72%` |
| `H3` (`n=8,169`) | `0.192370` | `0.195947` | `0.182439` | `209` | `0.2090` | `+1.83%` |

### Unseen Interior Frames (`INT_UNSEEN`, `H4b`) & Untested Diagnostic Slices

- **`INT_UNSEEN` (`H1`: `n=2,283`; `H2`: `n=4,512`; `H3`: `n=7,735`):**
  - `M_bilat_lex` (identical whether tuned on `INT` or `INT_UNSEEN`): `0.140257` (`H1`, Acc `80.11%`) / `0.140907` (`H2`, Acc `78.81%`) / `0.146956` (`H3`, Acc `81.76%`).
  - `M_hybrid_slot`: `0.144137` (`H1`, Acc `79.02%`) / `0.143697` (`H2`, Acc `79.85%`) / `0.153147` (`H3`, Acc `80.30%`) — **worse Brier loss than pure lexical `M_bilat_lex` on all three corpora (`H4b DEFEATED`)**.
  - `M_hybrid_L12`: `0.140251` (`H1`, Acc `79.24%`) / `0.140596` (`H2`, Acc `79.94%`) / `0.150176` (`H3`, Acc `80.81%`) — marginally better Brier than `M_bilat_lex` on `H1` and `H2`, worse on `H3`.
- **`INT_BOTH_ATLAS_NONPART` (pre-registered diagnostic slice; post-hoc interpretation with no significance test or gate):**
  - `H1` (`n=200`): `W_slot` Brier `0.124985` (Acc `81.00%`) vs `P_func_A` Brier `0.139030` (Acc **`85.00%`**, higher accuracy than `W_slot`), `L_12` Brier `0.141721` (Acc `79.50%`), `M_bilat_lex` Brier `0.131387` (Acc `82.00%`).
  - `H2` (`n=882`): `W_slot` Brier `0.152499` (Acc `77.21%`) vs `P_func_A` `0.180083` (`71.43%`), `L_12` `0.157211` (`77.10%`), `M_bilat_lex` `0.141180` (`78.23%`).
  - `H3` (`n=1,543`, Buddhist Chinese): `W_slot` Brier `0.159296` (`75.11%`) is **worse than `B0 = 0.140815` (`79.84%`)**, whereas `L_12 = 0.130260` (`82.83%`).
  - *Status:* No significance test or random-deal check was run on this slice, and `H1` (`n=200`) splits Brier vs accuracy (`P_func_A` wins accuracy by 4 points), while `H3` fails outright. Treat strictly as an untested post-hoc lead, not a finding.

---

## 4. Exact `ListenerLoss` Brier 3-Part Decomposition (`Slice ALL`, `H4a` Code Check)

Every audited row below satisfies `loss == undecided + gap + misread` and `retellingAdds` (`gap(X -> B0) == gap(X -> K) + gap(K -> B0)`) to exact `Fraction(0, 1)`. All quantities (`loss`, `undecided`, `gap`, `misread`) are computed on the **held-out** empirical joint distributions (`H1`, `H2`, `H3`). *(Epistemic note: empirical `undecided(X)` on finite held-out text is small because most exact lexical frames `(pk, l, r)` occur once; this table is an algebraic audit of held-out empirical fiber variance vs estimator misread.)*

| Channel `K` | `H1` Loss | `H1` Undec. | `H1` Gap | `H1` Misread | `H1` `\|Y\|` | `H2` Loss | `H2` Undec. | `H2` Gap | `H2` Misread | `H2` `\|Y\|` | Residual |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `M_bilat_lex` (`X`) | `0.12292` | `0.00378` | `0.00000` | `0.11914` | `3,579` | `0.12156` | `0.00267` | `0.00000` | `0.11889` | `6,237` | `0/1` |
| `B_unordered` (`{l,r}`) | `0.12879` | `0.00378` | `0.00000` | `0.12500` | `3,579` | `0.13046` | `0.00267` | `0.00008` | `0.12771` | `6,233` | `0/1` |
| `B_left` (`l`) | `0.14793` | `0.00378` | `0.02444` | `0.11971` | `2,300` | `0.15074` | `0.00267` | `0.02370` | `0.12437` | `3,787` | `0/1` |
| `B_right` (`r`) | `0.15134` | `0.00378` | `0.01518` | `0.13238` | `2,529` | `0.15272` | `0.00267` | `0.02120` | `0.12885` | `4,091` | `0/1` |
| `W_slot` | `0.15082` | `0.00378` | `0.04447` | `0.10256` | `1,820` | `0.15135` | `0.00267` | `0.04072` | `0.10796` | `3,593` | `0/1` |
| `W_fam` | `0.15947` | `0.00378` | `0.05438` | `0.10131` | `1,566` | `0.16285` | `0.00267` | `0.06080` | `0.09938` | `2,826` | `0/1` |
| `P_func_A` | `0.15620` | `0.00378` | `0.06397` | `0.08845` | `1,183` | `0.15940` | `0.00267` | `0.07775` | `0.07899` | `1,850` | `0/1` |
| `L_12` | `0.14911` | `0.00378` | `0.04707` | `0.09826` | `1,735` | `0.14731` | `0.00267` | `0.04202` | `0.10262` | `3,488` | `0/1` |
| `B0` (`pk`) | `0.18449` | `0.00378` | `0.13388` | `0.04683` | `209` | `0.19637` | `0.00267` | `0.15717` | `0.03654` | `227` | `0/1` |

Notes on the held-out decomposition:
- `W_slot` has slightly lower held-out empirical `gap` than `L_12` (`0.04447` vs `0.04707` on `H1`; `0.04072` vs `0.04202` on `H2`), which partly reflects having more occupied `(pk, gl, gr)` cells on the held-out sets (`1,820` vs `1,735` on `H1`; `3,593` vs `3,488` on `H2`), while paying higher held-out `misread` (`0.10256` vs `0.09826` on `H1`; `0.10796` vs `0.10262` on `H2`).
- `B_unordered` has near-zero held-out empirical `gap` (`0.00000` on `H1`, `0.00008` on `H2`) because almost no exact `{l, r}` pair occurs in both orders `(l, r)` and `(r, l)` around the same `pk` inside `H1` or `H2` alone; almost all of its higher loss (`+0.00587` on `H1`, `+0.00890` on `H2`) appears in held-out `misread` (`+0.00586` on `H1`: `0.12500` vs `0.11914`; `+0.00882` on `H2`: `0.12771` vs `0.11889`, plus `+0.00008` `gap`).

---

## 5. Errata, Deviations & Limitations (Frozen Files Left Untouched)

1. **Erratum E1 (`PROTOCOL.md:32` block count typo):** Frozen `PROTOCOL.md` wrote "50 blocks are `TRAIN` / 5 blocks are `TUNE`" (mistaking the 55 `READ` files for 55 blocks). In reality, `build_inputs.blocks_of(READ)` cuts the 55 `READ` files into **`231`** 2,000-Han-character blocks, split **`208` `TRAIN` / `23` `TUNE`** (~46,000 Han characters in `TUNE`, matching `shared-roots-code-v1`). The frozen code ran on the true `208/23` split.
2. **Deviation D1 (`H4a` channel scope):** Frozen `PROTOCOL.md` described `H4a` across "all evaluated channels", whereas `run.py:325-360` audited 9 channels (`M_bilat_lex`, `B_unordered`, `B_left`, `B_right`, `W_slot`, `W_fam`, `P_func_A`, `L_12`, `B0`) on `Slice ALL` only, omitting `P_func_all`, `L_7`, `M_hybrid_slot`, `M_hybrid_L12`, and non-`ALL` slices. `H4a` is therefore reported as an algebraic implementation sanity check over those 9 `ALL` channels, not an empirical pass across every channel and slice.
3. **Overlap-filter scope:** The overlap filter matches **12-character** `READ` windows (`read_windows(READ)`) and drops any `(l, A, B, r)` span whose 4-character footprint intersects a masked 12-character window. Shorter 4-character frames `(pk, l, r)` not inside a 12-character `READ` match can still recur between `TRAIN` and `H1`/`H2` (`146` interior frames in `H1` and `539` in `H2`, hence `INT` vs `INT_UNSEEN` counts `2,429 -> 2,283` and `5,051 -> 4,512`).
4. **Protocol threshold & rule notes:** (a) The `H1` `ALL` `10%` vs `INT` `5%` thresholds were misaligned before freezing; (b) in `PROTOCOL.md`'s overall verdict rule, the `MIXED` and `DEFEATED` clauses would overlap if `H4` alone passed while `H1..H3` all failed (not triggered here since `H4` also failed); (c) `run.py` has no overwrite lock against accidental re-execution, and `test_compositional_disambiguation.py` is outside `FREEZE-SPEC.json`.

---

## 6. Verification & Reproducibility

- `python3 -B -O empirical/linguistic/compositional-disambiguation-v1/freeze.py verify` — verifies all 16 SHA-256 locks in [FREEZE-SPEC.json](FREEZE-SPEC.json).
- `python3 -B -O -m unittest discover -s empirical/linguistic/compositional-disambiguation-v1 -p "test_*.py" -v` (`9/9 OK`):
  - Exact integer quantization vs `fractions.Fraction`, `ListenerLoss` conservation (`cannotTellApart` twin worlds, `retellingAdds`), `B_unordered` order invariance, and `fast_score_grouped_bilateral` identity.
  - Synthetic controls: positive `W_slot` world (`deals_count=39`, checking `H1 PASS`, `H4a PASS`, `W_slot` rank `1/40`, `H3a`, and `H4b` — note `39` deals has minimum Monte Carlo `p = 1/40 = 0.025 > 0.005`, so full `H2 PASS` is not exercised in the fast 39-deal unit test), null world (`H1` and `H2` `DEFEATED`), and particle-only confound world (`H3a` `DEFEATED`).
  - `FREEZE-SPEC.json` hash integrity, `RESULTS.json` `freeze_spec_sha256` match, and non-short-circuiting checks of every `H1`–`H3` and `H4b` gate inequality and the `overall` verdict directly from the serialized exact numerators/denominators in [RESULTS.json](RESULTS.json) (relying on the serialized 999-deal permutation summary counts and serialized `H4a` residuals/flags since individual deal scores and per-token predictions are not persisted).
