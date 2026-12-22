# compositional-disambiguation-v1: results

**Outcome: `DEFEATED` (`H1: DEFEATED`, `H2: DEFEATED`, `H3: DEFEATED`, `H4: DEFEATED` [`H4a: PASS`, `H4b: DEFEATED`]).**

The pre-registered plan is [PROTOCOL.md](PROTOCOL.md), frozen in [FREEZE-SPEC.json](FREEZE-SPEC.json) (commit `eab6a89b48`, sha256 `6f28292f56dafa3af2c709787ed797cb00f857484cf6dc936f2e0f5f55e1528b` — verify via `freeze.py verify`) **before any arm was scored on any real text**. It is not a blind test: the texts (`archive/v1-final`) are public and the project had read them before. It was scored **once**, on 22 December 2026, with zero deviations and zero post-hoc tuning. All exact `int`/`Fraction` numbers are in [RESULTS.json](RESULTS.json).

> **Epistemic Boundaries:**
> - `overall_certification`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
> - `normative_boundary`: `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`)
> - Pure Python 3 standard library (`fractions.Fraction`, `int`), `$0.00 USD` offline CPU run, zero Alignment prestige borrowed.

---

## 1. Plain-English Answer

After `shared-roots-code-v1` defeated flat single-character bags of `文` (`W_dyn`, `W_fam`) on left-only unseen bigram compression, we tested a genuinely different hypothesis on the same pinned Classical Chinese corpora: disambiguating **240 naturally reversible 2-character pairs** (`AB` vs `BA`, e.g. `之谓/谓之`, `者也/也者`, `之道/道之`, `不以/以不`) out-of-sample on `H1` (尚書/國語/左傳, `n=4,493`), `H2` (周易·易傳/王陽明 傳習錄, `n=7,970`), and `H3` (雜阿含經, `n=18,067`, reported only).

1. **Ordered bilateral context strongly beats flat bags and one-sided context, AND beats capacity-matched unordered neighbor bags on interior clauses — yet `H1` narrowly missed one pre-registered `ALL`-slice threshold (`DEFEATED`, 5/6 sub-checks passed on both `H1` and `H2`).**
   - `M_bilat_lex` reduced exact Brier loss over flat character-bag prior `B0` by **33.37% (`H1`) / 38.10% (`H2`)** (`ALL`) and **28.64% / 36.95%** (`INT`), and beat BOTH one-sided channels `B_left` and `B_right` by `0.025–0.031` Brier points.
   - On pure **interior contexts** (`INT`, zero clause boundaries `^`/`$`), ordered `M_bilat_lex` beat the capacity-matched unordered neighbor bag `B_unordered` by **7.10% (`H1`)**, **9.45% (`H2`)**, and **7.10% (`H3`)** — clearing the pre-registered `>= 5%` interior order bar on all three corpora.
   - `H1` failed ONLY `all_vs_Bunordered_ge_10pct` (**4.55% on `H1`**, **6.82% on `H2`** vs the `10%` bar) because clause-start `^` and clause-end `$` are already distinct tokens, so even an unordered multiset `{^, r}` or `{l, $}` retains side information at boundaries. We keep `H1` strictly `DEFEATED` without moving the pre-registered bar.
2. **Wen's Pre-Qin `H1` functional slots (`W_slot`) do NOT generalize cleanly across genres and lose to both unsupervised clustering and a 26-particle list (`H2: DEFEATED`, `H3: DEFEATED`).**
   - On philosophical texts close to `wen/atlas` (`TUNE`: rank `3/1000`, `p=0.003`, `+5.35%`; `H2` 周易/傳習錄: rank `2/1000`, `p=0.002`, `+4.72%`, beating `P_func_A` by `+5.37%`), `W_slot` shows real interior signal.
   - On historical narrative prose (`H1` 尚書/國語/左傳), `W_slot` **collapsed to noise** (rank **`416/1000`**, `p=0.416`, `+0.30%` vs median random deal) and **lost to the 2-class `{particle, content}` split `P_func_A`** (`0.17160` vs `0.16992`, `-0.99%`).
   - Across **both `H1` and `H2`**, `W_slot` lost decisively to **same-size unsupervised `L_12`** (`+4.66%` worse on `H1`, `+4.88%` worse on `H2`) AND to the **26-character classical particle baseline `P_func_all`** (`0.16491` on `H1`, `0.16997` on `H2`, `0.18333` on `H3` — beating `W_slot` on all three corpora!).
   - A key structural reason is visible in the vocabulary coverage: `wen/atlas` omits 7 high-frequency classical particles (`乎 也 其 哉 焉 矣 莫`), and while `36.2%` (`1,829/5,051`) of `H2` interior frames have both neighbors inside `A_slot`, only `16.2%` (`393/2,429`) of `H1` interior frames do.
3. **Exact `ListenerLoss` conservation verified with `0/1` residual (`H4a: PASS`), while lexical-to-`W_slot` hybrid backoff failed (`H4b: DEFEATED`).**
   - Every evaluated channel across `H1`, `H2`, and `H3` satisfied `loss == undecided + gap + misread` and `retellingAdds` (`gap(X -> B0) == gap(X -> K) + gap(K -> B0)`) to **exact `Fraction(0, 1)`**.
   - On unseen interior bilateral frames (`INT_UNSEEN`), backing off lexical `(l, r)` to `W_slot` (`M_hybrid_slot`) **hurt** exact Brier loss on both `H1` (`0.14414` vs `0.14026`) and `H2` (`0.14370` vs `0.14091`). By contrast, backing off to learned `L_12` (`M_hybrid_L12`) marginally improved Brier loss on both `H1` (`0.140251`) and `H2` (`0.140596`) and raised accuracy on `H2` (`78.81% -> 79.94%`).

**Bottom line:** Even after upgrading from flat modern single-character bags (`shared-roots-code-v1`) to Pre-Qin `H1` functional slots (`W_slot`) inside ordered bilateral frames (`Expression.alikeIffReplaceable`), `wen/atlas`'s character classes remain a **domain-specific formal notation** rather than a superior general representation of Classical Chinese syntax. Meanwhile, **positional bilateral order itself** carries strong, genre-robust out-of-sample disambiguation power (`+7.1%–9.5%` interior Brier reduction over capacity-matched unordered neighbor bags, and `+28.6%–37.0%` over flat character bags).

---

## 2. Pre-Registered Gate Verdicts

| Gate | Verdict | `H1` (尚書/國語/左傳) | `H2` (周易/傳習錄) | Threshold |
|---|---|---|---|---|
| `H1` | **`DEFEATED`** | 5/6 pass (`ALL` vs `B_unordered`: `4.55%` < `10%`; `INT` vs `B_unordered`: `7.10%` ≥ `5%`) | 5/6 pass (`ALL` vs `B_unordered`: `6.82%` < `10%`; `INT` vs `B_unordered`: `9.45%` ≥ `5%`) | All 6 sub-checks on both `H1` & `H2` |
| `H2` | **`DEFEATED`** | rank `416/1000` (`p=0.416`), `+0.30%` vs `R_med` (**FAIL**) | rank `2/1000` (`p=0.002`), `+4.72%` vs `R_med` (pass) | `p <= 0.005` and `>= 2%` on both `H1` & `H2` |
| `H3a` | **`DEFEATED`** | `W_slot` vs `P_func_A`: `-0.99%` (**FAIL**) | `W_slot` vs `P_func_A`: `+5.37%` (pass) | `>= 1%` over `P_func_A` on both `H1` & `H2` |
| `H3b` | **`DEFEATED`** | `W_slot / L_12 = 1.0466` (**FAIL**) | `W_slot / L_12 = 1.0488` (**FAIL**) | `<= 1.005` on both `H1` & `H2` |
| `H3` | **`DEFEATED`** | Both `H3a` & `H3b` failed | `H3a` pass, `H3b` failed | Both `H3a` and `H3b` |
| `H4a` | **`PASS`** | Exact `0/1` residual across 9 channels & 7 chains | Exact `0/1` residual across 9 channels & 7 chains (`H3` too) | Exact `Fraction(0, 1)` |
| `H4b` | **`DEFEATED`** | `M_hybrid_slot 0.14414` > `M_bilat_lex 0.14026` (**FAIL**) | `M_hybrid_slot 0.14370` > `M_bilat_lex 0.14091` (**FAIL**) | `M_hybrid_slot < M_bilat_lex` on both |
| `H4` | **`DEFEATED`** | `H4a` pass, `H4b` failed | `H4a` pass, `H4b` failed | Both `H4a` and `H4b` |

*Pre-freeze forecast check:* We forecast `MIXED` (`H1 PASS`, `H2 PASS`, `H3` likely `DEFEATED`, `H4a PASS`, `H4b` uncertain). Reality was stricter than our forecast: `H1` missed its `ALL`-slice `10%` bar against `B_unordered` due to distinct `^`/`$` boundary tokens, and `H2` collapsed completely on `H1` historical prose despite strong `H2` philosophical-text signal.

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

### Permutation Test of `W_slot` vs 999 Frequency-Stratified Random Deals (`Slice INT`)

| Split | `W_slot` Brier | Median Deal `R_med` | Best Deal `R_min` | Rank (`/1000`) | Exact `p` | Saving vs `R_med` |
|---|---:|---:|---:|---:|---:|---:|
| `TUNE` (`n=1,623`) | `0.145944` | `0.154194` | `0.142441` | `3` | `0.0030` | `+5.35%` |
| `H1` (`n=2,429`) | `0.171596` | `0.172109` | `0.164174` | `416` | `0.4160` | `+0.30%` |
| `H2` (`n=5,051`) | `0.171930` | `0.180456` | `0.170565` | `2` | `0.0020` | `+4.72%` |
| `H3` (`n=8,169`) | `0.192370` | `0.195947` | `0.182439` | `209` | `0.2090` | `+1.83%` |

### Unseen Interior Frames (`INT_UNSEEN`, `H4b`) & Non-Particle Atlas Diagnostics

- **`INT_UNSEEN` (`H1`: `n=2,283`; `H2`: `n=4,512`; `H3`: `n=7,735`):**
  - `M_bilat_lex` (identical whether tuned on `INT` or `INT_UNSEEN`): `0.140257` (`H1`, Acc `80.11%`) / `0.140907` (`H2`, Acc `78.81%`) / `0.146956` (`H3`, Acc `81.76%`).
  - `M_hybrid_slot`: `0.144137` (`H1`, Acc `79.02%`) / `0.143697` (`H2`, Acc `79.85%`) / `0.153147` (`H3`, Acc `80.30%`) — **worse Brier loss than pure lexical `M_bilat_lex` on all three corpora (`H4b DEFEATED`)**.
  - `M_hybrid_L12`: `0.140251` (`H1`, Acc `79.24%`) / `0.140596` (`H2`, Acc `79.94%`) / `0.150176` (`H3`, Acc `80.81%`) — marginally better Brier than `M_bilat_lex` on `H1` and `H2`, worse on `H3`.
- **`INT_BOTH_ATLAS_NONPART` (both interior neighbors are non-particle `A_slot` characters — diagnostic only, NOT a gate):**
  - `H1` (`n=200`): `W_slot = 0.124985` beats `P_func_A = 0.139030`, `L_12 = 0.141721`, and even `M_bilat_lex = 0.131387`.
  - `H2` (`n=882`): `W_slot = 0.152499` beats `P_func_A = 0.180083` and `L_12 = 0.157211` (behind `M_bilat_lex = 0.141180`).
  - `H3` (`n=1,543`, Buddhist Chinese): `W_slot = 0.159296` is **worse than `B0 = 0.140815`** while `L_12 = 0.130260` generalizes cleanly.
  - *Interpretation:* Within Pre-Qin/Song-Ming content-only atlas pairs, `W_slot` does capture a real non-particle distinction — it is **not** purely a particle artifact. Yet it fails cross-genre transfer to Buddhist Chinese (`H3`) and covers too little of historical prose (`H1`) to help on general classical text.

---

## 4. Exact `ListenerLoss` Brier 3-Part Decomposition (`Slice ALL`, `H4a: PASS`)

Every row satisfies `loss == undecided + gap + misread` and `retellingAdds` (`gap(X -> B0) == gap(X -> K) + gap(K -> B0)`) to exact `Fraction(0, 1)`. *(Epistemic note: empirical `undecided(X)` on finite held-out text is small because most exact lexical frames `(pk, l, r)` appear once; the diagnostic value lies in the exact `gap` vs `misread` split across the channel coarsening lattice.)*

| Channel `K` | `H1` Loss | `H1` Undec. | `H1` Gap | `H1` Misread | `H2` Loss | `H2` Undec. | `H2` Gap | `H2` Misread | Residual |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `M_bilat_lex` (`X`) | `0.12292` | `0.00378` | `0.00000` | `0.11914` | `0.12156` | `0.00267` | `0.00000` | `0.11889` | `0/1` |
| `B_unordered` (`{l,r}`) | `0.12879` | `0.00378` | `0.00000` | `0.12500` | `0.13046` | `0.00267` | `0.00008` | `0.12771` | `0/1` |
| `B_left` (`l`) | `0.14793` | `0.00378` | `0.02444` | `0.11971` | `0.15074` | `0.00267` | `0.02370` | `0.12437` | `0/1` |
| `B_right` (`r`) | `0.15134` | `0.00378` | `0.01518` | `0.13238` | `0.15272` | `0.00267` | `0.02120` | `0.12885` | `0/1` |
| `W_slot` | `0.15082` | `0.00378` | `0.04447` | `0.10256` | `0.15135` | `0.00267` | `0.04072` | `0.10796` | `0/1` |
| `W_fam` | `0.15947` | `0.00378` | `0.05438` | `0.10131` | `0.16285` | `0.00267` | `0.06080` | `0.09938` | `0/1` |
| `P_func_A` | `0.15620` | `0.00378` | `0.06397` | `0.08845` | `0.15940` | `0.00267` | `0.07775` | `0.07899` | `0/1` |
| `L_12` | `0.14911` | `0.00378` | `0.04707` | `0.09826` | `0.14731` | `0.00267` | `0.04202` | `0.10262` | `0/1` |
| `B0` (`pk`) | `0.18449` | `0.00378` | `0.13388` | `0.04683` | `0.19637` | `0.00267` | `0.15717` | `0.03654` | `0/1` |

Notice the crisp diagnostic revealed by `ListenerLoss`:
- `W_slot` actually has slightly **lower empirical `gap`** than `L_12` (`0.04447` vs `0.04707` on `H1`; `0.04072` vs `0.04202` on `H2`), meaning `W_slot`'s 12 partitions are just as expressive in-sample — **but `W_slot` suffers higher out-of-sample `misread`** (`0.10256` vs `0.09826` on `H1`; `0.10796` vs `0.10262` on `H2`) because `TRAIN`-to-held-out slot transitions drift more across genres than distributional clusters `L_12`!
- Comparing `B_unordered` vs `M_bilat_lex`: `B_unordered`'s empirical `gap` on held-out text is near zero (`0.00000` on `H1`, `0.00008` on `H2`) because almost no exact unordered pair `{l, r}` appears in *both* orders `(l, r)` and `(r, l)` around the same `pk` inside `H1` alone — yet `B_unordered` pays `+0.00586` (`H1`) and `+0.00882` (`H2`) extra **`misread`** because pooling left and right `TRAIN` counts corrupts its side-specific estimates!

---

## 5. Verification & Reproducibility

- `python3 -B -O empirical/linguistic/compositional-disambiguation-v1/freeze.py verify` — verifies all 16 SHA-256 locks in [FREEZE-SPEC.json](FREEZE-SPEC.json).
- `python3 -B -O -m unittest discover -s empirical/linguistic/compositional-disambiguation-v1 -p "test_*.py" -v` — verifies exact `Fraction` quantization, `ListenerLoss` conservation (`cannotTellApart` twin worlds, `retellingAdds`), 3 synthetic controls (positive `W_slot`, null, particle-confound), `FREEZE-SPEC.json` hash integrity, and full independent recomputation of every `H1..H4` verdict directly from [RESULTS.json](RESULTS.json).
