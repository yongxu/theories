# Multi-Generation Corpus ↔ Model Co-Evolution: Thresholds, Provenance-Grounded Renewal & `PRC11` Bridge (`Pillar II` · `Row WM4`)

[Home](../../../README.md) · [中文](CORPUS-COEVOLUTION-AND-RENEWAL.zh.md) · [Endogenous Modeling `WM1`](ENDOGENOUS-MODELING-AND-LANGUAGE.md) · [Language Emergence & Renewal `WM3`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.md) · [Canonical Map](CANONICAL-MAP.md) · [Formal Kernel](../KERNEL.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [Terminology](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md)

*7 December 2026 (Row `WM4`, anchored to [Ren's 7 December directive](../../../sources/15-codex-theory-conversations/2026-12-07-wm4-corpus-coevolution-and-open-renewal.md)). Continues Door 1 opened by [`WM1`](ENDOGENOUS-MODELING-AND-LANGUAGE.md) (`WorldModelLanguage.LanguageToLearning.corpus_only_blind_orbit`) into iterated multi-generation dynamics, orthogonal to sibling [`WM3`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.md) (`LanguageEmergenceGrounding`).*

---

## 1. The Multi-Generation Question (`C_{n+1} = ρ · P_W(n) + (1 - ρ) · Φ_n(C_n)`)

When AI-generated corpora (`X → X元`) feed back as training sediment (`元X → 落 × 贯`) for generation $n+1$ in a non-stationary world ($v_W > 0$), single-generation blindness inheritance turns into an iterated fixed-point question: **what real-world residual bandwidth $\rho = R/D$ keeps multi-generation error inside a viability radius $\Delta$, and what turns collapse into open concept renewal without noise amplification or Babel vocabulary bloat?**

**Orthogonal division with [`WM3`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.md):** `WM3`'s [`MultiGenCorpusRenewal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean) proved discrete support extinction vs. preservation ($\delta \le \gamma$) and overlapping-generations (OLG) archive inertia. `WM4` (`CorpusCoevolution`) isolates four complementary mechanisms: (a) the exact cleared-denominator rational drift-tracking critical threshold $R(\Delta + \varepsilon) \ge D(\varepsilon + v_W)$ (where static `t = 0` archives stagnate under $v_W \ge 1$ and $v_W > \Delta$ defeats even $R = D$ passive mixing), (b) provenance-tagged vs. untagged `FiberSplit` aliasing, unverified-surprise noise amplification, and Babel coinage ceiling walls, (c) a live read-only `PRC11` `OPEN_LOCUS` `OverlayEntry` wire-contract bridge (`daoli.semantic_compiler.interactive`), and (d) honest `H2`/`H4` empirical boundary defeats exposing realized sharpening+truncation drift and the insufficiency of tail-only `rho = 0.05` anomaly routing against `95%` core sharpening.

---

## 2. Formal Core (`CorpusCoevolution`, `import Init`, `[]` Zero Axioms, `68` Theorems)

All declarations live in [`CorpusCoevolution`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution.lean) with `0` custom axioms (`[]`), `0` `sorry`, and `8/8` tamper controls passed:

| Module | Proved Laws (`理 ⊢`, with exact integer premises) | Key Theorems |
|---|---|---|
| [`Threshold.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution/Threshold.lean) | **Non-stationary critical bandwidth:** clearing denominator $D$ gives $D \cdot e_{n+1} \le (D - R)e_n + (D - R)\varepsilon + D v_W$. Tracking stays within $\Delta$ forever when $R(\Delta + \varepsilon) \ge D(\varepsilon + v_W)$; below it, worst-case drift breaches $\Delta$ within $\Delta + 1$ generations. Static `t = 0` archives stagnate under $v_W \ge 1$, and $v_W > \Delta$ defeats even $R = D$ passive mixing. | `tracking_cone_preserved`, `subcritical_drift_breaches_cone`, `static_archive_stagnates_under_drift`, `passive_mixing_unsolvable_wall`, `exactCrit25_stays_viable`, `subcrit20_breaches_within_bound` |
| [`RenewalAndCollapse.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution/RenewalAndCollapse.lean) | **Collapse vs. grounded birth:** `R = 0` synthetic closure shrinks support monotonically and propagates `FiberSplit` irreversibly up generations. Merging real counterexamples and hallucinations in an untagged pool forces provenance `FiberSplit`. World-tagged counterexamples birth concepts inside `reserve`, whereas unverified surprise routing amplifies injected noise and unbounded unverified coinage breaches every finite reserve ceiling. | `pure_synthetic_support_monotone`, `multi_gen_fiber_split_persists`, `untagged_pool_provenance_split`, `grounded_residual_births_concept`, `unverified_surprise_amplifies_noise_wall`, `babel_overcoinage_breaches_reserve` |
| [`Boundaries.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/corpus-coevolution/CorpusCoevolution/Boundaries.lean) | **`OPEN_LOCUS` & `⊭` boundaries:** Unverified candidate words remain in `pendingS2` (`anchoredS1` requires `worldReceipt = true`; `normOfferS3` keeps empty `anchorIds`), finite generation prefixes cannot certify eternal survival (`验 ⊭`), and viable co-evolution dynamics remain `ParamIndep` of external normative commitments (`独 ⊭`). | `unverified_candidate_stays_isolated`, `norm_offer_never_gains_anchor`, `receipt_verified_promotion_preserves_consistency`, `finite_gen_prefix_undecided`, `coevolution_dynamics_eval_indep` |

---

## 3. Pre-Registered 50-Generation Boundary Lab (`用 ▷`) & Read-Only `PRC11` Bridge (`公 ⇄`)

In [`experiments/corpus-coevolution-lab/`](../../../experiments/corpus-coevolution-lab/RESULTS.md) (`40` held-out seeds `70001..70040`, `50` generations, pre-registered SHA-256 freeze in [`FREEZE-SPEC.json`](../../../experiments/corpus-coevolution-lab/FREEZE-SPEC.json), `NEVER_CERTIFIED_BY_FINITE_LOGS`), **`3` hypotheses were `SUPPORTED` and `2` were honestly `DEFEATED`** (kept unmodified):

1. **`H1` `SUPPORTED`:** Pure synthetic (`ArmA`, `40/40` collapse, mean gen `14.45`, `TV = 0.9519`, tail support `0.15/8`) and static `t = 0` archiving under drift (`ArmB`, `40/40` collapse, mean gen `27.475`, `TV = 0.3042`) both collapse.
2. **`H2` `DEFEATED` (Nominal vs. Realized Drift Discovery):** Subcritical uniform arms `0.01 / 0.05 / 0.10` collapsed `40/40`, and `ArmC_uniform_050` survived `40/40` (`TV = 0.2126`, tail `8.0/8`), **but `ArmC_uniform_025` collapsed `40/40` (`TV = 0.3821 > 0.30`)** because exponent `1.16` sharpening + `M = 120` truncation induced effective per-step drift larger than the nominal `eps = 0.03` plugged into `rho_crit ≈ 0.1818` (`验 ⊭` / Rule 2).
3. **`H3` `SUPPORTED` (Surprise-Amplification Noise Trap):** Under `10%` synthetic noise, unverified surprise routing (`ArmD1`) collapsed much earlier (`9.0` vs. `15.45` gens, `-134.97` vs. `-36.28` reserve, `50.0` vs. `0.0` spurious symbols) than uniform `0.05`.
4. **`H4` `DEFEATED` (Core vs. Tail Bandwidth Separation):** At strict `rho = 0.05`, provenance-isolated routing (`ArmD2`) cleanly eliminated spurious symbols (`0.0`), promoted `5.0` real anomalies, and passed all `3/3` read-only `PRC11` `OPEN_LOCUS` wire checks (`daoli.semantic_compiler.interactive.OverlayEntry`: `S2 UNMAPPED_YET -> S1 CARRIER`, `E-FW2-SMUGGLE` on `S3` anchor smuggling), **yet still collapsed `40/40` (`TV = 0.8542`)** because tail-only anomaly routing at `5%` cannot offset `95%` synthetic sharpening on the drifting core distribution.
5. **`H5` `SUPPORTED` (Self-Defeating Failure Walls):** Delayed receipts (`ArmE1`, `lag = 8`, `40/40` collapse) and `40%` systematically forged receipts (`ArmE2`, `40/40` collapse, `20.125` spurious symbols) both break grounded routing (`CONE_UNREFUTABLE_BLIND_SPOT`).

---

## 4. Open `unmapped_yet` Frontiers (Rule 2)

1. Nonlinear multi-generation gradient/SGD fine-tuning amplification on real open-weight LLMs (beyond stylized simplex operators).
2. Oracle-free semantic verification of subtle claims when external world outcomes are delayed or unobservable (`ArmE1` / `ArmE2` walls).
3. Multi-decade empirical natural-language `idiom_drift` corpora separating genuine paradigm renewal from hollow synthetic imitation.
