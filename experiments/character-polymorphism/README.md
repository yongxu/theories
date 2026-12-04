# Character Polymorphism (`CP1`) — Reproducible Empirical Extraction Pipeline

Pure-stdlib Python 3.11 empirical testbed for **CP1: Mathematical & Empirical Laws of Chinese Character Polysemy / Polymorphism**, inside the **Seeing the Way (`见道`) / Mapping `道理`-Wisdom** project.

## Purpose & Design

This directory evaluates two empirical predictions paired with the Lean 4 formalization (`CharacterPolymorphism`), strictly honoring **Rule 2** (explicit failure boundaries, confounder ablations, and `unmapped_yet` / `依然未知` tagging for zero/sparse strata—never "deadwood"):

1. **Prediction 1 (Law 1 — Contextual Side-Information Decoding):**
   - Evaluates contextual sense disambiguation on grounded verbatim passages from local Chinese corpora across **11 target characters**:
     - **Polymorphic group ($n = 7$):** `通`, `理`, `生`, `打`, `开`, `合`, `道`
     - **Accidental homonym control group ($n = 4$):** `花`, `白`, `干`, `别`
     - **Boundary probe (`v2.5.0 unmapped_yet`):** `如` / `如同` (aligned with `theories/becoming/results/data/daoli-glyph-dag.json`)
   - Metrics: stratified 5-fold CV & leave-one-out (LOO) accuracy and macro-F1, deterministic spherical k-means ($K \in \{2, 3, 4, 5\}$) conditional entropy $\hat{H}(\text{sense} \mid s, C_{\text{cluster}})$ and normalized ratio $\hat{H}_{\text{norm}}$, paired with a **context-shuffled null control** and **context-window ablation** ($w \in \{1, 2, 5, 10\}$).
   - *Pre-registered honesty note:* Law 1 predicts contextual separability for **both** surviving polymorphic characters and accidental homonyms; Prediction 2 is the primary separator between true polymorphism and accidental homonymy.

2. **Prediction 2 (Law 2 — Shared Low-Rank Operator Axis Across Domains):**
   - Over local corpus domains meeting `min_domain_count = 5`, computes domain-residual operator vectors $\tilde{v}_{s, d_k} = \text{unit}(\mu(s, d_k) - \mu_{\text{bg}}(d_k))$ and paired cross-domain transformation shifts $\Delta_s(d_a \to d_b)$ vs. background domain shifts $\Delta_{\text{bg}}(d_a \to d_b)$ using pure-stdlib PPMI collocations and exact cyclic Jacobi SVD (`dim = 32` cross-check).
   - Controls mechanical $1/m$ inflation via domain-count-normalized excess concentration $\tilde{\rho}_1(s) = (\rho_1(s) - 1/m) / (1 - 1/m)$, alongside mean pairwise cosine $\overline{\cos}(s)$, leave-one-domain-out (LODO) transfer cosine, and a **frequency-matched domain-shuffled null control**.
   - Compares Polymorphic ($n = 7$) vs. Accidental Homonym ($n = 4$) using **exact $\binom{11}{4} = 330$ permutation tests** and **exact Mann–Whitney U tests**.

3. **Confounder Ablations & Rule 2 Boundaries:**
   - **Dual-script `干` / `乾` / `幹` ablation:** preserves raw forms alongside canonical Traditional $\to$ Simplified mapping (`開→开`, `別→别`, `{乾,幹}→干`) and reports separate cross-domain geometry for raw `干`, `乾`, `幹` vs. merged `干`.
   - **Sparse-stratum `unmapped_yet` check (`打`, `花`):** strata with `count < 5` (including 0 hits for `打` in `classical_medicine_history`) are explicitly marked `unmapped_yet` (`依然未知`), never extrapolated into 1-token centroids.
   - **Verbatim failure boundaries:** logs classical superposition (`道可道，非常道`, `吾生也有涯`), poetic resonance, script-merger collisions, `白马非马` false-isomorphism boundary, window truncation (`自开自落`), and `如`/`如同`.

## Files

- `corpus_loader.py` — Pure-stdlib local Chinese corpus loader across 5 domains (`classical_philosophy`, `classical_medicine_history`, `classical_poetry_lit`, `modern_formal_alignment`, `vernacular_dialogue`), MediaWiki/Markdown cleaning, dual-script mapping, Rule 2 `unmapped_yet` auditing, and environment probe.
- `sense_annotations.json` — Verbatim grounded corpus annotations (`265` target instances across 11 chars with `>= 24` per char and `>= 5` per sense, `24` instances for `如`, and `10` failure-boundary passages).
- `extract_polysemy.py` — Pure-stdlib PPMI + cyclic Jacobi SVD pipeline, Prediction 1 & 2 evaluations, null controls, exact 330-split permutation/MWU tests, and Markdown/JSON report generation.
- `test_character_polymorphism.py` — `-B -O`-safe unit & integration tests (zero bare `assert`s, 100% verbatim provenance verification, linear algebra exactness, and Rule 7 absolute-path leak guard).
- `results/polysemy_empirical_results.json` — Deterministic machine-readable results (`character-polymorphism-empirical/1`).
- `results/SUMMARY.md` — Human-readable empirical summary with full tables, p-values, ablations, and negative findings.
- `NEON-LOG.md` — Environment probe, confounder audit, and session review log.

## Reproducible CLI Commands (`-B -O`, stdlib only, zero network)

Run from the repository root:

```sh
# 1. Inspect local corpus counts & environment probe
python3 -B -O experiments/character-polymorphism/corpus_loader.py --corpus-root .

# 2. Run deterministic empirical extraction & statistical audit
python3 -B -O experiments/character-polymorphism/extract_polysemy.py \
  --corpus-root . \
  --annotations experiments/character-polymorphism/sense_annotations.json \
  --out-json experiments/character-polymorphism/results/polysemy_empirical_results.json \
  --out-md experiments/character-polymorphism/results/SUMMARY.md \
  --window 5 --dim 32 --seed 20261205 --check

# 3. Run unit & provenance verification tests
python3 -B -O -m unittest experiments/character-polymorphism/test_character_polymorphism.py -v
```
