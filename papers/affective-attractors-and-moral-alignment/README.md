# Paper 9: A Dynamical Map of Emotions and Behavioral Attractors

- **Main paper (Chinese):** [`paper-zh.md`](paper-zh.md) — *《情绪与行为吸引子的动力学地图：多维认知对齐的形式机制、相变壁垒与可证伪神经—行为检验》*
- **Bilingual structural dynamics maps:** [`AFFECTIVE-ATTRACTORS.zh.md`](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md) · [`AFFECTIVE-ATTRACTORS.md`](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.md)
- **Stratum 1 Lean 4 formal package (`37` authored theorems: `27` `0`-axiom L1 + `10` Mathlib L2):** [`experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/) ([provenance & verification receipt](companion/PROVENANCE.md))
- **Stratum 2 pre-registered stress lab (`v1.1.0` archived + `v2.0.0` held-out + post-hoc diagnostics):** [`experiments/affective-attractors-lab/RESULTS.md`](../../experiments/affective-attractors-lab/RESULTS.md) · [`POSTHOC-DIAGNOSTICS.md`](../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)
- **Machine-checked citation ledger (`29` unique core anchors):** [`citations.json`](citations.json) · [`verify_citations.py`](verify_citations.py) · [`test_verify_citations.py`](test_verify_citations.py)
- **Cross-model peer review audit log:** [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md)

## Local Verification Commands (`AGENTS.md` Rule 7: local only)

All commands are read-only / non-destructive with respect to committed receipts and frozen lab hashes:

```bash
# 1. Verify Lean 4 package, full transitive import & kernel axiom audit, 10/10 negative tampers,
#    and committed receipt match without overwriting receipt UTC
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/check_affective_attractors.py --check-only

# 2. Verify Paper 9 citations, source SHA-256, complete header signatures, and §8 Audit Table sync
python3 -B -O papers/affective-attractors-and-moral-alignment/verify_citations.py --strict-lines
python3 -B -O -m unittest papers/affective-attractors-and-moral-alignment/test_verify_citations.py -v

# 3. Verify pre-registered stress lab unit tests (6/6 disjoint dev seeds)
python3 -B -O -m unittest experiments/affective-attractors-lab/test_affective_attractors_lab.py -v
```
