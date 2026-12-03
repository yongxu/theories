# Paper 11 · From Affective & Cognitive Attractors to Interconnected Becoming (`EA4`: `EA1 + EA2 + EA3`)

One continuous three-act narrative uniting **113 machine-checked Lean 4 (`v4.30.0-rc2`) theorems** (`81` zero-axiom L1 + `32` Mathlib Std 3 L2) and **2,720 pre-registered stress-lab episodes** (`19/20` frozen criteria, with the `EA1` `H-A1-1` empirical wall preserved upfront) across emotions as low-latency routers (`EA1`), cognitive upgrades and the Machiavellian ToM Firewall cliff (`EA2`), and non-self cognitive boundaries, coupled living dance, cognitive re-examination, 3-way causal partition, and the orthogonal Firewall 1/2 seat of `生生不息` (`EA3`).

- **Main synthesis paper (Chinese):** [`paper-zh.md`](paper-zh.md) — *《从情绪与心智吸引子到缘起共舞：局部理性、无我边界与生生不息的完整形式化叙事》*
- **10-minute human-reader executive overviews:** [中文总览 (`FROM-AFFECT-TO-LIVING-DANCE.zh.md`)](../../theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.zh.md) · [English Overview (`FROM-AFFECT-TO-LIVING-DANCE.md`)](../../theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.md)
- **Component papers & technical guides:** [Paper 9 (`EA1`)](../affective-attractors-and-moral-alignment/paper-zh.md) · [Paper 10 (`EA2`)](../cognitive-attractors-and-theory-of-mind/paper-zh.md) · [Nine-Family Map (`EA1+EA2`)](../../theories/becoming/AFFECTIVE-ATTRACTORS.zh.md) · [Interconnected Becoming (`EA3`)](../../theories/becoming/INTERCONNECTED-BECOMING.zh.md)
- **Machine-checked cross-trilogy ledger (`38` flagship anchors across all 6 `.lean` files & 3 receipts):** [`citations.json`](citations.json) · [`verify_citations.py`](verify_citations.py) · [`test_verify_citations.py`](test_verify_citations.py)
- **Independent cross-model peer review audit log:** [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md)

## Local Verification Commands (`AGENTS.md` Rule 7: local only)

Run from the repository root:

```bash
paper_dir=papers/from-affective-attractors-to-interconnected-becoming

# 1. Verify all 38 cross-trilogy citations, all 3 Lean receipts, all 6 .lean source hashes,
#    complete untruncated header signatures, §8 Audit Table sync, and bilingual overview links
python3 -B -O "$paper_dir/verify_citations.py" --strict-lines
python3 -B -O "$paper_dir/verify_citations.py" --gate

# 2. Run -O-safe negative tamper & parser tests
python3 -B -O -m unittest "$paper_dir/test_verify_citations.py" -v
```
