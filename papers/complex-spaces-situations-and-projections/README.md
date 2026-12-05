# Paper 11 — Why Complex Numbers, Which Spaces, What Situations, and Where Projections Arise

*An operational panorama from causal flows to quantum theory and bounded observation*

Paper 11, Row `CFP2`, belongs to the Mapping Wisdom (道理) Paper Collection within *Seeing the Way* (见道).
The English manuscript follows academic mathematical-physics conventions: operational preparations, explicit composition assumptions, discriminating experiments (情境), and distinct projection maps (投影).
It joins real–complex quantum separation, causal/operational/Hilbert representations, six discriminating situations, and five projection stages in Stratum 1, with empirical correspondence and evaluative independence kept explicit as Firewalls 1 and 2.

The finite-dimensional algebraic Renou result excludes real independent-source attainment of $6\sqrt2$; the external NPA numerical bound near $7.66$ is separate.
The bilingual reader guides provide the short route: [English](../../theories/becoming/topics/CAUSAL-SPACES-AND-PROJECTIONS.md) · [中文](../../theories/becoming/topics/CAUSAL-SPACES-AND-PROJECTIONS.zh.md).
The [package receipt][receipt] verifies 151 theorems, 92 definitions, and 7 types in six modules, 56 standalone headline contracts, and 21/21 tamper controls. Paper 11 §6.2 gives exactly 57 reviewed theorem anchors, whose ID-to-module/declaration assignments are frozen independently inside `verify_citations.py`.

**Local Mac standing:** under [AGENTS.md Rule 7](../../AGENTS.md), this work remains local; it is not pushed, submitted, sent out, or licensed for release.
Project credit is maintained in [COMMONS.md](../../COMMONS.md).

## Directory layout

| File | Purpose |
|---|---|
| [paper11-complex-spaces-situations-and-projections.md](paper11-complex-spaces-situations-and-projections.md) | Main English manuscript; §6.2 binds propositions to frozen Lean declarations. |
| [citations.json](citations.json) | Complete normalized theorem headers, source lines, axiom profiles, and the receipt SHA-256. |
| [verify_citations.py](verify_citations.py) | Standard-library, optimization-safe receipt/source/table verifier; emits JSON compatible with the collection gate. |
| [companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md) | Frozen evidence, module and checker hashes, independent dual-family findings, and the item-by-item remediation ledger. |

## Local verification

From the repository root, verify the manuscript against the [clean-snapshot receipt][receipt] and the current Lean sources.

```sh
python3 -B -O papers/complex-spaces-situations-and-projections/verify_citations.py --strict-lines
python3 -B -O papers/complex-spaces-situations-and-projections/verify_citations.py --gate
```

Both modes enforce the frozen 57-ID set and exact reviewed assignments, reject duplicate declaration names, and require all six source hashes, all three checker files, consistent declaration totals, and exactly 21 passing tamper controls. Strict mode checks exact lines and axiom sets. Gate mode accepts line shifts and axiom reductions while checking current source hashes, complete normalized headers, and the receipt digest.

The Lean harness also supports non-overwriting verification of the frozen receipt:

```sh
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/check_causal_space_projection.py --check-only
```

That command re-elaborates the package and verifies the existing receipt without overwriting it (verified live at `060d863c21e419fe5389027efb344c6a2f593a4c21ff858b0988ec2eb50e264e`). A failed harness run does not overwrite the passing receipt. Step A expanded `FROZEN` to 20 entries, including all nine upstream root Lean files, and supplied a non-vacuous one-dimensional, singular-outcome `RealNetworkModel` witness for the real-ceiling control.

Shared collection registration is deferred to HC1 on HC-TRAIN-9; the CFP2 board row is to be updated at freeze.

[receipt]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/causal-space-projection-verification.json
