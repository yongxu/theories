# Paper 17 — Four Post-Quantum Obstructions and Conditional Self-Dual Bloch-Ball Uniqueness ($D=3$): Formal Boundaries Around Why Quantum Mechanics

*Causal composition, depolarized Information Causality, two-copy Local Orthogonality, Boxworld dynamical triviality, entropic barriers, and conditional Bloch-ball uniqueness, with machine-checked boundaries*

Paper 17, Row `CFP5`, belongs to the Mapping Wisdom (道理) Paper Collection within *Seeing the Way* (见道).
The English manuscript follows academic mathematical-physics conventions: base-norm operational spaces, no-signaling probability tables (`NSBox`), genuinely local shared-randomness depolarization, nested van Dam binary-tree recurrences, multi-copy Local Orthogonality cliques, dual-cone polytope automorphisms, Short–Wehner / Al-Safi–Short entropy axioms, and $D$-dimensional Euclidean Bloch-ball self-duality.
Rather than claiming a single machine-checked derivation of $\mathbb{C}^2$ from device-independent causal composition alone, it unites three clearly delimited components in Stratum 1: (i) four independent obstructions against post-quantum Boxworld / PR-box correlations, (ii) a conditional locally tomographic self-dual Bloch-ball EPR criterion forcing $D = 3$, and (iii) `QuantumL3` unitary/entropy reference witnesses, joined by an unpadded contingent `QuantumUniquenessLaw` together with explicit Rule 2 (`EmpiricalPrefixMonitor`) and 0-axiom `ParamIndep` boundary schemas ($\tilde{Q} \setminus Q$, $d \ge 2$ reconstruction literature, and evaluative independence).

The bilingual reader guides provide the short route: [English](../../theories/becoming/topics/QUANTUM-UNIQUENESS.md) · [中文](../../theories/becoming/topics/QUANTUM-UNIQUENESS.zh.md).
The [package receipt][receipt] verifies **227 authored theorems, 114 authored definitions, and 7 authored types** across six modules (`QuantumUniqueness` root + 5 submodules), **78 direct headline contracts plus 1 bundle projection contract** (`QuantumUniquenessLaw`) in `HeadlineContracts.lean`, **31/31 passing tamper and definition-mutation controls**, and **0 anti-drift violations** (`scanned_theorems = 227`, `gate2_underscore_premises = 0`, `gate3a_empty_firewall2 = 0`, `gate3b_law_trivial_field_violations = 0`, `gate3b_prop_bundle_violations = 0`, `gate3b_tuple_conjunctions = 0`, `gate4_scope_valid = true`). Paper 17 §6.2 gives **50 reviewed theorem anchors** (`P1.1`–`P6.13`), whose ID-to-module/declaration assignments, `required_claim_terms`, `forbidden_claim_patterns`, and pinned 0-axiom `{}` theorems (`P2.7`, `P6.11`) are enforced independently inside `verify_citations.py`.

**Local Mac standing:** under [AGENTS.md Rule 7](../../AGENTS.md), this work remains local; it is not pushed, submitted, sent out, or licensed for release.
Project credit is maintained in [COMMONS.md](../../COMMONS.md). Tracking stands on [the becoming workboard](../../_process/BECOMING-WORKBOARD.md).

## Directory layout

| File | Purpose |
|---|---|
| [paper-en.md](paper-en.md) | Main English manuscript; §6.2 binds 50 propositions (`P1.1`–`P6.13`) to verified Lean declarations. |
| [citations.json](citations.json) | Complete normalized theorem headers, source lines, axiom profiles, `required_claim_terms`, and the receipt SHA-256. |
| [verify_citations.py](verify_citations.py) | Standard-library, `-B -O`-safe receipt/source/table/claim verifier (`--strict-lines` and `--gate`). |
| [companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md) | Receipt evidence, module/checker hashes, anti-drift gates, dual-family Round 1 findings, and remediation log. |

## Local verification

From the repository root, verify the manuscript against the [clean-snapshot receipt][receipt] and the current Lean sources:

```sh
python3 -B -O papers/causal-flux-and-quantum-uniqueness/verify_citations.py --strict-lines
python3 -B -O papers/causal-flux-and-quantum-uniqueness/verify_citations.py --gate
python3 -B -O papers/causal-flux-and-quantum-uniqueness/verify_citations.py --strict-lines --gate
```

Both modes enforce the frozen 50-ID set, exact reviewed assignments, `required_claim_terms`, `forbidden_claim_patterns`, and manuscript guards against §6.2, reject duplicate declaration names, and require all six source hashes, all three checker files, consistent declaration totals (`227` theorems, `114` defs, `7` types), `78 + 1` headline/projection contracts, both pinned 0-axiom `{}` theorems, anti-drift gate passes, and all `31` passing tamper/mutation controls. Strict mode checks exact lines and axiom sets; gate mode accepts line shifts and axiom reductions while checking current source hashes, complete normalized headers, `required_claim_terms`, and the receipt digest (`ebb36b910b5425e1987f6f8a7ad5cccd100e31ca8d7bd7e90dcdbe63b4711594`).

The Lean harness also supports non-overwriting verification of the existing receipt:

```sh
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/check_quantum_uniqueness.py --check-only
```

Shared collection registration (`papers/CATALOG.json`, `papers/README.md`) is deferred to HC1 integration.

[receipt]: ../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/quantum-uniqueness-verification.json
