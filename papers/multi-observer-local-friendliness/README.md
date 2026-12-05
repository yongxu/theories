# Paper 16 — Multi-Observer No-Go: Local Friendliness, the Decoherence–Broadcastability Phase Bridge, and Frauchiger–Renner (`CFP4`)

*Upgrading single-observer operational underdetermination to physical multi-observer constraints inside one interconnected causal unfolding*

Paper 16 (Row `CFP4`, reserved catalog slot `paper16`) belongs to the Mapping Wisdom (道理) Paper Collection within *Seeing the Way* (见道).
The English manuscript follows Western theoretical/foundational physics conventions with parenthetical Chinese repository terms and pinyin glosses. It links Extended Wigner's Friend Local Friendliness (Bong et al. 2020; cf. Brukner 2018; `OneFriendModel`, `TwoFriendModel`, and Bell-local vs. PR-box strict weakness), an original quantitative decoherence–visibility–broadcastability phase bridge joining `CFP1` (`CausalFlowPhysics`) and `CFP3` (`InevitableLaws`), an explicit 4-qubit unitary memory-register run-conditional reconstruction of Frauchiger–Renner (`FrauchigerRenner`), and a non-vacuous 3-witness LF + FR interpretation-cost quadrilemma bounded by **Firewall 1** (empirical macroscopic-collapse frontier) and **Firewall 2** (evaluative independence).

Bilingual repository guides:
- English: [`MULTI-OBSERVER-NOGO.md`](../../theories/becoming/topics/MULTI-OBSERVER-NOGO.md)
- 中文: [`MULTI-OBSERVER-NOGO.zh.md`](../../theories/becoming/topics/MULTI-OBSERVER-NOGO.zh.md)

**Local Mac standing (`AGENTS.md` Rule 7):** Strictly local; nothing is pushed, submitted, sent out, or licensed. Shared collection registration (`papers/CATALOG.json`, `papers/README.md`, `lakefile.toml`, `periphery-manifest.json`, `lean-architecture.json`, `FOUNDATION-FREEZE-v1.json`) is left untouched on this branch for `HC1` merge-train integration.

## Directory Layout

| File | Purpose |
|---|---|
| [`paper-en.md`](paper-en.md) | Main English physics paper; §6.2 binds propositions `M1.1`–`M4.6` to machine-checked Lean declarations. |
| [`citations.json`](citations.json) | Complete normalized theorem headers, source lines, axiom profiles, and receipt SHA-256. |
| [`verify_citations.py`](verify_citations.py) | Stdlib-only, `-O`-safe receipt/source/table verifier (`--strict-lines` and `--gate`). |
| [`companion/REFEREE-AUDIT-LOG.md`](companion/REFEREE-AUDIT-LOG.md) | Independent cross-model blind adversarial review log and remediation record. |

## Verification Summary

- **Modules (`4`):** `MultiObserverNoGo.LocalFriendliness`, `MultiObserverNoGo.WignerDecoherencePhase`, `MultiObserverNoGo.FrauchigerRenner`, `MultiObserverNoGo`
- **Verified Counts:** `105` authored theorems, `59` definitions, `9` inductive/structure types (`30` `HeadlineContracts` examples, `21/21` tamper controls passed, `0` custom axioms)
- **Receipt SHA-256:** `7f6c56f4095a349a5d4667e52f044429fdb492a3ce0e579276d24a2afa659d7d` (`7f6c56f4095a`)

## Local Verification

```sh
# 1. Fresh snapshot build of all 4 Lean 4 modules, kernel axiom & premise audit,
#    30 HeadlineContracts, frozen-path checks, and 21/21 tamper controls
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/check_multi_observer_nogo.py

# 2. Non-overwriting receipt verification
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/check_multi_observer_nogo.py --check-only

# 3. Verify all §6.2 citations, live module & checker hashes, headers, and tamper counts
python3 -B -O papers/multi-observer-local-friendliness/verify_citations.py --strict-lines --gate
```
