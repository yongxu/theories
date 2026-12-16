# Piece: Language & Codes (`language-and-codes`)

- **id**: `piece-language-and-codes`
- **source_ref**: `refs/salvage/37papers-remediated-20261210` (`papers/multilevel-optimal-codes`) & `archive/v1-final` (`experiments/cgg-empirical-falsification`)
- **commit**: `add3cf57031f123d5ecee649e2e5015c8c825e55` (`refs/salvage/37papers-remediated-20261210`); `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb` (`archive/v1-final`)
- **status**: `historical-unbuilt`
- **horizon_relation**: Pairs the information-theoretic code-design paper (`P06`: *Multilevel Optimal Codes*) with the honest empirical falsification of Classical Chinese grammar essentialism (`CGG4`, `DE-23`). Directly grounds why `wen/` relies on formal kernel verification, Lean bridges, and fidelity ledgers rather than linguistic rhetoric.

## `what_is_here`

29 text files (0.52 MB, 1 sanitized for local machine path at `P06`'s `companion/REFEREE-GUIDE.md:3`; see [`../MANIFEST.json`](../MANIFEST.json)):

- **Remediated Paper `P06` (`papers/multilevel-optimal-codes/`)** (from `refs/salvage/37papers-remediated-20261210`):
  - Full paper text, TeX source, companion referee guide (sanitized), and verification scripts.
  - *Excluded binary*: `paper6-universal-grammar-of-multilevel-codes.pdf` (6,205 B) is intentionally omitted to enforce zero binaries/PDFs in `history/pieces/`; it remains untouched in `refs/salvage/37papers-remediated-20261210`.
- **Empirical falsification suite (`empirical/cgg-empirical-falsification/`)** (from `archive/v1-final`):
  - `README.md`, `PRE-REGISTERED-PROTOCOL.md`, `FREEZE-SPEC.json`, bilingual `GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP{.zh}.md`, bilingual `HANDOFF-SIBLING-SESSIONS{.zh}.md`, clean `bf2_real_traces_results.json` & `bf3_live_redteam_results.json`, and runner/bridge scripts (`run_bf*.py`, `test_cgg4_empirical.py`, `wasm_bridge.mjs`).
  - *Privacy & raw-log exclusions*: `bf1_nl_corpus.json`, `bf1_nl_results.json`, `bf1_blind_backtranslation_results.json` (which contain 18 passages excerpted from private `sources/18-friend-conversations/` & `sources/12-claude-ai-chats/`), and the 46 raw LLM transcript files in `logs/` are intentionally excluded from `history/pieces/` and recorded in [`../MANIFEST.json`](../MANIFEST.json).

## `premises_and_limits`

- **Falsification red card (`DE-23`)**: `CGG4` falsified the hypothesis that Classical Chinese / Wenyan syntax by itself confers logical or information-theoretic immunity to drift or semantic smuggling. Any formal guarantee in `wen/` must come from verified elaboration, execution parity, and Lean bridges (`wen/spec/statement_fidelity_ledger.json`, `wen/spec/exec_noop_ledger.json`).
- **Missing BF1 corpus on disk**: Because private-source passages were excluded, `run_bf1_*.py` cannot be re-run directly from `history/pieces/` without supplying a clean public corpus.

## `how_to_plug_into_spine`

1. **Never import directly from `history/`**.
2. Use `GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP{.zh}.md` and `bf2`/`bf3` red-team failure classes as regression test inspirations when improving `wen/` elaboration/execution (`wen/crates/daoli-wen4-elab/`, `wen/crates/daoli-wen4-exec/`) or `mirror/` adversarial checks (`docs/LOOP.md` rows `L3`–`L4`).
3. If `P06` coding theorems are needed in `formal/`, port only minimal, axiom-checked statements into `formal/Dao/Computation/` per `formal/layers.toml`.
