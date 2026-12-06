# Handoff: `WEN2` → `EMP1` & Human Cold-Read Track

- **From:** `WEN2` (`9eea79dd`, `antigravity/wen2-unified-living-surface-20261207`)
- **To:** `EMP1` / `EX1-PUB` / `WM6` empirical & cold-read tracks

## Ready-to-Use Offline Deliverables (Zero Paid Runs)
1. **Free-Text Paraphrase Fail-Closed Guard:** `daoli/colanguage_runtime.py` adds opt-in `audit_free_text_paraphrase_candidates(...)` wired into `CoLanguageGuard.step(operational_text=..., has_oracle=...)`, routing untrusted candidate clauses + operational directives through real `daoli_cgg_wasm` `Op 15` (`unparsed_paraphrase_wall` `30/30 -> 0/30` offline in `test_paraphrase_candidate_guard.py`). Frozen `WM6` files remain 100% untouched.
2. **Human Cold-Reading Kit:** `experiments/wen-cold-reading/COLD-READING-PACKET.zh.md` packages 4 brace-free classical specimens (`道律篇` / `元贯篇` / `造符篇` / `开合篇`) at `STATUS: AWAITING_HUMAN_RUN (completed_sessions: 0)`.
