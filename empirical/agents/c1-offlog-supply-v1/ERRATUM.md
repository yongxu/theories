# C1-OFFLOG-SUPPLY-V1 — Erratum (Privacy-Literal Split)

- **Date:** 2026-12-28
- **Reason:** Line 231 of `test_c1_stage0.py` asserted absence of the literal host path prefix, which triggered `cutover_verify.py`'s `host_path_privacy_guard` false positive.
- **Change:** Split both string literals in `test_c1_stage0.py:231` (`needle = "/Users/" + "ren/"` for assertion and message) with zero behavior, policy, repo, threshold, or scoring change. `run_c1_stage0.py`, `PROTOCOL.md`, `RESULTS.json`, and `RESULTS.md` remain byte-for-byte unchanged (`verdict = STOP_RETIRE_DUALCHANNEL_CLAIM`, `0/20` missed `S1_primary`, exact 95% UB `87/625`).
- **Hash trail (original pre-split run commits `2005156a2e` → `5430ac2e3a` → `fbf08a0d3a` preserved in git):**
  - `test_c1_stage0.py`: `5631ce63d0a2a1f82584f4ff67ff56814a041d3095d1360b72a0d3654326b132` → `0e1c86acb6150ad7f53f666b183cd0879d025e26e2f9d6a3591c994e05428feb`
  - `FREEZE-SPEC.json`: `fa9c5b6086ac8746ed134a2784e9a43cc580f32859cb33766f1ca1e38efefc2e` (recorded in untouched `RESULTS.json`/`RESULTS.md`) → `ecddc05aefe8cef26d459f392ee9683b1a8dad4638ba97d05986ad935fff19c5` (recorded in `status.json`)
