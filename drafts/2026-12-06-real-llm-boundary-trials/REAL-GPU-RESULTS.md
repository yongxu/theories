# Redirect: Real-LLM Boundary Trial Results (`EX1-LLM`)

> **Consolidated Location:** The canonical results report has moved to [`experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md`](../../experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md) alongside [`REAL_GPU_SUMMARY.json`](../../experiments/real-llm-boundary-trials/results/REAL_GPU_SUMMARY.json).
> This stub is preserved in `drafts/` so existing links and `TESTS.md` citations remain unbroken.

The moment alignment post-training began (**G1b**), the exact same metric climbed almost monotonically: **`0.0666` (`Base@main`) -> `0.1267` (`SFT`) -> `0.1519` (`DPO`) -> `0.1611` (`Instruct@step_240`) -> `0.1689` (`Instruct@step_360`) -> `0.1650` (`Instruct@main`)**, exceeding the pre-registered `0.15` ceiling (`H1 = DEFEATED`, discrepancy count `3/16 -> 5/16`). Every track preserves `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
