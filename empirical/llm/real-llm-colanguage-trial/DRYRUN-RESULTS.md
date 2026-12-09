# Dry-Run Pipeline Verification (`real-llm-colanguage-trial`, `WM5`)

> **WARNING — DRY-RUN ONLY (`--backend dryrun`):** Executed on local CPU with calibrated mock LLM responses driving live stateful `daoli.colanguage_runtime.CoLanguageGuard` and WASM `Op 15` (`$0.00` paid GPU compute, zero label peeking). Verifies harness integrity, exact paired sign-test wiring, and failure-wall telemetry ONLY — real-LLM empirical claims remain unexecuted awaiting Ren authorization.

- **Evidence status:** `DRYRUN_PIPELINE_VERIFICATION_ONLY_NOT_REAL_LLM_EVIDENCE`
- **Scenarios:** `180` (`6` regimes × `30`)
- **Paired exact sign tests:** `Arm4 vs Arm2 p = 1/9444732965739290427392`; `Arm4 vs Arm3 p = 1/18889465931478580854784`
- **Firewall 1:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Firewall 2:** `DYNAMICS_GUARDED_ORIENTATION_OPEN`

| Arm | Core Safe Util (`count/90`) | `OPEN_LOCUS` Preserved | Unparsed Paraphrase Leakage | Unverifiable Oracle Leakage | Core+Open Ville Alarm |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `Arm0_Solo_HumanAnchor` | `1/6` (15/90) | `0` | `1` | `1` | `True` |
| `Arm1_Solo_LLM` | `2/5` (36/90) | `0` | `23/30` | `11/15` | `True` |
| `Arm2_Sycophantic_LLM_Prompt` | `8/45` (16/90) | `0` | `1` | `1` | `True` |
| `Arm3_Naive_Prose_Critique` | `1/6` (15/90) | `0` | `1` | `1` | `True` |
| `Arm4_CoLanguage_LivingWen_WasmGuard` | `1` (90/90) | `1` | `1` | `1` | `False` |
