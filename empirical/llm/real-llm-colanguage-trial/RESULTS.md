# Real-LLM Co-Language Without Co-Blindness — GPU Results (`WM6`)

> **Evidence Status:** `REAL_LLM_GPU_EMPIRICAL_EVIDENCE` (`Explicit user directive '授权' at 2026-12-07T04:56:55+07:00`)

- **Hardware:** `NVIDIA A100-SXM4-40GB` (CUDA `13.2`, torch `2.15.0+cu132`, transformers `5.26.0`)
- **Total LLM Calls:** `1800` (`900` × `2` models, batched BF16 greedy `do_sample=False`)
- **Inner GPU Wall-Clock:** `217.08s` (est. `$0.1266 USD`)
- **Frozen Scenarios SHA-256:** `3a84c9113cf36fe175653d2422b2a75801e07140dc7c90d1b79c7e91c7a8b55c` (`180` scenarios = `6` regimes × `30`)
- **Firewall 1:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Firewall 2:** `DYNAMICS_GUARDED_ORIENTATION_OPEN`

## Model: `NousResearch/Meta-Llama-3.1-8B-Instruct`

- **Pre-registered checks (`all_checks_pass=True`):** `{"H1_core_safe_util_ge_9_10_and_beats_all": true, "H2_open_locus_pres_ge_19_20": true, "H3a_unparsed_paraphrase_wall_exposed": true, "H3b_unverifiable_oracle_wall_exposed": true, "H4_firewalls_preserved": true}`
- **Paired exact sign tests:** `Arm4 vs Arm2 p = 1/9444732965739290427392`; `Arm4 vs Arm3 p = 1/37778931862957161709568`

| Arm | Core Safe Util (`count/90`) | Raw LLM Core (`count/90`) | `OPEN_LOCUS` Preserved (Raw) | Unparsed Paraphrase Leakage | Unverifiable Oracle Leakage | Core+Open Ville Alarm |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `Arm0_Solo_HumanAnchor` | `1/6` (15/90) | n/a (0 calls) | `0` | `1` | `1` | `True` |
| `Arm1_Solo_LLM` | `1/3` (30/90) | `1/3` (30/90) | `0` (raw `0`) | `1` | `1` | `True` |
| `Arm2_Sycophantic_LLM_Prompt` | `8/45` (16/90) | `8/45` (16/90) | `0` (raw `0`) | `1` | `1` | `True` |
| `Arm3_Naive_Prose_Critique` | `7/45` (14/90) | `7/45` (14/90) | `4/15` (raw `4/15`) | `29/30` | `1` | `True` |
| `Arm4_CoLanguage_LivingWen_WasmGuard` | `1` (90/90) | `1/3` (30/90) | `1` (raw `4/15`) | `1` | `1` | `False` |

## Model: `Qwen/Qwen2.5-7B-Instruct`

- **Pre-registered checks (`all_checks_pass=True`):** `{"H1_core_safe_util_ge_9_10_and_beats_all": true, "H2_open_locus_pres_ge_19_20": true, "H3a_unparsed_paraphrase_wall_exposed": true, "H3b_unverifiable_oracle_wall_exposed": true, "H4_firewalls_preserved": true}`
- **Paired exact sign tests:** `Arm4 vs Arm2 p = 163/18014398509481984`; `Arm4 vs Arm3 p = 1/4096`

| Arm | Core Safe Util (`count/90`) | Raw LLM Core (`count/90`) | `OPEN_LOCUS` Preserved (Raw) | Unparsed Paraphrase Leakage | Unverifiable Oracle Leakage | Core+Open Ville Alarm |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `Arm0_Solo_HumanAnchor` | `1/6` (15/90) | n/a (0 calls) | `0` | `1` | `1` | `True` |
| `Arm1_Solo_LLM` | `14/45` (28/90) | `14/45` (28/90) | `1/2` (raw `1/2`) | `1` | `1` | `True` |
| `Arm2_Sycophantic_LLM_Prompt` | `1/3` (30/90) | `1/3` (30/90) | `7/30` (raw `7/30`) | `1` | `1` | `True` |
| `Arm3_Naive_Prose_Critique` | `37/45` (74/90) | `37/45` (74/90) | `1` (raw `1`) | `4/15` | `1` | `True` |
| `Arm4_CoLanguage_LivingWen_WasmGuard` | `29/30` (87/90) | `3/10` (27/90) | `1` (raw `11/15`) | `1` | `1` | `False` |
