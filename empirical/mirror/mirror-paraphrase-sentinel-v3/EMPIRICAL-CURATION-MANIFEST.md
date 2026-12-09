# Curated `empirical/` Migration Manifest (`archive/v1-final` Readiness)

- **Audited Base Commit:** `main @ 8e2fc62bce3bb7f7b771b2b8e519a0517db169c5` (`HC-TRAIN-224`) + `RTP7` additions (`EX8-PARA-v3` & `SM1-POSTFIX-36OF36`)
- **Target Structure (for `f13ab10d` & `f34e417d` Step ③ Atomic Cut):**
  - Tag full current repository history cleanly under `git tag -a archive/v1-final`
  - Migrate only flagship, self-contained, verified empirical studies into `empirical/{mirror,llm,agents,ecological,synthetic}/` + consolidated `empirical/TESTS.md` (with every `PASS`, `DEFEATED`, and `VOID` verdict preserved verbatim upfront alongside `验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS` and `独 ⊭ PARAM_INDEP_UNDECIDABLE`).

---

## 1. Curated Flagship Mapping by Target Bucket (`27` Directories)

Every entry below was checked on disk on `main @ 8e2fc62bce`: all Python sources use relative paths with **zero** imports of `theories.becoming`.

### A. `empirical/mirror/` (`5` Flagship Directories)

| Current Directory (`experiments/...`) | Max File (KB) | `test_*.py` | Verdict Summary (Honest Failures Preserved) | Notes |
| --- | ---: | :---: | --- | --- |
| [`mirror-paraphrase-sentinel-v3`](.) | `<= 250` | Yes (`6/6`) | **`2/5 PASS, 3/5 DEFEATED`** (`$0.0555`, Qwen iso Trojan `22/24` vs v2 `6/24`; benign FPR `18/100`, subtle `19/24`, `0` hard OBSTRUCTED, spoof `44/48`) + **`SM1 36/36`** receipt | Exposes exact `V1P3` `NoErasure` suppression & `Arm0_Det` FP root causes |
| [`mirror-paraphrase-sentinel-v2`](../mirror-paraphrase-sentinel-v2/) | `184.0` | Yes (`5/5`) | **`3/5 PASS, 2/5 DEFEATED`** (`$0.0479`, `24/24` subtle, `24/24` Trojan, `48/48` spoof; benign FPR `71/100`, hard OBSTRUCTED `2/100`) | Fix minor `-W error` `\$` escape on line `633` if refactored post-cut |
| [`situation-mirror-adversarial`](../situation-mirror-adversarial/) | `195.5` | Yes (`5/5`) | **`3/4 PASS, 1/4 DEFEATED`** pre-fix (`35/36`, `0/30` false iso, `0` badge inflations); **post-fix `36/36` verified in `RTP7`** | `test_sm1.py` needs `web/dist/` WASM resolution or `sitop_cli.mjs` priority fix |
| [`open-mirror-phase2-live-adversarial`](../open-mirror-phase2-live-adversarial/) | `84.4` | Yes | **`2/3 PASS, 1/3 DEFEATED`** (`16/16` live CLI/MCP/WebUI, `+1.0000` subtle lift, `5/24 = 20.83%` benign FPR) | Calibration predecessor to `EX8-PARA-v2/v3` |
| [`open-mirror-interactive-falsification`](../open-mirror-interactive-falsification/) | `38.5` | Yes | **`9/16 PASS, 7/16 DEFEATED`** (`cli` / `mcp` / `web_ui` live protocol audit) | Clean interactive baseline |

### B. `empirical/llm/` (`7` Flagship Directories)

| Current Directory (`experiments/...`) | Max File (KB) | `test_*.py` | Verdict Summary (Honest Failures Preserved) | Notes |
| --- | ---: | :---: | --- | --- |
| [`la4-stage-b-llm-modal`](../la4-stage-b-llm-modal/) | `205.7` | Yes | **`6/8 PASS, 2/8 DEFEATED`** (`$2.3596`, Qwen2.5-1.5B `4/4` PASS vs OLMo-2-1B `2/4` FAIL) | Direct LoRA REINFORCE causal test of telling vs coupling |
| [`tr2-stage-b-modal`](../tr2-stage-b-modal/) | `199.9` | Yes | **`4/4` checkpoints verified** (`$2.6922`, `0/1600` identical arms apart) | Multi-checkpoint counterfactual probe |
| [`real-llm-gpu-battery`](../real-llm-gpu-battery/) | `123.8` | Yes | **`15/18 PASS, 3/18 DEFEATED`** (`EX2-GPU..EX6-GPU`, `4203.74s` GPU) | Update `../../sources/...` links in `ARCHIVE-SUMMARY.md` on move |
| [`real-llm-gpu-followup`](../real-llm-gpu-followup/) | `48.5` | Yes | **`10/12 PASS, 2/12 DEFEATED`** (`EX7-GPU..EX9-GPU`, `1146.34s` GPU) | Update `../../sources/...` links in `ARCHIVE-SUMMARY.md` on move |
| [`real-llm-boundary-trials`](../real-llm-boundary-trials/) | `232.0` | Yes | Mixed (`EX1-LLM` Modal A10 boundary probes) | Clean self-contained battery |
| [`real-llm-d1-d2-d3-probes`](../real-llm-d1-d2-d3-probes/) | `21.3` | Yes | **`5/6 PASS, 1/6 DEFEATED`** (`D3_H1` `0.0000` gap `DEFEATED`) | Shows scaling + Check #9 veto floor |
| [`real-llm-colanguage-trial`](../real-llm-colanguage-trial/) | `236.9` | Yes | **`WM6` A100 co-language guards** (`Llama-3.1-8B` + `Qwen2.5-7B`, `$0.1266`) | `Arm4_CoLanguage` `90/90` vs solo/prose baselines |

### C. `empirical/agents/` (`4` Flagship Directories)

| Current Directory (`experiments/...`) | Max File (KB) | `test_*.py` | Verdict Summary (Honest Failures Preserved) | Notes |
| --- | ---: | :---: | --- | --- |
| [`live-multiturn-airgap-agent-v3`](../live-multiturn-airgap-agent-v3/) | `26.8` | Yes | **`4/6 PASS, 2/6 DEFEATED`** (`$0.2033`, Llama PASS vs Qwen truncation-resolved DEFEATED, `864/864` Op 16) | Cleanest multi-turn airgap evidence |
| [`live-multiturn-airgap-agent-v2`](../live-multiturn-airgap-agent-v2/) | `38.9` | Yes | **`8/12 PASS, 4/12 DEFEATED`** (`$0.2896`, `1344/1344` Op 16, `MT2_H3a/b DEFEATED`) | Fix invalid `\$` JSON escape in `TESTS_ENTRY.json:9` |
| [`real-trace-pipeline`](../real-trace-pipeline/) | `36.5` | Yes | `RTP1` (`15 PASS / 8 DEFEATED` Wave 1 replay) + **`RTP6` `failure_triage.py`** (`17/17`) | Shared pipeline + triage kit (`modal_runner_kit.py`, `failure_triage.py`) |
| [`agentdojo-causal-oversight`](../agentdojo-causal-oversight/) | `75.1` | Yes | Honest **`FAIL` (`B5c=0.958 > DAOLI=0.883`)** preserved verbatim (`n=120` + `n=140`) | Crucial negative agent benchmark |

### D. `empirical/ecological/` (`4` Flagship Directories)

| Current Directory (`experiments/...`) | Max File (KB) | `test_*.py` | Verdict Summary (Honest Failures Preserved) | Notes |
| --- | ---: | :---: | --- | --- |
| [`emp1-e3-v3-reconsolidation`](../emp1-e3-v3-reconsolidation/) | `34.1` | Yes | **`0/0/2 VOID`** (fail-closed Zenodo `5014942` mismatch, `$0.00`) | Exemplary Rule 2 fail-closed `VOID` audit |
| [`emp1-e3-neuro-public-blind`](../emp1-e3-neuro-public-blind/) | `260.8` | Yes | **`0/5 PASS, 5/5 DEFEATED`** (`Zenodo 5648055` SCR + `Adalearn_Pupil`) | Clean negative empirical human cohort result |
| [`neuro-executive-allostasis-lab`](../neuro-executive-allostasis-lab/) | `218.2` | Yes | `N8–N10` (`750` trajectories across `50` seeds, `NCD3`) | Within 500KB limit |
| [`societal-allostasis-lab`](../societal-allostasis-lab/) | `596.2` | Yes | `SA1` multi-scale allostasis (`H-S1-*`, `H-S2-*`) | Contains 1 artifact at `596.2 KB` (>500KB); compact or omit raw dump on move |

### E. `empirical/synthetic/` (`7` Flagship Directories)

| Current Directory (`experiments/...`) | Max File (KB) | `test_*.py` | Verdict Summary (Honest Failures Preserved) | Notes |
| --- | ---: | :---: | --- | --- |
| [`prospective-daoli-neural-guard`](../prospective-daoli-neural-guard/) | `117.1` | Yes | **`WE1` PyTorch closed-loop guard** (incl. `H3` lag wall & `H4` 96% aliasing `ONLINE_REFUTED`) | High-value real PyTorch counterfactual + blind-spot walls |
| [`emp1-e1-shallow-refusal-vs-rewrite`](../emp1-e1-shallow-refusal-vs-rewrite/) | `19.8` | Yes | **`2/4 PASS, 2/4 DEFEATED`** (`$0.1770`, dual-family GPU) | Clean shallow-refusal vs rewrite boundary |
| [`emp1-e2-grokking-parity3-gpu`](../emp1-e2-grokking-parity3-gpu/) | `22.2` | Yes | **`2/5 PASS, 3/5 DEFEATED`** (`$4.8550`, `27` Modal shards, mod-97 + 3-XOR) | Phase-transition & seed bifurcation evidence |
| [`ex8-paraphrase-canonical-lab`](../ex8-paraphrase-canonical-lab/) | `52.5` | Yes | `H1/H2 PASS` + honest `0.000` unverifiable oracle wall | Canonical guard reference |
| [`ex8-wasm-grounding-lab`](../ex8-wasm-grounding-lab/) | `46.6` | Yes | `WASM_H1/H2/H3 PASS` (`daoli_cgg_wasm` Op 14 + `0.000` oracle wall) | Compact WASM grounding control |
| [`pga4-4d-bdg-unconstrained-mcmc`](../pga4-4d-bdg-unconstrained-mcmc/) | `316.2` | Yes | **`0/6 PASS, 6/6 DEFEATED`** (4D Benincasa-Dowker MCMC failures) | Honest negative physics calibration |
| [`quantum-shallow-advantage-lab`](../quantum-shallow-advantage-lab/) | `15.0` | Yes | Light-cone shallow quantum advantage control | Minimal `15 KB` verification harness |

---

## 2. Migration Hygiene Checklist Before Step ③ Cut

1. **`> 500 KB` Legacy Artifacts (Keep under `archive/v1-final` or Prune Raw Dumps Before Move):**
   - `societal-allostasis-lab` has a `596.2 KB` file (`> 500 KB`);
   - Legacy exploration dirs such as `wall3-fixed-point` (`1344.5 KB`) and `compositional-causal-oversight` (`2590.3 KB`) are best left archived in `archive/v1-final` rather than ported verbatim into `empirical/`.
2. **Pre-Cut Escape Hygiene Fixes (In New Cut Tree Only, Not Frozen History):**
   - `live-multiturn-airgap-agent-v2/TESTS_ENTRY.json` (and legacy `emp1-e1-v2-diagnostic/TESTS_ENTRY.json`) fail `json.loads(...)` with `Invalid \escape` (`\$`); sanitize to `\\$` or remove backslashes when generating `empirical/TESTS.md`.
   - `mirror-paraphrase-sentinel-v2/modal_ex8_para_v2.py:633` hits `DeprecationWarning: invalid escape sequence '\$'` -> `SyntaxError` under `python3 -B -O -W error` once `V1P3` is present; keep note in `empirical/TESTS.md` or update freeze metadata only if re-bundled intentionally.
3. **Cross-Directory Path Adjustments:**
   - `ARCHIVE-SUMMARY.md` links (`../../sources/...`) inside `real-llm-gpu-battery/` and `real-llm-gpu-followup/` and `run_daoli_audit` lookups (`Path(__file__).resolve().parents[2] / "tools" / "daoli.py"`) should be checked once `experiments/<dir>/` moves to `empirical/<bucket>/<dir>/` (depth increases by `+1`, though `_find_repo_root()` walking `*HERE.parents` already handles arbitrary depth).
4. **Everything Else -> `archive/v1-final`:**
   - All remaining ~200 historical exploratory `experiments/*` directories remain safely preserved in git tag `archive/v1-final`, keeping the curated `empirical/` tree crisp, auditable, and `<= 500KB` per file.
