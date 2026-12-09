# Real-LLM Co-Language Without Co-Blindness Trial (`Row WM5` / `WM6`)

> **Status:** `REAL_LLM_GPU_EMPIRICAL_EVIDENCE` (Authorized single-shot Modal `A100-40GB` run completed `217.08s`, est. `$0.1266 USD`, `1,800` inference calls across `NousResearch/Meta-Llama-3.1-8B-Instruct` & `Qwen/Qwen2.5-7B-Instruct`).

- Empirical Results Report: [`RESULTS.md`](RESULTS.md)
- Reproducible Replay Artifact: [`results/REAL-GPU-RESULTS.json`](results/REAL-GPU-RESULTS.json)
- Raw GPU Generations (`1,800` replies): [`results/raw_gpu_outputs.json`](results/raw_gpu_outputs.json)
- Hardware & Cost Receipt: [`results/modal_gpu_metadata.json`](results/modal_gpu_metadata.json)
- Pre-Registered Protocol & Frozen Spec: [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`GPU-BUDGET-AND-AUTHORIZATION.md`](GPU-BUDGET-AND-AUTHORIZATION.md)
- Deterministic Scenario Generator (`N = 180`): [`scenarios.py`](scenarios.py)
- Modal Launcher & Multi-Backend Runner: [`modal_run_gpu.py`](modal_run_gpu.py) · [`run_trial.py`](run_trial.py)
- Offline Dry-Run Verification Report: [`DRYRUN-RESULTS.md`](DRYRUN-RESULTS.md)
- Unit & Replay Archive Tests (`-B -O -W error`): [`test_trial.py`](test_trial.py) · [`test_colanguage_runtime_and_cli.py`](test_colanguage_runtime_and_cli.py)

## Reproduce Deterministic Local Replay & Verification

```bash
python3 -B -O experiments/real-llm-colanguage-trial/run_trial.py --backend replay --replay-file experiments/real-llm-colanguage-trial/results/raw_gpu_outputs.json
python3 -B -O -W error -m unittest discover -s experiments/real-llm-colanguage-trial -v
```
