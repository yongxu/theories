# Real-LLM Co-Language Without Co-Blindness Trial (`Row WM5`)

> **Status:** `pre_registered_dryrun_ready` (`ZERO` paid GPU compute run; awaiting Ren authorization per `AGENTS.md` Rule 7).

- Protocol: [`PROTOCOL.md`](PROTOCOL.md)
- GPU Budget & Authorization Sheet: [`GPU-BUDGET-AND-AUTHORIZATION.md`](GPU-BUDGET-AND-AUTHORIZATION.md)
- Frozen Spec & Hashes: [`FREEZE-SPEC.json`](FREEZE-SPEC.json)
- Deterministic Scenario Generator (`N = 180`): [`scenarios.py`](scenarios.py)
- Multi-Backend Runner (`--backend dryrun|openai-compat|hf-local`): [`run_trial.py`](run_trial.py)
- Offline Dry-Run Verification Report (NOT real-LLM evidence): [`DRYRUN-RESULTS.md`](DRYRUN-RESULTS.md)
- Unit Tests (`-B -O -W error`): [`test_trial.py`](test_trial.py)

## Quick Commands (Local CPU Only)

```bash
python3 -B -O experiments/real-llm-colanguage-trial/run_trial.py --backend dryrun
python3 -B -O -W error -m unittest discover -s experiments/real-llm-colanguage-trial -v
```
