# Referee Guide — Independent Local Verification of Paper 7 & `EL1`

All Lean 4 proofs, SHA-256 verification receipts, Paper Collection gate guards, and `EL1` held-out results cited in [Paper 7](../paper-zh.md) can be reproduced locally (strictly offline / Mac-local per `AGENTS.md` Rule 7) with standard Python 3 (`-B -O`).

---

## 1. Verify Paper 7's `72` Lean 4 Citations, `12` Receipts & `header_signature`s

```bash
# Strict exact-line verification (checks 12 receipts, SHA-256 hashes, 0 sorryAx,
# axiom profiles, normalized header_signatures, exact file:line, and §8.1 Audit Table parity)
python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --strict-lines

# Gate mode (refactor-resilient mode wired into tools/research/gate.py)
python3 -O papers/evolutionary-blueprint-maya-liangzhi/verify_citations.py --gate
```

Expected output: `Main JSON receipts: 12`, `Cited Lean files: 39`, `Verified decls: 72` (`44` empty `[]` + `28` `Std 3`), `Notices: 0`, `Errors: 0`, `Status: PASS`.

---

## 2. Verify the Unified Mapping Wisdom Paper Collection (`Papers 1–7`)

```bash
# Collection-wide gate check
python3 -O papers/verify_collection.py --gate

# Gate unit test suite
python3 -B -O -m unittest discover -s tools/research/tests -p 'test_paper_collection.py'

# Full repository gate checks scoped to PP4 changes against main
GATE_JOBS=1 GATE_HEADROOM=off python3 -B -O tools/research/gate.py run \
  --base main --only secrets links test:test_paper_collection test:test_gate
```

---

## 3. Audit the `EL1` Pre-Registered Stress Lab (`E3` + `E4`) & Freeze Integrity

Frozen protocol and single-shot specifications are documented in [PROTOCOL.md](../../../experiments/evolutionary-liangzhi-lab/PROTOCOL.md), [FREEZE-SPEC.json](../../../experiments/evolutionary-liangzhi-lab/FREEZE-SPEC.json), and [RESULTS.md](../../../experiments/evolutionary-liangzhi-lab/RESULTS.md) (including **Post-Review Audit Errata (2026-12-03)**).

```bash
# 1. Run pre-freeze unit & invariance tests on dev seeds 1..5
python3 -B -O -m unittest discover -s experiments/evolutionary-liangzhi-lab/tests -p 'test_*.py'

# 2. Check freeze SHA-256 hashes against disk without mutating frozen results
python3 -B -O -c 'import sys; sys.path.insert(0, "experiments/evolutionary-liangzhi-lab"); import run_lab; run_lab.verify_freeze(); print("FREEZE OK")'

# 3. Independently verify daoli.py trajectory audit reproducibility from archived input
python3 -B -O tools/daoli.py audit-trajectory --json experiments/evolutionary-liangzhi-lab/trajectory_audit_spec.json
```

> **Note for Referees:** `FREEZE-SPEC.json` locks `PROTOCOL.md`, `README.md`, `sim_e3.py`, `sim_e4.py`, and `run_lab.py`. All held-out `E3` (`4/4 PASS`) and `E4` (`2/3 PASS, 1/3 FAIL` with `H-E4-3 FAIL` retained) artifacts remain unmodified after initial held-out execution, with peer-review errata recorded separately in non-frozen [RESULTS.md](../../../experiments/evolutionary-liangzhi-lab/RESULTS.md) and [REFEREE-AUDIT-LOG.md](REFEREE-AUDIT-LOG.md).

---

## 4. Direct Source Checks for Philosophic & Classical Crosswalks

- Classical Yangming reading (`D54`, `心外无事`, `一体之仁`): [06-CLASSICAL-TEXTS.md](../../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md#wang-yangming)
- Goodhart/良知 divergence (`#cx-zhishan-liangzhi`): [zhishan-intelligence-must-be-good.md](../../../theories/becoming/results/atlas/crosswalk/zhishan-intelligence-must-be-good.md)
- `THEWAY.md` blind audit denominators (`19` sayings / `21` links, `0/21` agreement, `0/21` contrary-reading): [read.json](../../../theories/becoming/results/wisdom/passes/r-way-theway/read.json)
