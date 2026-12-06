# Human Cold-Read & Four-Cut Confrontation Bench (`见道四刀对质台`)

Pure Python 3 stdlib tooling closing Stage 3 Common Ground (`公 ⇄`) and Normative Orientation (`向〔生〕`) workflows without modifying Lean core or `results/wisdom/`.

## Files

- [`confrontation_bench.py`](confrontation_bench.py): Four-cut exact-rational (`int`/`Fraction`) confrontation CLI:
  1. **Cut 1 (`验 ⊭` Model–World):** Enforces `NEVER_CERTIFIED_BY_FINITE_LOGS`, flags finite-to-eternal fallacies, and preserves 0-hit concepts as `unmapped_yet` (`依然未知`, never deadwood).
  2. **Cut 2 (`理 ⊢` Coupling & Viability Cone):** Checks unread loss-bearers / `self_refit_on_favored_share`, cadence aliasing (`lag >= 2*N - 1`) & `PacedStock` bounds, shared-reserve overdraw (`solo_ok` yet `joint_draw > renewal`), and single-apex capture risks.
  3. **Cut 3 (`独 ⊭` Is–Ought Boundary):** Enforces `lean_anchors == []` and explicit loss-bearer accounting on normative commitments, flagging Is–Ought smuggling (`FIREWALL2_SMUGGLE_DETECTED`).
  4. **Cut 4 (`向〔生〕` / `止戈` Open Future):** Evaluates reversible `AG EF` off-ramps, bounded non-escalatory deterrence (`止戈` / small-gain `<= 1`), diversity preservation, and `SelfSealingLock` / `GrimTrigger` risks.
- [`coldread_logger.py`](coldread_logger.py): One-command wrapper around [`HUMAN-COLD-READ-GUIDE.md`](../../theories/becoming/review/HUMAN-COLD-READ-GUIDE.md) (`Track A` + `Track B`). Defaults to `status: awaiting_human_run`, strictly refuses non-human actors (`actor_type != "human"`), and computes the SHA-256 digest of the locked verbatim response *before* displaying the scoring key path.
- [`cases/sample_confrontations.json`](cases/sample_confrontations.json): Built-in cases (`mozi_shangtong_vs_wuzhu`, `madhyamaka_catuskoti_vs_becoming_kernel`, `ai_oversight_commons_confrontation`).
- [`test_confrontation_bench.py`](test_confrontation_bench.py): `-O`-safe unit test suite.
- Companion civilizational stress reads: [`MOZI-AND-MADHYAMAKA-STRESS-READS.md`](../../drafts/2026-12-06-civilizational-confrontation/MOZI-AND-MADHYAMAKA-STRESS-READS.md) · [中文版](../../drafts/2026-12-06-civilizational-confrontation/MOZI-AND-MADHYAMAKA-STRESS-READS.zh.md).

## Usage (always with `-B -O` so zero `__pycache__` is created)

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/confrontation_bench.py list
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/confrontation_bench.py run all
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/confrontation_bench.py run mozi_shangtong_vs_wuzhu --json

PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/coldread_logger.py init --track A
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/human-coldread-confrontation/coldread_logger.py log --interactive --track A

PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/human-coldread-confrontation/test_confrontation_bench.py -v
```
