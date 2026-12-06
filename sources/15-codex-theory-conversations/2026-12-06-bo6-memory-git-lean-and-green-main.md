# Ren: Memory, Git, Dual-Slot Lean & Green Main Unblocking (BO6, 6 December 2026)

*Recorded from the conversation on 6 December 2026.*

> 感觉现在的瓶颈好像不是cpu了，现在的瓶颈是什么？

> 好的，这四个事情请做

Context: Four bottleneck-relief actions authorized by Ren after observing ~31% idle CPU while 32 GiB RAM + 19–25 GiB swap contention, 26 worktrees, 59,667 loose Git objects with blocked `auto gc`, Solo `-j 1` Lean queuing, 3 global index hotspot conflicts (`sources/README.md`, `_process/DIRECTIVE-INDEX.md`, `_process/architecture/generated-manifest.json`), and 7 pre-existing `main` check failures throttled throughput:
1. Relieve memory/swap/disk immediately (stop orphaned Friday background processes and `git worktree remove` verified merged/salvaged clean worktrees strictly under Rule 5).
2. Run lossless `git repack -a -d -k`, clear stale `gc.log` files, and refresh the commit-graph without pruning any object (`Rule 5`).
3. Enable headroom-gated dual-slot `-j 1` independent leaf Lean builds (when swap < 14 GiB and free disk >= 30 GiB) plus centralized hotspot auto-resolution and single-pass index generation in `tools/research/merge_train.py` and board rules.
4. Fix the pre-existing `main` red checks (`test_checker_steps`, `test_wave4_checkers`, `dossiers`/`test_review_packet`, `test_theory_graph`, `test_e2e_a1_phase0_artifacts_and_worktree.py`, plus best-effort cached `proof_uses.py`) without touching `PRC10`-owned files (`daoli/`, `tools/research/tests/test_daoli_*`).
