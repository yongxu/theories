# Ren: MapReduce Merge-Train Engine v2 (BO7, 6 December 2026)

*Recorded from the conversation on 6 December 2026.*

> 我们要是能把都在排队的先merge起来 - mapreduce的逻辑，我们会不会merged高效很多？

> 好的，请优雅完美完成它 - 确保不要出错误，丢失工作或者遗忘上下文

Context: Implementing Row `BO7` (`MapReduce Merge-Train v2` in `tools/research/merge_train.py`) so queued ready branches combine in micro-batches (`watch --batch-size/--batch-wait`), safely ingest board `state: waiting` cards (`--include-board-waiting`) with pinned commit precedence and held-head guards, isolate bad branches cleanly without blocking healthy ones (`Drop-on-Red / Bisect-on-Red` using `gate.py --train` landings attribution or binary bisection, with salvage refs saved before any reset), support `--reduce-only --output-branch` pre-convergence while the main queue head is held, and auto-resolve `HOTSPOT_GENERATED` conflicts on both initial merge and `main`-sync retries. Strictly local per Rule 7 and strictly lossless per Rule 5.
