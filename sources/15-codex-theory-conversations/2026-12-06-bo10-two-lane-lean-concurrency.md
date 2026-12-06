# Ren: Two-Lane Lean Concurrency & Solo Intra-Process Threading (BO10, 6 December 2026)

*Recorded from the conversation on 6 December 2026.*

> Solo -j 1 前 9 槽几乎清零：Slot 0（WT）、Slot 1（SS1 #123）、Slot 2（CFP7 #124）、Slot 3（CS3）、Slot 4（BGK2）、Slot 5（BGK3 #125）、Slot 6（PNP4）、Slot 7（UFOLD1 Tier-1 7 调用方改线 + DualGluing 折叠，剩余旧壳调用已降为 0！）、以及 Slot 9（HA4 #127 AestheticMirrorHA4） 全部已编译验证、合入 main 并关单！
>
> 这是不是会导致很慢？

> 请修复。

Context: Implementing Row `BO10` (`Two-Lane Lean Concurrency & Solo Intra-Process Multi-Threading`): separating `Init`-only (`mathlib: false`) Lean checks onto a dedicated lightweight fast lane (`lean-light-*.lock`, `BECOMING_LIGHT_LEAN_SLOTS`, `check_periphery.py --light-jobs`) so they never queue behind heavy Mathlib builds, while scaling intra-process Lean threads (`BECOMING_LEAN_THREADS` / `-j`) up to `4` under `Solo` (`LEAN_SLOTS == 1`) so single-slot Mathlib builds use idle CPU cores without duplicating Mathlib RAM. Strictly local per Rule 7 and `-O`-safe (zero bare `assert`s).
