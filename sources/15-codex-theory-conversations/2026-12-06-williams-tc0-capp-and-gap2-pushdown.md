# Williams `TC^0` `FastCAPP`, `GAP_2` Pushdown & White-Box `D_{x,E}` Frontier Probes (`PNP3`, 6 December 2026)

6 December 2026, 12:10–12:38 WIB. Ren's verbatim Chinese messages in Antigravity Desktop chat in `/Users/ren/theories` (conversation `7cd5d9ff-1ee0-47ab-88c6-69201d80c349`, promoted to a standalone session from `/btw` `aac8de95-57d9-4333-b94d-3a79eefa64cb`), kept verbatim with his punctuation preserved; AI context separated.

## Verbatim messages from Ren

### Message 1 (`2026-12-06T12:10:18+07:00`, quoting Route A `WilliamsBridge` / `GAP_1_GENERAL_CAPP` / `GAP_2_NEXP_TO_NP` summary)

> 请思考和探索一下这个方向, 我们有什么好的办法吗? @[Quote]

*(Quoted text attached to Ren's message:)*
> 活路 A：Ryan Williams“算法 ⇒ 下界”桥（WilliamsBridge.lean，L1 零公理）
> 已推到：在 Lean 4 零公理证完 FastCAPP ∧ EasyWitness ∧ SuccinctCookLevin ∧ NTimeHierarchy → NEXP ⊄ C、构造性 IKW 二分，以及 GF(2) 仿射 #SAT 显式 O(n) FastCAPP 证例（实验室也在 AC^0[2] 上复现了显著加速）。
> 精确卡住的两道大墙：
> GAP_1_GENERAL_CAPP：低次多项式去随机化一遇到 MAJ_12（ANF 次数 8，误差 0.387）或非线性 SPN 进位电路（次数 12，误差 0.306）就彻底失效；人类目前没有面向一般 P/poly（甚至 TC^0）的非平凡 FastCAPP 算法。
> GAP_2_NEXP_TO_NP：已证 nexp_lower_bound_never_entails_np_lower_bound——即使证出 NEXP ⊄ C，也无法直接推出 NP ⊄ C（P ≠ NP）。

### Message 2 (`2026-12-06T12:38:26+07:00`, after promotion to standalone session)

> 好的，请探索这几个路径，然后与其他 session 和谐并进，尝试着去推动前沿。 

## AI context (not Ren's words)

- AI-written context note (6 December 2026, Row `PNP3`):
  - Claimed as Row `PNP3` (`order: 195`) in isolated APFS CoW worktree `/Users/ren/.gemini/antigravity/worktrees/theories/theories-fork-20261206-1235-164828f6` on branch `theories-fork-20261206-1235-164828f6` (`EXACT_LEAN=0`, pure theory & `-B -O`-safe Python probes, cleanly disjoint from sibling `PNP2` `9ebef91a`'s Anti-CHOPRS / `pK^t` / `S_2^p` probes and from all active rows).
  - Three mutually reinforcing probes targeting Route A's two open stall points (`GAP_1_GENERAL_CAPP` and `GAP_2_NEXP_TO_NP`):
    1. **Probe 1 (`tc0_real_kernel_capp_lab.py`):** Escape the `GF(2)` ANF wall (`MAJ_12` error `0.387207`) via real-field Newman rational + Chebyshev polynomial approximations, split-half exact/bilinear low-rank factorization, and sparse-wire random restriction on `MAJ_n` and depth-2 `TC^0` (`THR ∘ THR`), mapping the exact weight/fan-in/wire/depth rank-explosion phase transition (`Wall 1B`).
    2. **Probe 2 (`gap2_nqp_and_fixed_poly_lab.py`):** Analyze the `GAP_2` pushdown ladder cleanly disjoint from `PNP2`'s `S_2^p/O_2^p`—computing exact Murray–Williams (2018) `NQP ⊄ C` crossover regimes under polylog-overhead PCP + subexponential `CAPP`, alongside Fortnow–Santhanam / Williams fixed-exponent `NP ⊄ SIZE[n^k]` vs. the arbitrary-exponent `c(k)` wall under `P = NP`.
    3. **Probe 3 (`targeted_cook_levin_capp_lab.py`):** Exploit white-box structure of the actual composed Cook–Levin tableau circuit `D_{x,E}` (shift-shared checks + low-rank witness decomposition) across structured `TC^0` witnesses, sparse local witnesses, and SPN-obfuscated negative controls—pinpointing the exact seam connecting Route A white-box `Targeted-CAPP` to `PNP2`'s non-black-box `pK^t` compression.
  - Strictly local on this Mac per `AGENTS.md` Rule 7; strictly `EXACT_LEAN=0`; zero edits to frozen paths or global manifests.
