# Source: Ren's 10 December 2026 Frontier Directive — `MEOS1` (Multi-Eigenvalue Nonlinear Edge-of-Stability Stability Tube & Cone Projection)

- **Date:** 2026-12-10 +07:00
- **Row:** `MEOS1`
- **Role:** Source provenance & hard-frontier mandate (`sources/15-codex-theory-conversations/`).
- **Compute / Tool Scope:** `$0.00` local CPU compute (pure stdlib + PyTorch CPU); zero paid APIs/GPUs; zero global hotspot edits.

## Verbatim Prompt From Ren (2026-12-10 02:02 +07:00)

> "好的，那你来做：走真正的数学硬骨头（少而狠，只啃世界真未解的问题）：
> 不再写“1D/有限集玩具模型”，只挑一个学界真没证出来的问题去死磕（例如：脱离 NTK 后深层非线性特征学习中，共享隐表征抗低秩擦除的精确几何相变条件；或非线性多特征值 EoS 下的稳定管定理）——哪怕花很久只证出一条真东西，也比写 200 条已知推论强十倍。"

## Frontier Scope Derived Under `AGENTS.md` Rules 1–7

1. **Genuine Open Problem (`Cohen & Damian, ICLR 2025` / Multi-Scale EoS 2026):** Establish exact, non-asymptotic discrete-time geometry and stability for arbitrary $k \ge 1$ simultaneous Edge-of-Stability eigenvalues and $m \ge 1$ slow coordinates (`StatisticalLearningBounds/MultiEigenvalueEoSTube.lean`), avoiding 1D/finite-set shortcuts:
   - **Pillar 1:** Multi-mode Central-Flow LCP $\leftrightarrow$ NNLS minimizer $\leftrightarrow$ exact Euclidean projection onto the sharpness-non-increasing cone $C_\Gamma$, SPD existence/uniqueness, and suppressed-mode super-exponential extinction.
   - **Pillar 2:** Exact discrete anti-symplectic energy growth identity when quartic softening $Q = 0$ ($\mathcal{V}_{t+1} > \mathcal{V}_t$ for every $\eta > 0$, explaining why pure cubic valleys cannot stabilize discrete GD).
   - **Pillar 3:** Analytic Bregman–quadratic equivalence + explicit hypocoercive perturbed Lyapunov contraction $\mathcal{W}_\gamma(z_{t+1}, u_{t+1}) \le (1 - \eta c_{\mathrm{diss}})\mathcal{W}_\gamma(z_t, u_t)$, forward-invariant tube $\Omega_R$, geometric decay, and ISS `Becoming.Viability.Kernel` certification under bounded $C^3$ nonlinear step remainders.
   - **Pillar 4:** Genuine multi-mode ($k \ge 2$) cross-mode hardening instability wall (`Q_{ii} > 0` per 1D slice yet indefinite off-diagonal coupling drives finite-time escape from every bounded tube).
   - **Pillar 5:** Permanent firewalls `验 ⊭` (`Becoming.FinitePrefixFirewall`) and `独 ⊭` (`Becoming.EvaluativeIndependence.ParamIndep`).
2. **Pre-Registered Local PyTorch + Valley Confrontation (`experiments/multi-eig-eos-tube-lab/`):** Test both exact $k$-mode coupled valleys ($k \in \{2, 3, 4\}$) and genuine multi-layer PyTorch MLPs (`tanh` and `GELU`) at $k \ge 2$ EoS, preserving any `DEFEATED` predictions verbatim under `NEVER_CERTIFIED_BY_FINITE_LOGS`.
