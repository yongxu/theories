# Source: Ren's 8 December 2026 Directive — `SLB4` (Non-Homogeneous & Large-Step Edge of Stability)

- **Date:** 2026-12-08 +07:00
- **Row:** `SLB4`
- **Context:** Swarm `SLB4` (`order: 321`, branch `theories-fork-20261208-2256-32a5a63a`) closing the strictly provable mathematics of non-homogeneous and large-step Edge of Stability (EoS) dynamics inside `StatisticalLearningBounds` (`+0` net Lean packages), paired with four formal impossibility/sharpness walls (`Wall 1–4`), dual non-entailment boundaries (`验 ⊭` and `独 ⊭`), a pre-registered empirical lab (`experiments/slb4-eos-lab/`), and explicit open-frontier boundaries for currently unclosed deep-learning regimes.
- **Role:** Verbatim source record per `AGENTS.md` Rule 5.

## Ren's verbatim directive (excerpt recorded in swarm brief `#106`)

```text
按本仓库一贯的 理 ⊢（可证核心机制）+ 锐利壁垒（Wall）+ 验 ⊭ / 独 ⊭ + 预注册实验 范式，100% 扎实闭合当前数学界可严格证明的非齐次/大步长 EoS 理论（SLB4）...
```

> *Provenance note:* Recorded verbatim from the coordinator's assignment excerpt in board message `#106`; ellipses mark where the coordinator truncated the full chat prompt in the worker brief.

## AI context (not Ren's words)

- **Scope & four-part structure (`SLB4`):**
  1. **Core provable mechanisms (`理 ⊢`):** Spectral sharpness & Hellmann–Feynman derivative, Damian–Nichani–Lee (2023) local non-homogeneous cubic self-stabilization (`(x_t, z_t)`), Cohen et al. (ICLR 2025) Central Flow tangency/variance law & projected strict descent (`EdgeOfStabilitySelfStabilization.lean`), plus two exact closed-form discrete non-homogeneous models (`NonHomogeneousDiscreteEoS.lean`): biased factorization `u*v + b - 1` and softening potential `(a/2)*log(1 + (x - c)^2)` with exact period-2 orbit and `2/η < a < 4/η` stability bifurcation.
  2. **Four proved failure walls (`Wall 1–4`, `EdgeOfStabilityWalls.lean`):** Wall 1 (hardening quartic/cubic blowup above `2/η`), Wall 2 (non-smooth biased ReLU kink `¬ DifferentiableAt` at `0`), Wall 3 (period-2 limit cycle trapping strictly positive loss), and Wall 4 (uncoupled OOD `FiberSplit` witness).
  3. **Dual non-entailment boundaries (`验 ⊭` / `独 ⊭`):** Finite prefix agreement never certifies asymptotic/closed-property guarantees (`agree_refutes_closed_cert`), and EoS/training dynamics never entail evaluative/normative orientations (`ParamIndep.cannot_entail`).
  4. **Pre-registered empirical lab & open frontiers (`用 ▷` / `Rule 2`):** Pre-registered predictions `P1–P6` in `experiments/slb4-eos-lab/`, honestly flagging global arbitrary-depth non-smooth EoS, multi-eigenvalue chaos, mini-batch + Adam coupling, and unconditional OOD generalization as open frontiers beyond the proved theorems.
