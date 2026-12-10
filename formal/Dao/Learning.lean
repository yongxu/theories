import Dao.Learning.RelationalGenesis
import Dao.Learning.ResidualAndNorm
import Dao.Learning.AttentionAndICL
import Dao.Learning.SuperpositionAndLoRA
import Dao.Learning.CompressionAndGrokking
import Dao.Learning.MultiEigenvalueEoS
import Dao.Learning.CompressionBridge

/-!
# Neural Learning Dynamics & Representational Obstructions (`Dao.Learning`, Rank 2)

Umbrella barrel re-exporting all seven `Dao.Learning.*` modules:
- `Dao.Learning.RelationalGenesis` (`0`-axiom `Init` + `Dao.Core.*` ONLY)
- `Dao.Learning.ResidualAndNorm` (Pre-RMSNorm, AdamW spherical equilibrium, Edge of Stability, two-timescale retention)
- `Dao.Learning.AttentionAndICL` (Dobrushin rank collapse, 1-layer bigram wall, 2-layer induction copy head, linear attention = 1-step GD, high-`β` gradient suffocation)
- `Dao.Learning.SuperpositionAndLoRA` (low-rank head nullspace `FiberSplit`, Welch frame interference, ReLU kink wall, LoRA tangent rank `≤ 2r` & Frobenius Bessel lower bound)
- `Dao.Learning.CompressionAndGrokking` (three-phase quotient reorganization, `k`-XOR zero low-degree correlation wall, discrete metastability & leap-1 staircase, signed cancellation vs stripping, OOD flatness `FiberSplit`)
- `Dao.Learning.MultiEigenvalueEoS` (arbitrary-`k, m` multi-eigenvalue Edge-of-Stability LCP ↔ NNLS ↔ cone projection onto `{v | ∀ i, (Γᵀ v)_i ≤ 0}`, SPD existence & suppressed-mode extinction, `Q = 0` discrete anti-symplectic energy growth, Bregman quadratic bounds + hypocoercive contraction & ISS `ViabilityKernel` under `Q ≻ 0`, `k = 2` cross-mode hardening escape wall with positive 1D slices, and `验 ⊭` / `独 ⊭`)
-/
