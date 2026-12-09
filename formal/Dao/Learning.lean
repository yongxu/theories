import Dao.Learning.RelationalGenesis
import Dao.Learning.ResidualAndNorm
import Dao.Learning.AttentionAndICL
import Dao.Learning.SuperpositionAndLoRA
import Dao.Learning.CompressionAndGrokking

/-!
# Neural Learning Dynamics & Representational Obstructions (`Dao.Learning`, Rank 2)

Umbrella barrel re-exporting all five `Dao.Learning.*` modules:
- `Dao.Learning.RelationalGenesis` (`0`-axiom `Init` + `Dao.Core.*` ONLY)
- `Dao.Learning.ResidualAndNorm` (Pre-RMSNorm, AdamW spherical equilibrium, Edge of Stability, two-timescale retention)
- `Dao.Learning.AttentionAndICL` (Dobrushin rank collapse, 1-layer bigram wall, 2-layer induction copy head, linear attention = 1-step GD, high-`β` gradient suffocation)
- `Dao.Learning.SuperpositionAndLoRA` (low-rank head nullspace `FiberSplit`, Welch frame interference, ReLU kink wall, LoRA tangent rank `≤ 2r` & Frobenius Bessel lower bound)
- `Dao.Learning.CompressionAndGrokking` (three-phase quotient reorganization, `k`-XOR zero low-degree correlation wall, discrete metastability & leap-1 staircase, signed cancellation vs stripping, OOD flatness `FiberSplit`)
-/
