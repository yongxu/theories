import Dao.Learning.Discrete.RelationalGenesis
import Dao.Learning.Neural.ResidualAndNorm
import Dao.Learning.Neural.ResidualReadout
import Dao.Learning.Neural.AttentionAndICL
import Dao.Learning.Neural.SuperpositionAndLoRA
import Dao.Learning.Neural.CompressionAndGrokking
import Dao.Learning.Neural.CompressionBridge
import Dao.Learning.Neural.EoSConeProjection
import Dao.Learning.Neural.EoSHypocoerciveTube
import Dao.Learning.Neural.SymmetrySplitting

/-!
# Learning Dynamics & Representational Obstructions Barrel (`Dao.Learning`, Rank 2)

Re-exports all 10 `Dao.Learning` modules across 2 axiom-pure sub-namespaces:
`Discrete` (`0`-axiom `Init`-only `#[]`) and `Neural` (Mathlib standard axioms, `0 sorryAx`).
No module in `Dao.Learning` imports `Dao.Alignment`.
-/
