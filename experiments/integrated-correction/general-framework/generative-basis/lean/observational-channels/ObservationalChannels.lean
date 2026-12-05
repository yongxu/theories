import ObservationalChannels.ObservationalFidelity
import ObservationalChannels.ClassicalL2
import ObservationalChannels.SureSafety

/-!
# Observational Channels, Fidelity Floors & Classical L2 Models (`ObservationalChannels`)

Layer-2 observational channel mathematics consolidated from `ObservationalFidelity`,
`SurvivalDistinguishability`, `QuantitativeTransfer`, `InterfaceBits`, and the bipartite /
instrument / option-value model layers of `OperationalSpace.Models.ClassicalL2`:
- `ObservationalChannels.ObservationalFidelity`: finite-carrier TV blindness floors, 3-way
  multi-query separation, Dobrushin contraction tubes, and cemetery obstructions.
- `ObservationalChannels.SurvivalDistinguishability`: Krylov word stabilization and observable
  fiber lumpability bounds.
- `ObservationalChannels.QuantitativeTransfer`: correlated judge pool drift, Gaussian aliasing
  and sequential sample-complexity vs. lag-horizon walls.
- `ObservationalChannels.InterfaceBits`: confusability strong powers and `C₂` fiber cliques.
- `ObservationalChannels.ClassicalL2`: projective readout instruments, bipartite CHSH bounds,
  universal classical broadcasting, and `Becoming.HandoffOptionEntry` DPI joins.

What is not proved here (Rule 2): empirical identification of transition kernels, Dobrushin
constants, or noise distributions from finite data streams; base simplex definitions live in
`OperationalSpace.SimplexBase` and core probability/Pinsker bounds live in `ProbabilityCore`.
-/
