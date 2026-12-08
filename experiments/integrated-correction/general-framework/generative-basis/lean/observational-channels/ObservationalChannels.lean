import ObservationalChannels.ObservationalFidelity
import ObservationalChannels.ClassicalL2
import ObservationalChannels.SureSafety
import ObservationalChannels.BlackwellEquivalence

/-!
# Observational Channels, Fidelity Floors & Classical L2 Models (`ObservationalChannels`)

Layer-2 observational channel mathematics consolidated from `ObservationalFidelity`,
`SurvivalDistinguishability`, `QuantitativeTransfer`, `InterfaceBits`, and the bipartite /
instrument / option-value model layers of `OperationalSpace.Models.ClassicalL2`, plus
Blackwell experiment equivalence:
- `ObservationalChannels.ObservationalFidelity`: finite-carrier TV blindness floors, 3-way
  multi-query separation, Dobrushin contraction tubes, and cemetery obstructions.
- `ObservationalChannels.ClassicalL2`: projective readout instruments, bipartite CHSH bounds,
  universal classical broadcasting, and `Becoming.HandoffOptionEntry` DPI joins.
- `ObservationalChannels.SureSafety`: support processes and surely kept guards.
- `ObservationalChannels.BlackwellEquivalence`: Blackwell's equivalence between Markov
  garbling (`Q = P * K`) and decision-theoretic utility dominance via Hahn-Banach separation,
  plus an explicit incomparable-experiments wall.

What is not proved here (Rule 2): empirical identification of transition kernels, Dobrushin
constants, or noise distributions from finite data streams; base simplex definitions live in
`OperationalSpace.SimplexBase` and core probability/Pinsker bounds live in `ProbabilityCore`.
-/
